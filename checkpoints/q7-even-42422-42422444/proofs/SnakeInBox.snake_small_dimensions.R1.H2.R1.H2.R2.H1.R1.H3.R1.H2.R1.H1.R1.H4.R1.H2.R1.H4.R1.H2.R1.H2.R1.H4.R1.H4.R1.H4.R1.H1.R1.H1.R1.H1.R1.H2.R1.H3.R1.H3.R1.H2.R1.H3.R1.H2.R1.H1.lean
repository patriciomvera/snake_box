import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s32248 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8043600165833586163756) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 1103490771363348516) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757233557544) (lf 7674611229068567592982) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 79791760605864921497911300) (lf 126453166161960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292772) (lf 9150566945342316298294) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 828744803935240200) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 909831589071503422) (lf 2007269) (lf 2007269))) (node (node (lf 10805715081) (lf 1144024265575612488) (lf 10805715081) (lf 10805715081)) (node (lf 20669939732) (lf 8265060189303468556360) (lf 20669939732) (lf 20669939732)) (node (lf 16711753881) (lf 891813890416492552) (lf 16711753881) (lf 16711753881)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349909) (lf 819749693805658152) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705567) (lf 1103496267042521096) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 7674521155976508391444) (lf 123710025113761) (lf 123710025113761)) (lf 3244337))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 109962706092076) (lf 125355399856260) (lf 125355399856260)) (node (lf 936859236700815496) (lf 1103490772168654896) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648378493358686254) (lf 7453376400973216923670) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1663115) (lf 900819985864507403) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 8043681238323460374586) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 7453178234893030866952) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 7010555471708161441828) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 1117012563684425818) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 9371981927318366765128) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 7674755336560062316552) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 936856481612562500) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 1144014369366392872) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1103496267310956556) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 936836693356052500) (lf 15504007331) (lf 15504007331)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8412697176895033917484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 1103512763743715396) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114718383) (lf 101165808435226) (lf 17114718383) (lf 17114718383))) (node (node (lf 647185) (lf 12482723851) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 9371954898024021098554) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 6125057697579801018376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 882806693175001126) (lf 2105589) (lf 2105589))) (node (node (lf 10201768068) (lf 1026904284635398168) (lf 10201768068) (lf 10201768068)) (node (lf 136351858475160) (lf 139652607492186) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3293463)) (node (node (lf 4228112407) (lf 139646432968744) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 134700913049622) (lf 55530505150531) (lf 55530505150531)) (node (lf 134155788124324) (lf 882786897804951572) (lf 134155788124324) (lf 134155788124324)) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 10201686040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 8043681236124437119030) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 8190984947447971807240) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007667) (lf 891803996422455334) (lf 1007667) (lf 1007667))) (node (node (lf 1695879) (lf 126453166161984) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 15033172032) (lf 11879686289) (lf 11879686289)) (node (lf 14967005383) (lf 7453232278088559411208) (lf 14967005383) (lf 14967005383)) (node (lf 140204310388959) (lf 7453376411968333201450) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12282224791) (lf 10201071640) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221082) (lf 9372063005305799114848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587355) (lf 855771899526365196) (lf 17114587355) (lf 17114587355)) (lf 3227941)) (node (node (lf 88521290481808) (lf 1035947767908483112) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 134701584220202) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 936836693490270230) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293521)))) (node (node (node (node (lf 155659) (lf 3539301) (lf 155659) (lf 155659)) (node (lf 6778298403) (lf 837764092986343468) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 134701181108260) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 792716004769005590) (lf 15235375275) (lf 15235375275))) (node (node (lf 7379382255801213173892) (lf 819749699509993516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 9371972910223507357750) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 7674521149379438624776) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 909835987118014534) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 1117004867103031372) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 119860189937736) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 101164197412872) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 909835988728627270) (lf 3260675) (lf 3260675))) (node (node (lf 12416393365) (lf 11543085096) (lf 12416393365) (lf 12416393365)) (node (lf 105015911309471) (lf 1103463281961631756) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248821457) (lf 7305604288900155785236) (lf 17248821457) (lf 17248821457)) (lf 3424565))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 9371846803936382615596) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500821782538) (lf 134703463465030) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2089199) (lf 7674755344256643710998) (lf 2089199) (lf 2089199))) (node (node (lf 81000834017446539126980612) (lf 12214951990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 112162668904506) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 747685508200841224) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 891813892295540772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 126457528238156) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 1071931485487693832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 8781587036667273412678) (lf 3244301) (lf 3244301))) (node (node (lf 981886983751221386) (lf 1008908577555300392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1103466581033435156) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 828752501322055700) (lf 59930430971973) (lf 59930430971973)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 102266795671606) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1103512763877933126) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 87971265839130) (lf 16040730801) (lf 16040730801))) (node (node (lf 647215) (lf 1026922978950807610) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 9371981919621785370682) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 7010501413119470108680) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 999900283486847014) (lf 2007229) (lf 2007229))) (node (node (lf 10256524826167014998022) (lf 819738699360550936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 139653010145376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 8781316788803793485836) (lf 69825364451407) (lf 69825364451407)) (lf 3490073)) (node (node (lf 10805829783) (lf 1117002666804314152) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 1103489670912180246) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 7674755343157132083220) (lf 57731273252903) (lf 57731273252903)) (lf 3342663))) (node (node (node (lf 319495) (lf 100064886702120) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 9371846809433940754486) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 6493920521460625080328) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 93469226631210) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 139647305891904) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 483379) (lf 17046683712) (lf 483379) (lf 483379)) (node (lf 16577716375) (lf 8781397851398063046664) (lf 16577716375) (lf 16577716375)) (node (lf 1153061708850118878) (lf 7453376415266868084784) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 153933305790484) (lf 8486403077401597247512) (lf 153933305790484) (lf 153933305790484)) (node (lf 12685107373) (lf 16442679400) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 6493992581253686394892) (lf 17114587295) (lf 17114587295)) (lf 3260711)) (node (node (lf 1008894837821472912) (lf 1035951066443415592) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736542807803314182) (lf 134703329050692) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755045) (lf 6493992586751244533782) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 9150422824656682041388) (lf 6778363941) (lf 6778363941)) (node (lf 13490512069) (lf 1103496269055787046) (lf 13490512069) (lf 13490512069)) (node (lf 15168258218) (lf 999900282413105174) (lf 15168258218) (lf 15168258218))) (node (node (lf 1138699) (lf 11543085067) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 918836583665762362) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 720660611901636616) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 114359947558992) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 136352864600136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350227) (lf 8191210127429340741640) (lf 122610379350227) (lf 122610379350227)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251))) (node (node (lf 12416393353) (lf 837769590141796392) (lf 12416393353) (lf 12416393353)) (node (lf 140200551833775) (lf 1103472078054785036) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 747685509006147604) (lf 1859683) (lf 1859683)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9150503889449974857772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 16443179112) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 936831192845123606) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 1035927979182309430) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 855771899257929736) (lf 15101206735) (lf 15101206735)) (node (lf 17249018041) (lf 891802893152731172) (lf 17249018041) (lf 17249018041))) (node (node (lf 172051) (lf 1144039659006836836) (lf 172051) (lf 172051)) (node (lf 9076626847213796245654) (lf 9371954907919625748556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761947) (lf 6051198665889813790732) (lf 761947) (lf 761947)) (lf 3244303)) (node (node (lf 156136825372692) (lf 1144016568389681192) (lf 156136825372692) (lf 156136825372692)) (node (lf 13624713411) (lf 134702523645972) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 7305658332095684329492) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 9371783759039157452854) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 5460866824533992112136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973613744) (lf 882806692369694746) (lf 15973613744) (lf 15973613744))) (node (node (lf 1302673) (lf 109960223064128) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 981894675969933376) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 738665112659066888) (lf 1728711) (lf 1728711)) (node (lf 69826438225983) (lf 7674737338654227218470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421443301523) (lf 9371765728147973521432) (lf 87421443301523) (lf 87421443301523)) (node (lf 105016045559963) (lf 139653412798566) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321435) (lf 7305586270103599759372) (lf 15101321435) (lf 15101321435)) (lf 3293467)) (node (node (lf 12819095707) (lf 14630469672) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 134700241584150) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1071938082557460500) (lf 131407143526599) (lf 131407143526599)) (lf 3260747))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 123157516910646) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7453151213295266594824) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 104465953980478) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 13422362635) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 1144037459110920256) (lf 12550856883) (lf 12550856883)) (node (lf 2040033) (lf 7674611221371986198536) (lf 2040033) (lf 2040033)) (node (lf 1148553160883421374) (lf 1071953475720249392) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244527) (lf 134700912934920) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818524) (lf 792710507210866700) (lf 193520556818524) (lf 193520556818524)) (lf 3195179)) (node (node (lf 2885984291) (lf 1144039658134208552) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 134705073881182) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 738672809240461334) (lf 66527500754985) (lf 66527500754985)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 1026915279751872556) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 1103489672254357546) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 8191210135125922136086) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 100064618348598) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 1035930175722225722) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 6493947543058389352456) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 8781397866791225835556) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8486529204579442917448) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 882780300735184904) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 122058139566174) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 12214255656) (lf 6107389979) (lf 6107389979)) (node (lf 1144019321196298398) (lf 134702523580428) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15369789635) (lf 855771900063236116) (lf 15369789635) (lf 15369789635)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 125355869110316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698504387) (lf 1103490773510832196) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 738678310154043418) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 900822189115768890) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600047) (lf 8265123232001670463546) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 936836692550746120) (lf 14027432081) (lf 14027432081)) (node (lf 1007675) (lf 828759099599880230) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 837753097467265048) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416630936) (lf 123159932829786) (lf 12416630936) (lf 12416630936)) (node (lf 15101305051) (lf 828743704692031500) (lf 15101305051) (lf 15101305051)) (lf 3162391)) (node (node (lf 1302559) (lf 123151745286184) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1103496267847827476) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 891813891221798932) (lf 125909316706469) (lf 125909316706469)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 774702708119928856) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1035927976698970166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 891802896910827556) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 1138752) (lf 1433739) (lf 1433739)) (node (lf 35737416572945) (lf 13690830912) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826967) (lf 828753600028393480) (lf 1826967) (lf 1826967)) (node (lf 14093884496544365527102) (lf 1071947978162110502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671562903) (lf 8043618169236979400728) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276699) (lf 9371981937213971415130) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 747685508469276684) (lf 15101321375) (lf 15101321375)) (lf 3440925)) (node (node (lf 14966841503) (lf 16643981352) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 134702523695130) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 8191048005539336503318) (lf 135805726941351) (lf 135805726941351)) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 1138728) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 5682272789415183171592) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 122058140024926) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 1144040757645852736) (lf 12550824083) (lf 12550824083)) (node (lf 2039961) (lf 7305703361494888349704) (lf 2039961) (lf 2039961)) (node (lf 2105593) (lf 999903583229689918) (lf 2105593) (lf 2105593))) (node (node (lf 10805780631) (lf 8412697165899917639704) (lf 10805780631) (lf 10805780631)) (node (lf 69823350956087) (lf 134702523547656) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 101164465848332) (lf 123710025212113) (lf 123710025212113)) (lf 3391789)) (node (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1103475378200330276) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 8781397859094644441110) (lf 57731139051561) (lf 57731139051561)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 8264961094718503436332) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1103492970386636836) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878283) (lf 7305703369191469744150) (lf 16040878283) (lf 16040878283))) (node (node (lf 79791760605869319544422404) (lf 136348502523944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532859376786292748) (lf 8412724203990356328502) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 104464342908990) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 1144024265844047944) (lf 11879456905) (lf 11879456905)) (node (lf 169328146415636) (lf 8412634141893413404744) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354475868312) (lf 909828288926007304) (lf 136354475868312) (lf 136354475868312)) (node (lf 3195139) (lf 999906881764573252) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 837764092583575592) (lf 10805780629) (lf 10805780629)) (node (lf 96111964126363120197550110) (lf 1103503963624030216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305041) (lf 675621314945531924) (lf 15101305041) (lf 15101305041)) (lf 3309873))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 8043681230626878980140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 134701986414640) (lf 1663051) (lf 1663051)) (node (lf 1648386740299874350) (lf 7674737329858134196246) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1155085) (lf 918834384642424843) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 8265042167208377647162) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553310987325458780586000) (lf 7674539163777948139528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 7305703376888051138596) (lf 2023607) (lf 2023607))) (node (node (lf 12013723795) (lf 1144034160575987723) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 8191264170624869285896) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 7674755370644922777670) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 102258876825640) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475369022) (lf 1103503963892465676) (lf 21475369022) (lf 21475369022)) (node (lf 1859779) (lf 999887088139354132) (lf 1859779) (lf 1859779)) (lf 3211583))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 9150611975841031946284) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1103492972668338246) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 855771900465889306) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253963) (lf 12483387450) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 8486529196882861523002) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6272631650169745866760) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 891813892429758502) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 16644513944) (lf 125359358771296) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701915) (lf 7674512144379207122956) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 6375596055) (lf 13422362664) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1103472078725873686) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7674737328758622568468) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 1105927) (lf 1116976279800709144) (lf 1105927) (lf 1105927)) (node (lf 12550774955) (lf 8265042165009354391606) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 5682263782215928414216) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 91270203375654) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 136348502523968) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 15301640256) (lf 97318457409680) (lf 97318457409680)) (node (lf 14161600663) (lf 7674593206973476683784) (lf 14161600663) (lf 14161600663)) (node (lf 140204310388927) (lf 855785096081817648) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6715326495144419672198) (lf 981868287690801176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855787295844155546) (lf 9150621013826612281444) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070879) (lf 891800696545394700) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 1008894837821472912) (lf 1117012562409111592) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56629748359235) (lf 134701986873392) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108012517094375590) (lf 87970997403670) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 3020234789) (lf 7379535393577343860780) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 1103512761596231716) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973761226) (lf 8781442895090918227990) (lf 15973761226) (lf 15973761226))) (node (node (lf 900799099506311300) (lf 900814488306286599) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511147) (lf 9371981917422762115126) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 8191029983444245594120) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 936857584882286662) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 14630469639) (lf 14027202705) (lf 14027202705)) (node (lf 65425170161687) (lf 123158724870216) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357961242) (lf 7231979435594699227144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 936857586492899398) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349897) (lf 1035922479140667432) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866551) (lf 666609718919331852) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101206689) (lf 7453178241490100633620) (lf 15101206689) (lf 15101206689)) (lf 3473717))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 134703731900490) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958095) (lf 8191264178321450680342) (lf 1958095) (lf 1958095))) (node (node (lf 95117487743109) (lf 981884783653765174) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 8265060181606887161914) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 765699906710355976) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924214) (lf 101166076461092) (lf 25233924214) (lf 25233924214))) (node (node (lf 7748434236364146507923) (lf 1117015862219309152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 5534689831825006821388) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 1071965570348154950) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 1026922976333217832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 134700913033236) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 738671709728833556) (lf 59930430971941) (lf 59930430971941)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 8412553067204515938358) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 134703731245130) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248690353) (lf 6493992588950267789338) (lf 17248690353) (lf 17248690353))) (node (node (lf 81605370723245044590002182) (lf 1035930178205564986) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 9372062984415078187066) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 101166210678822) (lf 1810621) (lf 1810621))) (node (node (lf 10256632912558071889926) (lf 7379517368183718068248) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909018) (lf 136354743648356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 6051207673089068548108) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195163)) (node (node (lf 12819112095) (lf 1144024264971190312) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 1103492969447112726) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 909808495569223700) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 581639) (lf 102263909990440) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 112162400469046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 828743704423596040) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 101166882226224) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 918844284475113544) (lf 1187857) (lf 1187857)) (node (lf 417827) (lf 1008926169741606976) (lf 417827) (lf 417827)) (node (lf 16577519767) (lf 7010528434717234380808) (lf 16577519767) (lf 16577519767)) (node (lf 1153061708850118846) (lf 7674737344151785357360) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 153933305790472) (lf 119856968712216) (lf 153933305790472) (lf 153933305790472)) (node (lf 12685099180) (lf 1103458883646619656) (lf 12685099180) (lf 12685099180)) (node (lf 9371954918371161129118) (lf 738667311682322444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309863)) (node (node (lf 123156108083344) (lf 1117015860944044072) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027736546106405347334) (lf 134703463268422) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273498697) (lf 7305649325995941199894) (lf 57731273498697) (lf 57731273498697)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 3342697) (lf 548899) (lf 548899)) (node (lf 6778298373) (lf 9371783753541599313964) (lf 6778298373) (lf 6778298373)) (node (lf 110514274869385) (lf 134701315325990) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857051963562) (lf 101165136936982) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 106507) (lf 1026915282369413164) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 12482773050) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 6051225685288554807304) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 15033524320) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 139651399532616) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 7305793433487435923464) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 111063023288394) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 100059853537320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833759) (lf 1103473177566429196) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 765699907515662356) (lf 6913040483) (lf 6913040483)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 9371864818334892130348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 1103489673596534846) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 8781587010278994346006) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 1116992772475125814) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 14027432137) (lf 882793497022201864) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315284664) (lf 8781587017975575740452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 204821) (lf 1117019160754192486) (lf 204821) (lf 204821)) (node (lf 9076653869361651826838) (lf 8486529206778466173004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 6124985642184786214924) (lf 6510321741) (lf 6510321741)) (lf 3260687)) (node (node (lf 156136825372684) (lf 109955995140136) (lf 156136825372684) (lf 156136825372684)) (node (lf 14161584323) (lf 1103486372243030036) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 747678908983590932) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3473729))) (node (node (node (lf 13221568645) (lf 109960223064075) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 900819985864589366) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 5534653800828964536328) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753461969072) (lf 999900282681540634) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433745) (lf 109960491499584) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 1026930672914726976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728663) (lf 8781388844198808289288) (lf 1728663) (lf 1728663)) (node (lf 14093884496544902529118) (lf 891803992664358950) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615582834835) (lf 837753097870065688) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916399648939) (lf 139654620758136) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025195727) (lf 7453160222693544607756) (lf 123710025195727) (lf 123710025195727)) (lf 3326235)) (node (node (lf 14966579355) (lf 15033172008) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1103512760656707606) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 828747003898052630) (lf 131407143526567) (lf 131407143526567)) (lf 3293515))) (node (node (node (lf 1630343) (lf 109960491499560) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 125356540198966) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 107764488863812) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 981894678989979720) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1035953265466703936) (lf 12282388643) (lf 12282388643)) (node (lf 1843353) (lf 8191120055436793167880) (lf 1843353) (lf 1843353)) (node (lf 17249067257) (lf 882809992917844030) (lf 17249067257) (lf 17249067257))) (node (node (lf 10268893333) (lf 136349643374616) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956091) (lf 1103472077786349576) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348688) (lf 855785093665898508) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244331)) (node (node (lf 2886000675) (lf 1117019159478976552) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 16442982504) (lf 15503777987) (lf 15503777987)) (node (lf 57731273269289) (lf 6494001593950499291158) (lf 57731273269289) (lf 57731273269289)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 1116987273641459756) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 1103490771766001706) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639370194458083372) (lf 7453367393773962166294) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1155211) (lf 100064886784054) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 1116994970222854202) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8781650092566125297862) (lf 828747002958528520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2089207) (lf 6494019616045590200356) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 9150611991234194735176) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 8781532959386884407304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 130854232637544) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 1026920777309929512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019321196232862) (lf 1103486371706159116) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369789603) (lf 882793497827508244) (lf 15369789603) (lf 15369789603)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 1103496271069052996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 747685509408800794) (lf 16040911055) (lf 16040911055))) (node (node (lf 139275) (lf 900822189384204346) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 8412697184591615311930) (lf 11879702699) (lf 11879702699)) (node (lf 15101206729) (lf 999887087334047752) (lf 15101206729) (lf 15101206729)) (node (lf 1007725) (lf 7305703377987562766374) (lf 1007725) (lf 1007725))) (node (node (lf 10201768082) (lf 900803493189976088) (lf 10201768082) (lf 10201768082)) (node (lf 16644513974) (lf 125358956118106) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 7010429357724455305228) (lf 14832853197) (lf 14832853197)) (lf 3211543)) (node (node (lf 2080595991) (lf 125351036977192) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1103503964429336596) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370116) (lf 101165002719252) (lf 134155788370116) (lf 134155788370116)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 837753102903230488) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1116992771199598646) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 6272523563778688778248) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 90170691747876) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 119856096297024) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 1035940071326974016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023623) (lf 7010510420318724866056) (lf 2023623) (lf 2023623)) (node (lf 141304358953199) (lf 792726999885283370) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282175639) (lf 8486340027006813945880) (lf 12282175639) (lf 12282175639)) (node (lf 105015911211163) (lf 9372063002007264231514) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862863) (lf 765699906978791436) (lf 140202833862863) (lf 140202833862863)) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 17046683688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026930679425286276) (lf 1103489671180615706) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 747685509140365334) (lf 131407143297191) (lf 131407143297191)) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 125351036780555) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 8265123229802647207990) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 720658412878348296) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 12349341800) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1035937874786959432) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 1144050653250650176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950537) (lf 792708308187611144) (lf 16711950537) (lf 16711950537)) (node (lf 17249018081) (lf 104465953521726) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462601) (lf 9371927857734559154200) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956079) (lf 1103486371437723656) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321425) (lf 7453376395475658784780) (lf 15101321425) (lf 15101321425)) (lf 3457325)) (node (node (lf 15235063971) (lf 819749694476828716) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 134702523777060) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 6494019608349008805910) (lf 66527500509225) (lf 66527500509225)) (lf 3490145))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1103496268921569316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878251) (lf 7453277321781414592534) (lf 16040878251) (lf 16040878251))) (node (node (lf 79791760605869320014209030) (lf 136348770959400) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532857727317475340) (lf 8486511180285328752694) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 891820489096872004) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 13690830859) (lf 14026940553) (lf 14026940553)) (node (lf 20669825044) (lf 8486421118188385828936) (lf 20669825044) (lf 20669825044)) (node (lf 1794139) (lf 936849886690279432) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 107764488405060) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 94562295316520) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251522628260181950494) (lf 134699302060040) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101304993) (lf 720660612706942996) (lf 15101304993) (lf 15101304993)) (lf 3375413))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 8265042159511796252716) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 134702926594110) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 8191246163922941165590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3020038157) (lf 12214919222) (lf 3020038157) (lf 3020038157)) (node (lf 1433647) (lf 9150485882748046737466) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 8191047997842755108872) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 936823496263729160) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 8191264204709729747014) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 12482723880) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 134699570495500) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859747) (lf 87970863185940) (lf 1859747) (lf 1859747)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 9371972904725949218860) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1103496271203270726) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936145) (lf 891800697484918810) (lf 17248936145) (lf 17248936145))) (node (node (lf 385055) (lf 981886982677020730) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 9371972912422530613306) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 6493992579054663139336) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 909828290939273254) (lf 2105533) (lf 2105533))) (node (node (lf 30238650343447) (lf 8043555118842196099096) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 8191020978444014092300) (lf 69825498701903) (lf 69825498701903)) (lf 3408153)) (node (node (lf 6375858207) (lf 1026930672914726952) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 134702523662358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 8191246162823429537812) (lf 61029942616135) (lf 61029942616135)) (lf 3260743))) (node (node (node (lf 73735) (lf 94567328481320) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 8486403093894271664182) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 720657313366704136) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 101166479573034) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 136348770959424) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 15435874368) (lf 1466419) (lf 1466419)) (node (lf 16577716423) (lf 8191102041038283653128) (lf 16577716423) (lf 16577716423)) (node (lf 140204310257855) (lf 891813893100847152) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1253401) (lf 1143997876692058136) (lf 1253401) (lf 1253401)) (node (lf 846779546229620890) (lf 9371981942711529554020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699612367) (lf 909815095054909452) (lf 140202699612367) (lf 140202699612367)) (lf 3211559)) (node (node (lf 123156108132504) (lf 1144034160575987752) (lf 123156108132504) (lf 123156108132504)) (node (lf 12027628456416746422278) (lf 16443179168) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720617126) (lf 1071944682311630870) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3178857) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 7527109346167288709164) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 134702523793446) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973761194) (lf 855785094336987158) (lf 15973761194) (lf 15973761194))) (node (node (lf 900803497552822404) (lf 900814492802809900) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292621) (lf 9372062982216054931510) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 675614717875765256) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 108862389420102) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 14630469643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 125357748158536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 7453340364479616499720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 10805780617) (lf 1116987273641295912) (lf 10805780617) (lf 10805780617)) (node (lf 140200551866543) (lf 1103464381473275916) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345375905) (lf 7674539170375017906196) (lf 141302345375905) (lf 141302345375905)) (lf 3506485))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 8412634126500250615852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 134704134553680) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958063) (lf 909809595080851478) (lf 1958063) (lf 1958063))) (node (node (lf 112709673787525) (lf 1026920777309929483) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 119859250413626) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 792721504474628104) (lf 14027448525) (lf 14027448525)) (node (lf 25233924200) (lf 7453376408669798318116) (lf 25233924200) (lf 25233924200))) (node (node (lf 1220629) (lf 1035953267949748324) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 139651667968076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 5682263784414951669772) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 8191291228506517274698) (lf 3162383) (lf 3162383))) (node (node (lf 1812111373) (lf 1035930175722176552) (lf 1812111373) (lf 1812111373)) (node (lf 5033746499) (lf 1103472078591655956) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 6494001592850987663380) (lf 57731139018789) (lf 57731139018789)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 8486340043499488362550) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 134704133898320) (lf 51132458639373) (lf 51132458639373)) (node (lf 17181819088) (lf 828753601236353050) (lf 17181819088) (lf 17181819088))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 918844280247222336) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 7453223270889304653832) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 1071957877524906022) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10256632915856673923078) (lf 100065759117336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104751532957843482) (lf 139653278580836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357932668928030) (lf 6272568601973985820684) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244315)) (node (node (lf 14966595743) (lf 13690830888) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 1103496267982045206) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 936830093333495828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211))) (node (node (node (lf 1122439) (lf 9060220968) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8486421108292781178934) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 7231790284410349322248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 891809493980594224) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 13422362631) (lf 1140957193) (lf 1140957193)) (node (lf 417811) (lf 1117012562409111616) (lf 417811) (lf 417811)) (node (lf 1108007568218308758) (lf 7231889363602151653384) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708849987774) (lf 891809490222497840) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 153933305774088) (lf 123155503644696) (lf 153933305774088) (lf 153933305774088)) (node (lf 1564735) (lf 1103463281693196296) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 1335331) (lf 1035953265466703912) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 134703731703882) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 7453223278585886048278) (lf 57731273498665) (lf 57731273498665)) (lf 3244383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 900814488306450476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 1103512761730449446) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 1071957876451164182) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 1035922481624170540) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 981886979388473402) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 6125012661583527231496) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 828753601907441700) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 15301640203) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 8265123239698251857992) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 7453367386077380771848) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 114361558171728) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 900819985864507432) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 1103475376589717516) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 792721505279934484) (lf 15504023779) (lf 15504023779)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 119858310889516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 1103490773108179006) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 8781650060673777647638) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 1144014370239397942) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 891800696276959240) (lf 15101206733) (lf 15101206733)) (node (lf 1040507) (lf 1071946878650482724) (lf 1040507) (lf 1040507))) (node (node (lf 172037) (lf 1144040758518464614) (lf 172037) (lf 172037)) (node (lf 9076653868811560468630) (lf 9371972922318135263308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 6272559594774731063308) (lf 794717) (lf 794717)) (lf 3293455)) (node (node (lf 1279072873453092876) (lf 524328) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235326147) (lf 1103489670777962516) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 792714905257377812) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 83565568262155) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 12214337590) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181573296) (lf 101165405372442) (lf 17181573296) (lf 17181573296))) (node (node (lf 1695889) (lf 1105984) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 1035937872303685696) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827015) (lf 6272640657369000624136) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529086) (lf 8781541983078813581350) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893331) (lf 7379535382582227583000) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 8486511200076538052698) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862875) (lf 7674521151578461880332) (lf 140202833862875) (lf 140202833862875)) (lf 3375389)) (node (node (lf 12819095703) (lf 15301640232) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878649893058) (lf 134700913082394) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 127008828350631) (lf 7010456384819777716246) (lf 127008828350631) (lf 127008828350631)) (lf 3342667))) (node (node (node (lf 1122313) (lf 1105960) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 126456051843126) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 8191020976244990836744) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 108864000491590) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 981894679258415176) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1144039658134208576) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 828759097586614280) (lf 2040009) (lf 2040009)) (node (lf 2105599) (lf 891817192172601406) (lf 2105599) (lf 2105599))) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356211759) (lf 1103473177297993736) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818512) (lf 891813890684928012) (lf 193520556818512) (lf 193520556818512)) (lf 3309867)) (node (node (lf 11208532131) (lf 1144040757645852712) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 134706147623022) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738633) (lf 828753600967917590) (lf 66527500738633) (lf 66527500738633)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 1144008871808335916) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495625) (lf 1103496269324222506) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 7674728322658879438870) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 900819985864507399) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 7527172404258653405242) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 7010456377123196321800) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 765702103586127908) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 17046683659) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9371972920119112007752) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 1035927976698888232) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019320927797406) (lf 1103489670241091596) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892579) (lf 891800697082265620) (lf 1892579) (lf 1892579)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 136350985551916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1103503967650562116) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 765699907918315546) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 918836583665713163) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 8486484160886587736122) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 87970057879560) (lf 14027399313) (lf 14027399313)) (node (lf 893021) (lf 792724800862027814) (lf 893021) (lf 893021))) (node (node (lf 83572884127876) (lf 10200875032) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475160) (lf 126458467762266) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305037) (lf 7231790286609372577804) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 4228112411) (lf 126450682822696) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 134700107366420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370084) (lf 7305793440084505690132) (lf 134155788370084) (lf 134155788370084)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 10201653272) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 7527172402059630149686) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 7010393326728413020168) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 792724804620124198) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 125353654517824) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1144026463994478656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1630359) (lf 7231871349203642138632) (lf 1630359) (lf 1630359)) (node (lf 141304358887647) (lf 891813892698193962) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671546515) (lf 9371783742546483036184) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 8486529217773582450784) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862815) (lf 792721504743063564) (lf 140202833862815) (lf 140202833862815)) (lf 3522845)) (node (node (lf 123705863954585) (lf 1008926169741606952) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026932878448541828) (lf 134701181567012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 101165808402454) (lf 135805189808295) (lf 135805189808295)) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 125353654517800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 8412697182392592056374) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989323) (lf 6124994647185017716744) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 130854233047150) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 1117002667811340360) (lf 11879456909) (lf 11879456909)) (node (lf 3422855189) (lf 112163608428616) (lf 3422855189) (lf 3422855189)) (node (lf 15101141145) (lf 855785093397463048) (lf 15101141145) (lf 15101141145)) (node (lf 2105569) (lf 891820490707484740) (lf 2105569) (lf 2105569))) (node (node (lf 10268893321) (lf 8486529178191163850776) (lf 10268893321) (lf 10268893321)) (node (lf 69823350956063) (lf 1103489669972656136) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321377) (lf 5682272796012252938260) (lf 15101321377) (lf 15101321377)) (lf 3178801)) (node (node (lf 11476983971) (lf 7379517379178834346028) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 1103486373316771876) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 7305676347593705472022) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1103503965503078436) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 7674638250666331865110) (lf 16040681643) (lf 16040681643))) (node (node (lf 684626317392527492) (lf 139647305891880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786243596) (lf 8486529194683838267446) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 7453160220494521352200) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 107762877792324) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 13691347020) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 9371864833728054919240) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 999900281473581064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1071964475802632260) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 918828887084204072) (lf 10268876937) (lf 10268876937)) (node (lf 105015911309487) (lf 1103512759717183496) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890896033) (lf 7010456383720266088468) (lf 123709890896033) (lf 123709890896033)) (lf 3391797))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 134703329247300) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958119) (lf 8781541974282720559126) (lf 1958119) (lf 1958119))) (node (node (lf 5167751181) (lf 12214255627) (lf 5167751181) (lf 5167751181)) (node (lf 3288719403) (lf 9371846811632964010042) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 738678308946083848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 792723701350400036) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 125358016593996) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 999873891047030792) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 936857581124190278) (lf 3195149) (lf 3195149))) (node (node (lf 981886983952621706) (lf 981886979388424232) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 21475369008) (lf 1103464382010146836) (lf 21475369008) (lf 21475369008)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3277119))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 7379535399074901999670) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 134703462809670) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936113) (lf 909815095994433562) (lf 17248936113) (lf 17248936113))) (node (node (lf 647199) (lf 1026922976333217803) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 9150620990736868098106) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 828752500516749320) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 936849888703545382) (lf 2007261) (lf 2007261))) (node (node (lf 84022336846697872777953286) (lf 6863008534118911098904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 666609717644263436) (lf 69825498701855) (lf 69825498701855)) (lf 3424537)) (node (node (lf 10805829787) (lf 1035937872303685672) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 1103486372377247766) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 891794097059708948) (lf 61029942616103) (lf 61029942616103)) (lf 3293511))) (node (node (node (lf 188423) (lf 100059182333963) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 9150485880549023481910) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989769924) (lf 6124985639985762959368) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13651140118577370775602) (lf 891806195445710890) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695919) (lf 139647037456448) (lf 1695919) (lf 1695919)) (node (lf 450611) (lf 16643981376) (lf 450611) (lf 450611)) (node (lf 14966907031) (lf 747672311913824264) (lf 14966907031) (lf 14966907031)) (node (lf 140203773386943) (lf 101166881767472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 109961363914776) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 16443179131) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114587343) (lf 87970326315020) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 123156108132496) (lf 1026943867054456872) (lf 123156108132496) (lf 123156108132496)) (node (lf 98531217785703672605851654) (lf 134702926397502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 6272631657866327261206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 102266124582956) (lf 6778331173) (lf 6778331173)) (node (lf 114912455614661) (lf 1103490771497566246) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973564586) (lf 936849887629803542) (lf 15973564586) (lf 15973564586))) (node (node (lf 900803498022609030) (lf 11543085063) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915460059301) (lf 900822184887844922) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 8781325793804024987656) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 1071965573703647302) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 126457259802696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 7674701293364533772296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 108864000032838) (lf 3350935) (lf 3350935))) (node (node (lf 12416458905) (lf 1144008871808172072) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866527) (lf 134700912967692) (lf 140200551866527) (lf 140200551866527)) (node (lf 9445746397716005126304) (lf 738678309751390228) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8486421102795223040044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 134705074077790) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 8781559988681230073878) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 1026920779927552054) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 101165808287752) (lf 14027448521) (lf 14027448521)) (node (lf 16712130745) (lf 7674737337554715590692) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677893651) (lf 1117018061242564708) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 8265123241897275113548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 720657313635139596) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 1071971067906293840) (lf 3211535) (lf 3211535))) (node (node (lf 6241345549) (lf 1116994970222805032) (lf 6241345549) (lf 6241345549)) (node (lf 13356277955) (lf 1103473178103300116) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 828753600833699860) (lf 59930162274341) (lf 59930162274341)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 9150422830154240180278) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 134706147213416) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181819056) (lf 855785094605422618) (lf 17181819056) (lf 17181819056))) (node (node (lf 1187975) (lf 1144016569262653498) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 13422362688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827027) (lf 8191093033839028895752) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 855775195645329446) (lf 2089087) (lf 2089087))) (node (node (lf 10256632915856606773254) (lf 8043600154838469885976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 136354877866086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 6493929530858903093260) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277083)) (node (node (lf 10671579287) (lf 1026932871938015272) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1103503964563554326) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 999880488116797460) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363))) (node (node (node (lf 1237127) (lf 9328656424) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 119858981978166) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989720716) (lf 7305577260705321746440) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 96767761514544) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 13422878792) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1117015860944044096) (lf 3959873587) (lf 3959873587)) (node (lf 1843401) (lf 7453250292487068925960) (lf 1843401) (lf 1843401)) (node (lf 1153061708313116862) (lf 8781541988576371720240) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88520954929301) (lf 125354526933016) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 1103464381204840456) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 765688909446594572) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162411)) (node (node (lf 2617548835) (lf 1117018059967332392) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 134704134357072) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 7674584207470803320854) (lf 66527500755017) (lf 66527500755017)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 11543248940) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 134702523826218) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 7674701301061115166742) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 837769595577647158) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1026922976333267002) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 6272586614173472079880) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 747687705076613156) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9371954905720602493000) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 7674728314962298044424) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 1071971072872398928) (lf 3383707) (lf 3383707))) (node (node (lf 3959676955) (lf 918834384642424872) (lf 3959676955) (lf 3959676955)) (node (lf 1144019321196298414) (lf 1103478675124649996) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876195) (lf 101165808386068) (lf 1876195) (lf 1876195)) (lf 3522871))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 123156845821996) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 134702925938750) (lf 14698537163) (lf 14698537163)) (node (lf 17114718383) (lf 1071939182069088278) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 102263910039610) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 909815094786473992) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 828755801064947750) (lf 1007707) (lf 1007707))) (node (node (lf 83572884127876) (lf 1144050654123114616) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 9371981929517390020684) (lf 136901614297241) (lf 136901614297241)) (node (lf 761933) (lf 6493920523659648335884) (lf 761933) (lf 761933)) (lf 3326223)) (node (node (lf 156136825323532) (lf 119852807749672) (lf 156136825323532) (lf 156136825323532)) (node (lf 13624729795) (lf 1103492969312894996) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 855785094202769428) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 83572212170776) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1026920777310011446) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 720652915320127496) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007735) (lf 8191210137324945391642) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 524299) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 1144024264971190336) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023647) (lf 6494001586253917896712) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902398014) (lf 8781587019075087368230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985504407) (lf 102264782405656) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911276715) (lf 9150593986731289870426) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114603743) (lf 738678309214519308) (lf 17114603743) (lf 17114603743)) (lf 3391773)) (node (node (lf 14966579351) (lf 15435874344) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 1103472078994309146) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941383) (lf 7674539171474529533974) (lf 135805726941383) (lf 135805726941383)) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 327691) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 666607518621007880) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 114361558630480) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1026930675263766600) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1117019159478976576) (lf 12550824099) (lf 12550824099)) (node (lf 1646745) (lf 7010555456314998652936) (lf 1646745) (lf 1646745)) (node (lf 17249067233) (lf 936853188446388286) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715631349911) (lf 8265123213309972791320) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356211743) (lf 1103475376321282056) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556802128) (lf 936849886958714892) (lf 193520556802128) (lf 193520556802128)) (lf 3326251)) (node (node (lf 11476967587) (lf 1144050653250650152) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1103473179177041956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 7674593214670058078230) (lf 66527500738601) (lf 66527500738601)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399305) (lf 134702523875376) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291535) (lf 8781532967083465801750) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 900819990092513334) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 109963645616186) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 7231817306008113594376) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 828759099465662500) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9150620998433449492552) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 891787499989942280) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 891820485338775620) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 1116992771199516712) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 1103490769752735756) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007363) (lf 909815095591780372) (lf 15504007363) (lf 15504007363)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 139649520484396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 134703328591940) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 792721505682587674) (lf 17114718415) (lf 17114718415))) (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 8486511182484352008250) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1071944681372106760) (lf 15101206673) (lf 15101206673)) (node (lf 208915397443676) (lf 855785095410728998) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10000416900) (lf 981868287690604568) (lf 10000416900) (lf 10000416900)) (node (lf 136351858475160) (lf 136354072559706) (lf 136351858475160) (lf 136351858475160)) (node (lf 123160135155916) (lf 7305577262904345001996) (lf 123160135155916) (lf 123160135155916)) (lf 3277079)) (node (node (lf 6375596059) (lf 136347495432232) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1103512760522489876) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 7674728321559367811092) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 10200743947) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 109963377180726) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 7453115184498247565320) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007715) (lf 101166211137574) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 126452897726528) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 14630469696) (lf 11879702701) (lf 11879702701)) (node (lf 2023575) (lf 7305658325498614562824) (lf 2023575) (lf 2023575)) (node (lf 141304358887615) (lf 101166479114282) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12282159251) (lf 918817891968090136) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221098) (lf 9371981940512506298464) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070927) (lf 101165808320524) (lf 14967070927) (lf 14967070927)) (lf 3195173)) (node (node (lf 123705863905425) (lf 1026940568519524392) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026932878649892996) (lf 134701315784742) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108016365720846534) (lf 891800697216483350) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244369))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726504) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068262641749675245580) (lf 8486484158687564480566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 6272568599774962565128) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 891817190561988670) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 1117002668079775816) (lf 14026940557) (lf 14026940557)) (node (lf 20669939748) (lf 8043699260418551283784) (lf 20669939748) (lf 20669939748)) (node (lf 16711950489) (lf 882806691161735176) (lf 16711950489) (lf 16711950489)) (node (lf 3162371) (lf 909834889216999492) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 9372062965723380514840) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1103490769484300296) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490641) (lf 828744804740546580) (lf 141302345490641) (lf 141302345490641)) (lf 3211569)) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 1103489671851704356) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 7453250300183650320406) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p32248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1411250b585c203a2859c10703c542c603882bd01d142be24e8654a15b102425150ab896a1952852c1bd012a4292854c0d501ce0b8a853c3090ed5429608b90a386124042850c43d0949427e01c80a88e6b032c39a87f1103a189284ec71d0ee54216079847b210942662398065075a426284dc0652133100c1f3509781e612042e490848e631cc40655095906a1f6c252509381fa1952848c06508060faa847c4b901d11cc6398871d01011cde39b80caa11b1b442a7508b8da20e12844c0d101c60b8a843c71d0fbd421612a84050e0f019438350838e5a032a112c225045d26461b98990a103016c83fc189026d41f60328245007a01f283dc347070541e638e8780a03b019401f840b00fd3fc636886248ed7019480e87f10ed608b400780051fe1407603287210e82407280ad01504651e9e40d87a6a0ef09b417147758fe21dd27b6c05b1ed941d60fb829e8f931eac3e447638ec6032a839c1f704351cbe39780caa0e30b04326506fa0b20e9a805c1f5201541b60c08342a0d71c743945069822e051a12cc34704b13f860388fe0a0cf07447fd5065812e0962831c2d7074d41861b983a0a0bf212c3cdc83d0f3541763f187ab0e55416e07e829705c53fce04d80fd052e3fca82cc82b0f611aa635490578d7e20a441e883aa0ab05e42764fe1857a3f82829c6850d511f9e41e87e6a0a31cf43b94fbb85a2187432747999f761e62415c82d1055413e39a80caa09b0ba41804fbf87423efc3cc504b896a194a824c2e905fd411e0e8839ea08b106432a50438bd23d1a820c2ef06fe0d2a423c849108e3f22043c10102ea021a81fc48d01d140f624c856aa07707d410d503780de075418d81629ffb0ba481b477181963ff43b8476f906a1dba81cc8250ecd1c76412871ca05701a4124902a8293019c0a4501180ce404281bc2ff1f5e0d2a81ac8490f3140ce08490318b1607a2817c2ff0eff3f1c35447278efe1c9a816c7710eff1dfc16d502b807601f2814c8370e4d1c5e7f382da8daf1c5c36b5021906e1dc280ad0150ecd403e03490208ec71cb441a87248e1f03bc13b82da8e1b1f24065870f0e6d1c063b1876b0e021c3438c87c7201d1f0e39880ca8e0f032c39687310e021c1c38c87c3201f403c040502781960f9c3989025904a1f0a811c76b0fe21f1a810c1f3045d407e1d683eca03b01f40018146a0371c9c3bfc8370efd40660509017890e03a2809d01301951cf6412873ca02b209439850138e663de40a3501181961cc4383873d029d1e0e3868782a01f001c1f34739906a1ce27fbc0671fed403603e8fe581963f9438c500b859201c418c82388e9f206c3a75009858a0e6a7f6cfed0ec5401e0dd8146a00b0b241985003906a1d8a800c06d010d1d2e41b874a8f7f20d43df4fff81961d2c7fec8370e5d3fee15f839a9ff3072c1cd4ff7822e3fd606587310e0e1cf40a44ff380ae02ca08cc11902c51cfe39f881b0ed13fc60a3807d1fdf1ce47f6c8350e313fae386876a844b1dac065870d0e69087610e801d0449069e04e81a69fd307cc1164fe781961df47f2c8350e593f8e03882c91fc307d411c408d80da02327efc071059207d411d4fdd81a2034c1cd4fdb8d0a1b547eccf3d0d4d3f5e00f8fd58066086a20dc053083520e636a8717908e1c5c1ccc8390d7d06ae04e81aa872f0e6407183968f2f1bd431786ea8e2b1c543cb4faf9f5e1e627e9c1ff040219f27e8c5350ae13f3e0ad83309f9b1a1c2f786a69f9706640d84fc98d0a3eca7d0cfa10f313f1e4148787907a1e1a388c82b0e221ec41d04fc585a20e827e1c10903cd3ed635f85731f6a20ea7e0cf6f00693efe38b87ac9f7b1a3436b4fbb8e2e1eb41d14fb987460c3c7dbc7ad0f2321243c84fb5907a1fda7d9c6b50dad1e263c483a30e221ec27d8c8471f5f21243c24fad86023dc635f8f710f113eae24e864c9f5314ec3664fa785ce08a41864fa58d221baa3a4c16d0e271c4c3a44fa38fd21ff43cf47e590921f927d0c849104d3e7e08382e29f3b1c443ca830e9f371d647ccc82d0f113e5e162826a9f2b14ec21a84669f2715bc7c8c82b105a1fe27c7c6f30d653e36346837906193e2e00d803107ad3e260fc81f706c93e1e0fb828f04d5138627384e102553e160368103010d161e1db85869f0704dc01782209f030da41b24f7f81aa03940f14f7d80e61a7c1fb4f7b8f8a3de640d873e9eef027c1b288c29eeb036c07080349ee71afc4028f71905a20fa7b7c1f903f619f27b6c181026d3dae0c785029ed305d40f04f678c9a19541608f65893203a27b1c53d08d53d862a185729ebf04040e4817503c53d76080806d0316021a7adc10100da063420e80889eb3060c2814f578a7a11ba0f5c0cf01ba079a0f2c1eb01a2079250dca1b06d22a6a7aac0e303cd163603681030115161e050848f087515fe2c685870d9915e62bf85790d993d3605083b11e993d4e2448073081e0ebc1fb441b80da041420d808a9ea307342c0848b0ad53d3e0368105083602227a6c455090e10ea7a5c6bf074220ec41e87ae9e9307f41354f478d5216cc4148803907a200a140c2811e8b1afc3bd882110813d0e29e86cc9e83176c7984f3f8a5a142a79ec8271e7721244234f398252069279bc5fb0d593cd634486aa9e671ae4177836f06913cc60fe82c30481) (ReplayFast.packedGroup 6 0x1482796c26f20593c9620f808e9e47169487645d78bae11dc2408f228baf3cb423a8f248ba317442eb867ca213041c884516b81c607828b4c7c907c9436604b82b1068e43628b3c53d08cd459620285c901063fb67f6822ea0d30c24834873f0459458e85683d6a2c312241fb515f9fda08b28aec06f03aa03a28adc2bf05c5456634d86f70aae1bb28abc63f0dd14556315860ea06f05ec81b801b2001454e2cb85baa2a318a43075117855e07cc04b8069222d453e0bd8f84a1b701bc86d514d8c961b328a5c58103cd45260ec8394a28f0e741788364a28b0afc0ec90d09ecb07647b2476183e2096c3b08214a2871674308514187520f9289fc62b01d144f602f83d6a1e3075403790f0a27742b41ed51398552171c3104f65859a3d9289bc5970c213c2626e8f08a26b0ba41a45133883a0232898c033044144be17f8787225b1ebc1d0512b89121302894c3af07ad449e3fe87370e321f240409125800e0f92891c6c50ca94486872825ca23f1b9c1ce5117a09e3fac3ba9116a23b1fc43115107a20e0e5288dc7730376045c1995119804a086a88bc22d04ba0c1c87251159ede088a889cfed217d444638e8080a21f125c1d783f6a21b19fc19e510b80a24002884c16503c1441e16686e8a20b1724881c3a907cd440613680b2a1ff1a6c37450fd8376045c0a450fb8976195287cc49701d11b7e16686df073543de37382cd073916de7b985b6a1cb0d141ca50dd81fe118405b50d3875e0f6a816c2a703e240b412d50cb8d7e43063db83a2a15b0ed41d9867ca14b06fc3fe509f859a1b7c1ce509b8dee1a6c2ab86e8a12f1e443c247618ec21dca846c109098142163b48f79029d420e07f80b2a0831a8c19a47a3a0421e8a811c6a306590cce39e814e86570cac33a8332a03f08cc81183e6a02b045c0a74549838a15227f8c4851fe11d8e0498762844b01a41124ffd80d2405236bc6b50dad3f6e07b90ca9f7b02648424f838552425a380c06b0e013dde03490e484b3025c12c4f3f81ea42b2424c09921812116242908c90870ad4852484188fa407a41fc09d1eed20f602d8f82906f01cc869483588ea426a416c093213d209635c8ffc90471ae482048218d6a3f6a40fc6b51f790206032808080fb019403e408380ca020a03fc06500fd021603280848a1b1adc28645098d6e1422116c069045902a604980a884b7025c12d419b812a066a1f4c06b07d10f9e03583e6884f026421343e580d60f921f6c06b07d90fae03583ea846301a4118423580d208d2117c069045d08ce0348232829f019c0a7414b80ce052a0a6c0670299051e0338146884b02642124429813210a212ec09704b910ae04c842a8da71ad436943498d720d22287c6b70a1d142e35b850a903b1adc79f434f8d720d3a1a6c6b906990d2e35c834a8dab1ad436a46d98d6a1b6240dc17721b91e5641687948e8f20b43a34805905a201240bc83d10451de641e87788eaf20f43ab4705904a1c12407c825101d1d8641287608ffb20d484146ff906a1bfa3e5c835102d1ee641a87ca8f6f1ee43db47a18f721e823c7c7b90f1d1d763dc875c8ff71ff43fd47e98ffa1fa23ecc7fd0fb11d6e3fe875a9017208440547d790421f5a403c821100d199e42486668f571eac40f48138f56204a3f9c7ab0fe51f8e3d587e28fe31fc440e48118fe220423f7c81b0fdd1c0e41b87028f7b20dc3de475f906e1d7a35fc8450d7d20ee42186be904720ec35f481590821afa385c83f0d7d199e41186668c37205430d40158e160052384c70900291c1638280148e071c0c00a46ff8dfe00521c1c347037a0ac41c150bf80d242fa803c11700ce401a87ac0f9009a40027cbc09f1f2d3e3e33f8f8e9f0f027c7c3443b814210ea05cc09b017102de04d80b68b7b1a042de4f4180e23d0211cc071047109060388240847b01c411e423b80e208ea11fc071047d09ae04f826a9e93027c7a443f780e60fda0b1c06f02c502260368088811f01b404740b5813602d2059c09b016516ee34085ba8b831a042e045bf8d0216fa045c06d01151ace33f86b29e73027479c41a5813a06920d1c09d034506a604e81a88b1b01442c64f5b80a63d6a798c0711e6143ce37b86cca1e30b3481f50ef80de07240bb816282df31c40d68c5e82330724037816f023143b62d180348ef720843bd502b81e640aa875c1c903c135966b281ad1b3d021e03781c902ea021a834c1bd00d20c2483450e98b1607922a4d011029e15243a087a907091e9639e87a4a1cf15ac83dc4c50a4d3fa631486ef8dea1bba3d4c7f10f511d9e15a8069037a41ec3b38fe8a1cb0ad40de83471fd20e143b3c767104a1e923eac7ab0fa93e160288f84a1c7123423550e180620f7286fc09d03a6434286ec07103920c740b150db839203a2813c03307b91cce0fa82208a97100481340cb81961ccc40d87ef0a9543663b8825c9e9f014c7a750d780da014404550d58e66032a7aec0511eb9434e085848901d1434608590cf891603a23b1c763015143361a38897119e0de445b408782c6006c04350cb88061292864c49709d9431e04b9010a12b1efc38c472d8196425439650c58e961f02861c05d027943061d6842aa02b405406550bf855e3fa285ec7c10f9b20dc3e650bb813e0aec07450b9820e078285bc06501961cb441a87190102)) (q (ReplayFast.packedGroup 6 0x8d28bac1c1029d10b629d842d22e94a1607c808a8eef096c3bb92838f561882727ce4f0c414a068d486aca4ff04cc4b7527d8c5e1a64374527b8d0e1a9a93cc6a30cf949de0ad86a309ee49d6262852107be13b2939c1cb2409478e2cb913723c6182a938c43508d947762ca85ba8faf16f42dd805f23b9114e40a87d708a549be29685430a1149b61e483d10069438600d90e0850f185c10682d7050d49ae1bc83a2a287028404f9142a4d3336476083ff1d85499e1148ecaa4cb16541f885e29fdb3fb404052638a6a464a930c6950d65497e1b687978d321e5a92ec0d924b700ac11c5207a40e15c2457c53d115d496630e86d4a4af189c327525590521e1c8265253860249463c7924f90661aaa926c09b0032027c01582210541492e04d809f053d45be2d98f71900e1e2a740c2e706011cd623f87349c9f1fc48274e439c8621f42f488809c8717c42fb892c9c7b3dc48244d619ac220a26adc89b068e390a474c20b042221f2457c0a1013612d4235489b813e226c45781ad1b2522be04d809f1ab52226099886088833644632824d1b4905c601c807c823323a444481190052035c0b180d9072a38f40b884f9088214ac2988fb91241110617786b901ae0334050809d1c9e1e841a58199124213148b78e19115e14a40f3892b1212212c4278541102e1fec2b984411d01393e04e8851115e24840cc8e4e915f028404e84c5115e14a449b8541103d38f601480d702c613e4459417182ee05c472148e99112046401480d702c613e44744e3b813a38ea474c8b306de239246dd17f054122d640a88070b61226e04f809d1c792226444811911b623a445a8373113523a61b7837f11d1236e46d888906da1b0c34d84d90dd9461623d9184a493165433e52478542491600c802b044122be050809d098a158429448ab8142027c8a8488991b60464455889b0a561ae486586cb0136027c4578889053e0a84168820707423e763d78d618f0e4122455c0d701b20e5408c802902c603340508d61115645bc0f38e4302e239c2721c09b013a22de45b8e429ac31a2417781431f39236e08c802901ae058c0bf88db02f2491246dcfb9115522de6cc81ad1ac122ae08c88ab028622dc46d430f8e2a0c3a922c19924891c5638a88329f3b06641a58f9d0f3922be050809f0c2e22ba7dcc0a1013a41ea6b9c03900fe41ac41648afa26e22ba45bc68905de0dbc7dc411982e6046244bc6290ca505ce01480d702fe058a08cc02901ae058c0b988b7112e035c06c8395019a026c04e811903ce456446783791c9e35cc0d68db682e7491404d8d5f035a05cc6cb5245813a3902921c2c303fa08ea920c40b04a616b44e24fef9fde051a91fc2bd247148f64ea89cd0786270a13ec787102e09f418242038406081433e523b812e0a9c827523983ea08ea91bc47b075a0fb485e842a8dff01a40f786fea46b11fc1d685cb07d948ce2e583eaa46314ec8d8522f84aa3b2a916c2b5038a1f0a915c0ef18ad48a60e581c91c2d489e0e8835b034548960839223839603a2910c107243f0734074521d85760a2490dc1f704d5442e080910a908f211c413521980be44ea90bd20501d202741b25215888610fc69e52138682072c27881e8a423042407d8d42a30346041f5520f860e063c19c520d80b604f2905c2bf0729482684384a4a40f1fec41d5205813e0b1407452038222045c6964ff580ce3fd2900c27103e641928ffc05f006947f60f8827320c947ee37b86e8a3f304040c68088a3ef02bc14f51f5854e07c4137825aa3e7120c2e283e68e4f1c9c05443df891e0f7a8f8c1d106b60b141ca51ef86b63e5a8f6c4ef07ad02de07e80b6a3d73e643d851e98b2616ca8f3c69702831be4359413b8282006c09d51e5858a0e728f1c2c71f0d0f7e1db83f687ab0f5400f83dea3c31be436651df81fe02da8eec3b107ad476e173878f05fd47662a1852d0ae10d361b9834ca3a314ec3428597086a14848e8860aa3af056c8eac6a309d9474e351832ea3a318742a086d2a39f0b9c1bc830e876719dc2de85bb00be0ecc1eb51cd886a45ba8e5c6fd0d994726351815b065d471e1318f80a38b150429151c38b2e182a8e0c53b086a14828dfc5990b7546f62cd8034a3771b1432651b98a8614328dbc6850d5546ce8d98300a36b166c2cc8034a367197435551b1898a148a85ac2df216946be1b486cca35b18dc07451ab8c521ba28d4d0590745469e34d86eca34b19ac30651a384c618328d0c7e90a19467e35f86570d5546761cc82e9206a0d3a8cdc26306bd4666314864ca32f18a4375519585d20d3a8c9d0570d55464629a8095012606ca8c7c79d10561aaa8c6c48b097e03a2823c2c506b6411a8c5c0690f8e40947f587c3001608ba8c4c09908fe1ff28c3c09b01f603a272bc01b0435386629d85269bb3016405a4385868e0e126eacdd5037638626eacdd91baa070c72b4dd9838206f40e28dd8a29704248a54e19837e06f470c5185875a10148c1c3e72303425404050cf839a04248674f7b80ce21047bd814e8e4b1ce4392517f8d0208828bec03f01e609542058080a2f716743055179807e0ffc1f3909500fd45de02680b4a2eb157c2628520a2e7073c09081a2a2e307041848146a2df131429c85510a4145b60e381a2a1db03c40228449015140b60d181a70252) (ReplayFast.packedGroup 6 0xaa412480f3019e005c880507f881a102c74584611d09162629d846a8b07160c2c44dd180e6005c012917f1801372e00b91189b8f01b40398d0118de32d26dec09703e61c0a6dcc6cf073931be0c78c6b81ba033c0f0492781ba008c1a881a2922f249c0368c6b124e01cc0368917262e31ba2c4c5890d99345e03980710d3e178a631c4011a2d245e48b892718c601b41fe931118d9318e036931718ed249e631840b124e245c039931300e64c5c6e34db58d3e13b26c1c2770151318e0398917124e3bf498b8dbc924f245c0399313122e0ffc202892703123702493c91707fe101496d8dc0922f0fe40138017122e0f5a492d1ed0981245e6dc8023002e41fc4928927122e318c20284b51b99318e03684b518e5245e4938917124a318c2028c63087a1204038806f00c637346d98d8308aa070c6e58099075a4c5491a8dd10c9236d4995816525ae369298ac7c118e31f342134c6380da10f424080dd00e2018c0118c7318ce115463883ad18ee172442087c10f9a10942828507034a318a493c92500da100c2008c76924b01cc4929315124d129e21e84a6a62b4c5c6dc49259b72249498b80730b163672492cdb9262e4c5496b8924a62b01cc0c78d9c9b7301cc98a8db8a6671e3c1825315a6660fe448b931500da009c00b83d708aa340c21e8d09075a01b40388cd90902037403180230b9221043e087cd084a141428381a519354c5648b848126660fe4013801707ae118422a807100de018c20293151e26384c7658d790132070c07693351dce4cac0b292daa66b01c4765806f1c26009c00b83d708aa3c4c03186491e364b6c15b923502ca4ca2999c06d26664cd468284051e294cd6999806d080631ae9888c6aa66701cc6dcd3111b714cc633d867509d94cbe353932d9f8e0c02995c0f304920aa43fe8ff50e32000c03e532783e60892807c2af201d4c8e183839ca63b211c82952eb888a109295dc0cf002e02d2955c2432555494601380170d020f6a6e7c69d25753716928904c9b8734241fe8cfe922f4c4448b4dbb8cba0c02494c8290f0e3a02493cdc300e601b44948c6e922f249c039806d18de245c6e18929881a371a492c0731b39245e48b892700e637146e3857b11de24a42f78924924f249c20184051b9a36ec6e7857b2639249e4938db189e223ba493c06d00e2319c63a89171b6213cc4948c770b9224962fa8927261224926d8c06d264e15ec9758c72922f15b46d8932300da01c46338c7500e631bc1fc8027002e135c63b83fd0b9231b41ed92b5122d4ca63e290251ef21f0c0048148a64f0fe428153238ada36c4039806d26464c5c6804d1787fa345a992d02507d94c8e96d8db100da062468483f900da36c40388cd9004e005c1fe85c919fe0f6c9848916a64316542de4cfb99f6339a98fc18906854c5e0c492daa5ff0ad48534db19b624c5c1fc88ef25fd36c698b8db1080a4c7698c8da4a6371e1c18250bd875a11ec07080dd0b8617942b58505217a0fb26d8c3f911de01cc0388027002e36c46e3840b049a36f498d887f26120f6a98dc5ef11054c660c792d6a62f01cc9888db9262b10146dd5313a626102c1ff8f0ea6273bf42028f04a623008c00b813ea203440416d530f9dba09c47724e459c8a06b46b1530d8d021b32985c07300de377c0b38d9ca6131a7c95a53078d0a1b4a982c69f0b3a179a981c4350c154c063fd8fd0a5ff062428145e58d32179297ec18f03d142f685e8424a5f70dcc7e452f9875a10927fbc1bb1fed4bde41492f58f0e0bfa979c20f2091495692a86aca5e3315c0d68c90a5c30374067816525c14bbe3c4904ca5db01cc0368d0108023422975c07300da31dc2008c6ea5a33e3c9685183802600148c14c8580e601bc0368c8d08023212974c4031d194b9e039806d197a100465a52bd8046005c09e92bf25794b9637c9260a5c716cc32f870aa5c3078c96952df8a5a1b5a96ac7190f7e0f92115d07d0e3208ac3fe512f85ce44ba8bcc3a922f13dc67b882fea0f341e416d52d380de376c0368cae9bb7365c0b38ddc91df4b4c0b284f525ae01cc038806f25be23bc0b38ddf1bc64b546ed48efa5a613d40b292d725b64b7c0398d9d1b4a101447752df82ca4b6c96b806d25bb04cc6325085a10a08d296dc023002e04f296cc1671c1d4b5e06e80cf03d14b56202824d10e14b4e27c885ca5a3037c06e807100de0cac34b833105e20e6a967c379103e4b361d092cb8f6e214267dc24319f5179603980710c5e1792964c4051c6133161258cc4a58f04cc82652c59952092c65652c3a53a32f272ec24d04aa3972960c28905c54afe099885ca57b01c4036844098d336d4634824d1b594aee038806f07160bc419a4f8f8d223e3a95cc249048a3a7a95bc01307d94ad60398071256716542f148db8d92236a958d001003a08e2957c71f0f8a100c1f2800700fd4ab630386090bbd4aae15482248e031c0411752a99f6e0e8a953c36906c14a960f792a3856e08ba888c4a322221f7a950c04d01f20222899c05322653dd67ba83f6a53f125c1fb529d9cde092473151578dea455a94dc59d0bbd4a6622e9297876210ea94ac69d0dd54a4e15680ef0f854a467e98238a51f109c31087f10fa54a36283819aa117071415c908aa02b06ec80a528b80ce070c8275289898e0eec33e5287855e))) (q (q (ReplayFast.packedGroup 6 0xde436a5369a16a194a2f3c69f0bcd4d9e7d791349f430dcc8298fa122694d968268fc720a54d8e1dd83b10b75081610281f70b794d860e7812103494d7e97b86aca6bb1e247404dbb902e1c2c4148f991b761a9a9adc4f902754d661c4832ea6af1a4c2ef53558f0a0bfa953c36d254d4d4e98d8828a6a300d417c934f899219f29a6c67709d94d2e264815f23a94d26264812aa68f150c98e534580be08829a1d1eb074d4d0607b872ca67f0e9c82c86a6a67b0ae43b151e18cfe478299dc01f04414ce637e858e9f233e4435653379f2215da99ad1951f5e41227dfcfbf2269211e42386aa925324a479a532da65a3cd298bd1a91e694c4e1e982190b7d4c467cc8300a6172eec5d986d1177d4bf60e381e0a5db071c074518f8d0a463a973c37310494b6e35a88171052414a96cc41d03254b5e20a9304a5a71a44376519d8d724672964c6b50d0a464a82bd0570d594abe0e381e6a22303d48885165849a459286cc1bd21b14a7607a92ae9cbb397494e529381264a4a933c5f124cd4aee07b82dca45b01a49164f7b83863dea1c2c2b1070941a615a90689fb711e47ed4dc3820e079a6c1c49d1b85010e0218d82a5630af49584c63880a318a946c1bf251949c629d9270a467120c9195225857e48928dcc52d237143ee37e90fa84b30ac412c52ab88fe10aa951c47b109121160e28844908301ac4204f618a5a3d82853c1ff214d32a60e98ca89b97074c6e5528f86f2207a942c1d921ed452e0e6914a905b03b4416527d8dea49f2026c04d25093e963798fa49e930b0c7a452878b961c02915c095012e4652900c499058e03a28f7c6b51029248e35a86b71245460e33a835ea2ef20ac353517183ea08e288cc5ed041a185c8f45101857a08fa85ec02f00360882853c315047941fe0fa823c8463460c11850778cf2178a815c5970b793f6607987009f9719ec1984701a3061c0278fc49903b21b9c2b54f1d83e64a1a741c561236139fe37b86ec9cd3016c09f4e639646186451a4dc3880639826dec6a10b2a177a65fc73f029903e607c9176843f07dc10f497f92fe01ec4fb4cb78a623f2a656c6851fb21b4a655c04b080e16b41e24ca9892214742b54c9b8d3e177a642c1f504813206131829a98f70af411d4c6f80b202ca62bd02507c9245e30a8f4681c3172c951402780de01b401380e118de0374067891718ae4bf463d4c57880a01bc62b8e7f1bc5315e201806f01ba033c97e8de0922f009c637891718ae10142c5806f1bc5315e48b858b00de01b40138c7a922f009c48b806f00da3214644491798de009c03784032591009e01392bf122d1bfe3698f3d0d5503160f792aa804f31bc48b80e1018a326c6e18e63031e01b465c8c5707f2063c0b2806d004e10f46408649195232dc65e8cbf08f60eb42e486fe995301c40368ca8990301c40368ca90082028c088806d195a32dc91582a908f60eb464081bb038232446588cab0f820fb42e48cbc995701b403180231b7a489c6554c8180c601040518093022201b4011901319020c246de8cb11956489c9784c57831e01b47348f1d18ad39a60c7806d1971370e1fc8c9b1b860314070818f00da32e406280e11cc7063c9734dcb8a3a06926e1c455004d36e6336866909d9359e10d85be993731bc07080c5031e326c0368cbc993701b41fe8cb299031cec0a44927860e47c21f1cdb90c490316070818f18de0ffc20283e3018a3c7474340c598de1014070818f00e2398c1f18c6f080a0ffc48b803b01c2063c08889271d0e10140c7816507f24944013845f1ace031472d8dcb2299249e070818f18de245c49380ed01e63572493c18f02ca249c6404027804e005c1eb4c81880a39ba493c4052056092415487210f060b6c6b3826d022240ac38c873922e210140128271035a392474191ef1cd11bfe15b928e87c731bc070818f0806101474840c583de091404980ed20fa1c6439c90030dfe05241f180c5045d249629a857683d71bd436640e1922e04b407092d302ca01b4637806f03d63204201892525b107ae03680e1122e059c0b2812d25a624940f58d04924b162c96b41eb81c2245c0b392ec81c301b40f580e125da3412070cc6f00da03840f58dc281c3245c036806f03d63204088807119b22de463780e1087a115422f8d0308f60eb44928c710e7645c478f8cfd038606ec6838c9b124e453468490bd19ea1724125887e9e3f07ac036891700de377c640492580da07ac2c58cae81c30fe407080cf004e005c49241eb98de10142018f1518de10140f58e7a9bbf04440a44dc783860522637cdc700e631bc6ef8f0f081a3c2c0f5c58b03d53c76067801708c202d2637cc6f1bbd39fe06e80cf031e40c2730ce610812102c7934e619e3a103478f4dcb852a372a72cc40b1871377e6e3891700e644047368ddf257601cc83f8e8c9bbf01cc6b180ed00de377c0388e61025a4c2c01d80df01ba033c0118e4503460d1483b8e7f03820ad485382451cb20b8c13682892232399a83bc02301ba068c1a280df019e01cc9138e6720ee446603880731cc207cc15780ed20ca1dcc38e807d049a3a32880c91700e601bc6ef811100e239840968dc726160374011902b05521c643b7873922e239fc8808d631c8a489c0d18e67068a4802880c9171b8e01cc096930b00e2398481587210f06) (ReplayFast.packedGroup 6 0xd0a837d06f236d531e2fd85ef13e95316a469279898a49e2a61d0e70a49530615d82c10c1952fe2cb93210c4e487430654bd857609aa7ead1dd1faa4c82a15c0d12855524e2cb85bd292652ee02f85baa86319e40fc9430a973073c09081629caf00bc72b54b7876200d2a5ac541263952ce4e982291689175e23e85d6a963150c65643b9877210ea3c4c78905fd52be196817f06693f3e0ad8fcf23a652b6164823aa95712541fb54a995960dbc54654a786e60e8aa52c597238618440fb9496a94710c423354a1a2c24a7c32851cfa74a425c8e75473804e33d4438542d8c4e470a187c685061e46da4f1c54313c54ae6350948d0cf92a6ea398a9a96430dcc52349b1964217c44e54993934226c41b789c0932350b44c8899299eb33d466392b91d29527e1059048a93b2b9c1b98ab48a5b14b45a4549b880210346805499899e135c7b7534f8d464d3aa4bc611292b18b413554938b2e184483985bca923502c8c9548d85e6523286ec05921b9523e18b867ca90f137c269867c99eb521c67a548d85ea00d2a45c48b098150b61bc837f13452bde165823a958f1a14a1646d98da61b643458ac706e62bda37fc6850dfd4cae034932aa91314cca444a9b95360dfc52d5489893e15daa43c24f04863362a42cd091dcf3b9c1248ecaa90749b4a40c6a309920bd433e547f8a8232b2820cf1f0ad6075c8204fcf8d463f3aa3ec15b065551ee8eb8502a8f30dcc1a4547786de257267aceb9257233d2a3aca9306fe2952a39c37906e6293a426c16123a91e563ca884ca8cf047408f867ca847508c35944c7a8ce3ae41268cf4877b131c1de5367a0920dcc9b3547191c651be43685f111bd51b66b090529f633ec49b5546b84523e3286cc1f321b151a62ac816109d9519e125825519b15196371867ca8c71a7c2f053f584224fd2a30c0d301a20e72a2fc3430661485e25884bf242d349e03d8d26a8bb0afc1ce545b87161e5aa2cc38b22b1515e1bc83a0a8ab155c93e545386721aca25bd2cb0da90e361c686370dd512ae25b84ab01d14fc69f885b2a8a3199428548478d0a211a9c1c39d059a0b24982459f898e167c9c1544f81ee1292a26c6f50dd9512e37a862f24fa193c8a2864ca8931bd437554478dea4a524f4c5e90bee27a2a22c3391f1d510e16b89d2931f08444c7452d8a5a2d02a20c3370d6550fe32d881ca87b4a3c7d8cfb1274950ee8f58300a8730c14a1bc7870e8950d611485cea1f301cc87c543380aa04f2948c2cb252150c62dd942f80be086aa16c6ab1e7a1b52a15c0e5098150a63d79062a84f4ed435f5425898e19f2a11c5010671508693685ba9fab017c7ea83d6a3cb0d948f28360a83f205c42586d2a8331654a0c541d859608e2a0dc5950b7d50661f88c9aa82f15043764f939f261aaaa0ac15b2081504e00e803307ad49263409248a8232bf42998b0aa33f467c3c782ff0cc219748c9540f85ae0e82a06c2f706bd502e34286890d0e2a2aa04c36106c6027c17b5407813a027c1b142f785ee0be401a519f9066467aa02c35f0c0a19f2a01c68103d550063429252a59b4b3436a53ff84160bfa9fec20b27494fee40b93f98f5e0e9a9f7d3ef036d4fde13b8304a7571bcc9d55311a622195c3309252a7eb414c9f9cf471052198c97a53f18cba3dc2388c36d0e214fbe3ac875d1f321afc3308300a7db14d40d84f458c2e3d129f5c13326b93d161088f44a7d30844107898c96af14d42988b56a7cf01ec0b6538181ce4e029f2c5f513654f8e350839ca7c319e41af49978bee265a988d1930e16197498853df8d0a1a1c59b53dd8b36085c2de53db85ce4d7a9ecc2d126dd4f5e1bc8f4aa7ab19fc17886970cf94f4e298853516711c4638886a6a7a318741688652a79f0bc41b3512f86f244ba9e6c617102d2616108820f13094f2e0189146a7931fc43e34805900a1ec29e3c05f07b54f162f889dca7871a2c36953c18cba0bfa9dfc6750cf2177a8a3c1a5228e0d8a958c1032561263e107898ea087164c34390428ccf0b9c3478666a77b205c414927aa7772c2c2fd89d2a37b17042de83d323793f161b68fc4a77314d45a253b78a6a2b82838d0710ca94ed63db9062a76717cc6d252498d4649228b5c10722d60b8a97bd2f71e694ec625a858ea75f12cc32653ad896a19329d5c6910dd102e602b80b8a75318749d3c2d10ca14e9617382fea6674ccc35f43bb8066007c1dd53a38df219329d0c10b05c542be25d864c9e8b476c35f4d6785a242ba3eccf4505091146053883b0fb211421ddc3bb0762359a9cfc5350a6e2c929cec05701694e6e29b8b2aa73314dc56c524f8d0a0e94927539786f2432a93dc5e924f54e5614d829f00ae02d407f8654a6bb0de49ae43a58eba1edc1b48f8106be06541b681b3074a028c168829ea72706548d85391890e124c329538f899a068429151e9841e47a28a3c1a5228d460e8c186eca71b29bc1bc8b40a717071c0e58362a7130bc41c4835ea70f3e041af81d103493dce7b985b2a5ef0b9c97b5385859a194a9c1c69f0cf927b62fd85ef13d94d4e9a986aaa70303941ce537f8cb63eca9bec69b0cf94dee1b79316a5a71bcc9695379804e23f2468c02711a14dde1bc9316a6eb07441cd5373820a022a37dc67f0df61b329b8c2d1074d4dbe83786aaa6db0d0c5fd536b8d1a)) (q (ReplayFast.packedGroup 6 0x33cc862c841218a4a32665d14319954a6e34c862f2535577e06c80d706320e72665d5df2bce332c2f685eb09ea21ca665c0d9003200ac665887cabcf24bc2f68884abcb00b400c84bb115e578e1ee8420abc3131429455df9102036400c802b199708ec66f82470442332aaeec537102d576e29a8aaeabb300c42658e192aca1482aebc369051a0afc1b281d101d1575635e958d8bee5632ae9c5311559574629a853115d5573e01a81a1281157362cb803104c60be48d191371f02124c0d0843aab97027c0509136ab93098c1b48c81054203f405a44b78ac243fa180c373096e529a098c2ed02620c02ae2c535102d570e1b9951f294d56be5c295c3189941ae835882ca0ab102c2068405187656bc6224d17839619ac3348d172b9203a41fa95c520a95726335866905920b342f055c78d8e439c04e80e8a0ab19a43369054ab8b3d942ef55c38806311aae0c8032b7f4bd433185b4ab7b18547ea414b8222052aaddc33b186156e622e8dd8a263017c89883daab6f198c17f55b5ab2628daad9c68100a208840fb821d0d9201342c6829eab634254a9f55938c2e564aad7c05f21a556b605782a2ab5711846ec55a98382377aad3c0f52a1156960fb954aa35b19fc58851578d1246b22b3c56722ad434e34090d2ab470394360848b1ecd568633f833d184d046633786c91de60462acfd5010c99567625e86549fcf03dc7f3559b8d420cd2a1ac59d0c194e8e107946ca2031a3ca1a4fa58c521bcc9d18fa50c9d40ee81d91010c9d56667658e1306123beaacbc59d0c721832acac6b91e95564e1088fd4ab230c8411c558f8c5e1a641f885deab1b083c7ea558b92225412a7ad4f50069540624c9500ab131a6c2b486ec8e2b0dfc34485f12a361c5482954d183a65342ac3c4c50771546e114951a99f7561c67d8cd0ab0f561c12482451d4d561e74b824f1d79339e128824319cd4fd6342861727e93e969d591451f4956162a19306ab0714e40d2558186fe0bbc1a4557f84c60d8c1af8679024e372c30854d58b3a5352720ce411abd459e25a9166aafb189c8bd5503813e0b1ca814af99dea172475f4a99856a08ca52ccaf915320dfc52c528789064a1aabdc0ed0101544e34782292a2550fe2a18f3b0fca50fc36952cba59649aa5eacbd5035a2e3a720c1ad1c812816107820b1409496e92d80e8aaf309540425577807a01fa9fcc24927f155d611f823b063e3f4a132c63d04ca1832ab9c20304d555c60e8835b205955be28281a4aadb0ed41ec556b849a17243805569875a11ec1f35567807201faab2c1d303453ebe7d7834aa57716e45174fe7855a3f9c95d4f25820a3c92ab1c0510b760882ab0c1fd058608e2aafc10103d14a962e392a50eda204c2ff555da3160f9c112c00d00260892aadc5c507da4f269e486208623019c0348310a7e710d470c53f18a721554291503b859608fa7eacfd50cb24fc27ead3f30d4d32161658c84941b41245064a2d945a261a518c473094928be02f8222945b3f5451885f10bee17ec5178a2d143e0fc434f859523ba40ec9904fd5930e13d47ea503b87a240ec2f14fd5943e17cc2fc8a2f1faa28b284bd097274955663fb83a71acf359c2bb5557892210eaaaac59d0bc1554e9c8862b0c15554621c8520aa9f14dc96d554d85de14d40d9836f0eaa40d41a5554b80be52da773c075098e3b9a8e7c68d239d55262e585c71e1d3f661548fd8a02f071c04e8109202d551e0e381a30046461a398c0650e61551604f809b053a2192655c43f1955550e0e18ddeaa83027c16180e8aa7f11ec1d683e4aa7b07240bb81e2aa77070c0a7553981fe121c22c80b5003e10eaa9bc5970c1954d6314864eaa3f547c3d755338c521832a98d4170ae154be1b69416aa5b03cc040552b8b3a468aa94c2e92801549e34a88e2aa4b0dbca8e55238a66205aa90c4230c15547e3cd951d85d20d2aa8dc2ef061954661ff8f20aa2f059c65e551580e201bc33c86710661544e177836f0619544631491c2aa1f19e419a519b86d2466aa86d1a304c64f82a85c5db15ed4a7623a929ca5770ab495d4385837a0e122ebc5410bad0e3637a838c99030da4640404381de010aa6cc53929b108ae034822a8a93019c2a44ff185723fc239ac0990e69404e0339012a653019c9945509881200fc03f53f98ed21c7c03e8005045d3fde04a8ff6a7ef01447e0534384f64fda13ed343209909ee35d827b04fa4fe29fbc8170e161ebc7cc93f7074d14be297870aaa0f013c0445505a8961e5aa81c109207d3e6e65b8f9b209946b68d486a68c6b18d48d6455b8ab6455aa80c2c1244150eea1d94a6a9ff150c40f54fd80a60232a7dc09b014211b2a7cc09d0142149aa7bc15f066153d6a46934ea9e719ec8e948c5868e141c46254f185d20dcc3c454ef8c661942a76c6730cea04aaa75c5c10b7a16641eb54e98cf219c419754e78bb219f24a3c373128d53960ec839aa9c7074c07454e18d42178aa54d4a915f5537e2cd85bca9bb0a2432954258d465092a6dc62d2982194aa6cc5512361376e6ed8caea9af0ba4a6654d58c4e1832a69c65d1f653c1e12b91349de7027404f8364911b3bcc78186d11e0d216642c886500f62232a5bc0a1296d53460ec8360a99f1b1432749f986f20dcc4fc54cd86e60d2aa65c0cd01b20b8aa64c32d282a) (q (ReplayFast.packedGroup 6 0x224c4668699279e21f4171821b1d260c6474f4699814a221412682531126233406d80d901ae008406680190056496c19d8ee71d2a0b8c11087eb0d3257aa449c885014a094c12a88e51f3a0e9a111c09f2b96088c49740a5ab960292440c2f11de521f604f809d05e23e023f6ce3b1b2206b46ac47eb8136027c4598933110a0cec34782290fd60b9caf5836906da0a841868207212d1fae06c80d7072a00ac12088b311ca2334499836f15f11f4e9878d748fa339146ce469981b2035c959869907391e8e33a90768a23026c04f8d351a6209bc69b44259a6216b469e40a5814a10940668019011614048004425925e027c44282238bda53544994173813e02740b940a5813e02742128223014a05ce1c593ce814b088c21280a519961444af385c50b921b3c18380d90136006404f802b013a3e3c11d82211982335464a8c5919d207c4139817319b60e143d1825882e71b3c18d86e718fa05cc672451181b2006404f802b013a24b446588e104762204110820f2092324c6618cc10f0e0d1c125912c8447029406c80d70446144449a88cb073623841b980d9003200ac11d88810442336c1238cc88a23088c0528ccb0b9214442f680d901ae00ac1cd823b110e21ac6588cda8a23036406b802b126223241cd88dd06e608ec66d4223884a029466580d90032027c015809d05e23e0411185110b921f4444988e9047633023e8cccb0b9200640158223014a17b406c802b047621941088cc08a230064015809f013a0bc47c0822301b203344968895042208ec44082e309f733146604425814a332c45584fb0b9224cc212893511621a3406c80d7013e027430e816f0cf20e741b388e10602232a27dc0d90056090406b809f013a335464a816f0cf20e7466d8367219910962e480a1005a006404f84f511f60f6c1fe8ced1a2a346c157847b075a556a0b9c09d192a06ec0508ce1075a11ec01680190a0e153c3f687eb204a1f341f2842507f20ff421e83d919b905be050809f0c21029606c80d7253602949f184fb02e605bc0a1934d0bc6029494d95df02824a6c27d8173125e24dc49088850bf223fcaf2892b0a86341a27dc0a1013a578494d80a509f6036c06c80d700420334050809d21ce571c36585110d3e036406b87d10cf23bcc1cd47d181b200ac2f195910cf913ee050809d0a72149c33986770bc6577caf286fd0d6624bc44285f911fd05be2e18ccb02de13640b985050142321c1d6847b0136314c0168019013a13141f68e190f820f743e692eb190505ce94d8ccb01b6035c01680190ad620f4277857b07b6318c47f416f814a4a6c050809f013a05bc64b8cef18fe33cc28384fa82df05bc94d80a501ae05cc9c180a10636340a0b9d29b014a332c0b984fb81ae4e0c050809d0d420c6c19294e10cee14a40a0892082e70eb423d85c301b2035c04e83ed0f8e3fac1ce8307064a3c7464a850719c905be6658c8b0142321c1d6809d18f2120428385c30856120499287ce814b4a6c2e18ccb00d6028404d8091005a006404f809d2bda21f4467817318ba13ec6ea816f18f2314c63f8c8b190e141c1588481075a152c64480a5084a10f42228c8308320f62052c2b1068e1f4c3e887d50eea1d3c39b928d014a003c12c454b80d603c42a544fb98ba036c01680d7019a028404d8019013e027441e8c5f18aa316c67784fb21ce14ec27a84c107ba33ac67844fb813e0284677809b18b600b400c84fb07b615ec4758cec98ab028404d802d003202741a38c551942318427d83db0af6327c475c46918c623aa630c09d01ae033427c81e31921317e41e80db005a035c01080cd0142006404e8c5f21ce1b2c29d84f5281213041ee8c631175317e050802d0032027c04e84fb0a720f6c293857b0cf6318c1b388ba907b036c06b84f10ad505be43e88cf18ba170c04d8029013e02740b78c61194a33cc1a382b1107a1f0481091fd199e06b465d8f6d18e920f60508d23075a11ec1f6416f8b8602840168019013e02742408c99194233bc1a382b102de0fb41f583a907f20f6c68a416f813a02846508117013e33bc04d8c5f0f821f148108f7923fa371c666816f02ca20f264cc5c30136027442087c10e96327464c8c55068e045c9464c9d90821f143f78f790902070404f809d192e045c28390152bd20dfc2a74c998b8621048128481038201ac048809d0562329c3e180ef01e23264651925d0c924c1262ec5c3014202746868c9d18ba329c6884c5d8142343404d8c5d005a006467b84fb07b615ec6318d0b08d223ae22288ea99ef0284686809b18ba036c01680d7019a006404e90e70ad614ec27a84c107ba343c675cc63088623aa653c507246d233e349814090fb1a4c0a0809d013e4f3c06b80cd003200ac19b822110fa233c65888c910d617e410788bb09f607a46534cb1803200ac110809f013a0dcc46e8cb110dd233e00c802b0442027c04e8931119e221c658c20f2bdd21f600c802b0442027404f93cf0136317464e8ceb199209cc658887d10d532c666480d704a233dc85c8cb090fb21f443795450b560b440d79594abdb57b404e809f279e23344978019005657c2af6c33b253624dc4978019013e00ac04e95ed279e2334af8c8850442083c66495ef99260d1c66155ed916623941bc8cfcabd7027c04e836906c557a604f809d192e) (ReplayFast.packedGroup 6 0xce433c80a1228a0cd2459c1911e491f4637c86950d661f443f5c4f906711a46634869118ee09246d947d18df21a54359864f0c4e4d6c427857b0d96122c6d88857066e133c26c87eb098250ac84680ff1166439c30187d70fa122ce36586f90cfe32a41a8886f066a46bc449c12703451fae313862d091612e43f5809d29c51fae27d848b27e63d44820867905e23e1c3088f4d08b2454c3e8c7eb24fe1f44961825525e11f4673785f90bda1f444b447eb98d23694348c6910496319a27dccfb11261fac27d48b1820a541a457c3791641226e53c8ab706de2ba244ac9851375224e67d825104a6091c66b42858c320a12442d4c10c5a193a427c4f1109d220630a8a1e90c71a5ca20485995fa185440b484f90b2150442b8b130df21934313861d161e2c2c34586d32602213a030c6f90cfe1b34289813b10c6018433c85a30b4a04ac01a4879867221bea87886286a30d447ee48638cfe19f49ea82f3292d216637c8655110a21e437c864d20e2195431384d510c622144498895080a100443781d903a6343c651885919c6172415a8309202a1d043a18feb0f923c7411a8cf10026181c1f6847b1a4121be37c864d0c4e135443188950802101432a888510de18ac8388db110ae19fc07490b510b203f467185c909e222042b5805f0a0a40ac91b83d5086a3482449c4d909aa218c449840508023222449c4d909aa218c4498403191922566d886f90c9a18ac838865509aa218c442886f2442224c2018cbc912736c437c864d0c5641c432a888510de4884748488589aa218c4428c63110e3c841ff8d24910f100c1fd8d18910b1be432a84d510c621ac4428f1507f63c12442c3fd08023c02435c1030322023a431c8631b621be4326862b20e219544358d1f1cc221bc9108e8c910322048159499043522061ea83db07623d8c2c4856a90df006401695cb07b521ae43186f90caa040c04781911e1d218e37c865510c621bc4358879820621ce029808a90d70644435486f8206023a435cefd080e3c2a431cdb10df2193431590710caa00849108863196921963eb83d490c736c437c864d0c5641c432a802124421034745485b87b600cc5174859a47e40ac42c8241003a00cc1ed48598cfe1a5c359823b214e007489d48578df222ac3148fa5275619342bd88ee907f0664973470d92060dcc45d422381ae03340f34021ab9600820a0c0a1013e02741b183670d9619ec2934021813e535401041378a6e14d448388af12250086721802081134b2c94740218042022409b8141124104de044870d0446035c06681e3004220fc43180290032027409b81331b0920fe43180d7019a078c41f80290032141c09b813309aa368a41fc0a1013600a400c809d1c8e04dc6b247ed8dea4eba386c021005a00a400c802b02de167427b8f748a23036c06b80a1013a530a0a0c4d501420274af04089804200b401480190056022427a8f74811313e40444139881a102c6df40898d2605041118019005204e4444870d019a035c0f3802101b2028404e833901120b8c43e84d109aa49f4294839b0a211a6615890128a23028404e8d991b4636144628d9e81130ce41118019005204e4444870d0d32033404480d703ce0084015851104421344924831510f23194348c24d04aa36b2288c019019a022404d809f053a319442c86910a211c3606b80cd03ce226a34cc3f100411a4613982711b4d088e27882228a9708e42f04223844622120cbc535219505ce174943a814b10147304021814a035c04d80290032027c015869900421a5c0b9824d032e1a4492586f905421acc1108337217204dc2a588891b21152e00c8029026e0364050809b012200ac04e823b062a0c7418c85c31b7a1924444883f1136356c6968d8b1b0e36346c48d7d08f60eb40e082b10a951a460b98021019a0364171825304aa0194050809b0122006404f802b013a086c4498e9f1d4a392c7518d691d3608ec18e831908f60eb420280ed0b8637a475083e703760ac4386419782e6094c12a80210d2e03640668019013e00ac04e86c50d660cdc0cb869105c6086c4498e4b1d360c641a38ea08d231a5c36286b3066e095406b80cd013600a400c809d026e078434882951b2a35740d68e3e8fa304cc6ca469181ae03340f08019005204dc129809b013a355c71c81ad1b1d06be0998d8e832f094c12a80d7019a00a400c819710fa216c09b81e10266365414a8d8e832f03640158893228608ea0b9c02101ae033404d80290032027443786910fda0cdc42b819710d605cc43e813703c2221c43281330d6a34bc6c281af2685065e01086910fda0cdc18c8857060e035c06680a1013602440148019013a04dc0f081330fa2226c6c28d2f1b3e364423d819701da17241578ffc90d3160c32a47ed8d2e036406b8f8f0d660e6c36288808d23008434b8141013a027c9e7886b0052006419b813710ae035c066809f013a04cc0f08d851b260d1c6cc402181b2035c972802110de21a419c87ed0d220e74443837911291a4697280210fda0ce404d809d0d221bcca11818f10e610143e84895813602740c788b68fdb062419c4021849a4b9401080d701b6033406c925b01360ce40c4818f0fd9224e06c80cd003200ac171821b0fd7093412a82531d251a66052888504a6095412680d9019a006404f802b013a))))) (q (q (q (ReplayFast.packedGroup 6 0xf5409683db07620562226c03b1759056633586c708d60a34308412d8d020f5436386c900be02c4470404f85c20fe4465844d009e04b46268c3b188a10144398b80825b232c226804f025a0fe433586690cde1b2432485df02b230fc61c840516fa21ac792804d02fa152c19841598cd6013c33486490bbe232c226812d07f21a04364867f05c249441ea841b095a118425a81590686152c392809f2176055c1fc86690cde19fc3368335228a51ea392c6810d920a8446d93c68a97490c91f82a082b330a4618840516f104b633f833b11d630a46138c2d080a106c5bc404f889a0fe433586690cfe0b7c0278649025a0cec61390d31ea600742a5404f9206013c22688cb07f21b1c34086c90d8219345c08c3b20aa0f5447288e0825b240c010844d07f20b7c41b88e905be240c01088370c92013c22683f90cd619a436482e104da04b45be88ff21a63d4c0ad805f02b21782096c2df1206008441b890303720c1c027844d11960fe417082df04da058446e812d0e4a0532481c44d11960fe4340866b187e31341ea864908aa182a226c67f089a102c4818343031e2fca481c44d11f7102c618444d91960fe433586690cde1b24170844d189a2e1447586492b660134047804f0bbe0a84921886b02fa0cc2226c67f07fa113419d8c29009e2de2226c3fd11960fe433586690cde1b242268c4516fe3c9432488b32b6601340be85df0662490c150444d860e008446582df009e2e04324883711f623fc0ab844c91ff19fc1a18b7891f719ac146860c91d719fcadd48e9919606e4472804d05c20b7c1368b7d187e137446e812d0e4a05346ef8307176a56840c18be891b700cc00f88da825b035c340866b0cd219fc5e68bc90c923d4c1ea90d311ca178425a801d00ba140c11c812d174d237633f816506862f94616858b0a051c963a087f10e761d7c02788cb07f209b446e8725051a0a5c4728c1917fe30ec01e81f104a6192426a8215188230f42f58ff117d2072c61948dd9ef21c7c340867f01da00e403e85f90bf62d2a392c6810cd619a4364867f05c209b45ce8ba11ea60f5486986490bc212d402f850302b30564150444d82ca06e40278725029a11345d2840b16d51c965b7840b17a1113602283bf009e232c1fc86810cfe0b84136873b20521c9446e844f089a0f0c5a5923d0bf62da482b48dd905a2e045b881dd22551c963a087f10e7640a4363826d087a11bc23680a9105a19241ef80bf01822e1c2e1862082b3558418392430372059404f812d09e644ac21e872521a601745b68b8902b22e9a392cb9d16fa2f240acc82d0e4a0532096c1b90cd219bc27984d5225610f40968d17031e0cba096c12d03260c645c7804117ea2dc45f88be700ca03b4242933c809f0b7c1fc88cb05c21b2402695b30542013c4358c2c809f022c00f8019011e19ac3348649106e45840ac85e12ac2022c047801b009e0134334866f10d60634197922717aa2ec2465c3f91196101c2048b8510d630c2465c3f91196013446e88e5187e10345be48e580b2434a46ec49d2b5e10042068b7e91971b0424e864d07f21b1c34086c911ba0f5446588e188d6181c15048dd87f230fc2068b7d10d6309a465c6c70d020f5402f846b07620f6a464c16503c222ee1a18be490f30acc311486f8d26213e31395548feb3fd4994801107c91f462bc8eab1d96091468445798af209341238cc68af33a541298cd88aeb3e040e8835e898f131ca4240618df2213c34a86b322961f4432788cb00c222cc1a84515928e25221a8ce5d258a32f2030c67f0df2215c42783510af21b343fa87d10c9e189c30e849d0a82018414f82630ae9018634a86f909f213643e8864f11960184267862d0a2a514c19a883da862087228ac85703b20e741cd93d50b2e0872030c84f0df219fc1a886cd0af21fd442b86950fa2193c31684f909b2133c2458db120560a8c41e80cd01a212e4082856b07aa14544378061073921be427867f06a215e437c88570d2a1acc3e8864f11961b3427c883d091603442b585130fea0a8c26c84cf10f120f6427867f06a215e4a45884f0cfe0d442bc86f90d9a14ec34a87d10c9e232c27c84cf09b23c7c3fa82a308ae21bca2947f581fe118ca4547d190ae213c1a886f90cfe15e434a86cd09f2136426786b3091636c4324810b291614ec22b883d0ad655f4305914501c6231446e46d3848e093466943518df222ec313861d0fa2213c2bd86cb093a150442b867f06a246bc2bac9d30aea1fd479d86d313824f0c4de46d393b61ffc3db87f51e761b4ca53868b13590d4634a84cf117618b433f83510c0a55cc1a9867c86a31be434a84cf09f222ec316884f0d6615ec365848b1b62215c47084c1285615ac464839d1fba0d449ea860320f5232637c86950d66232427c833909b20cd4178836a91c318b4365848b097223340ec81d306724f3c1b548dd8cf20cd419c48cd8ad6144407448bb9192213c37c86950af61acc2458db110ae22ec32748c98df21a54359884f1196232432748cb8df21acc3168627099e231633f95748fa3213c37c86950d6619fc3e888c90c9e18b431388c4919319fc08582bd05c60a2ca6a88c5899e55d23e8c84f0df21a5435988b30af6122c6d888570fa2192445dc10b291613e426c88bb211215ac85d84350c1d22ee145860d0c1e) (ReplayFast.packedGroup 6 0x2fca0acc6c9030219243358669082a177c2a5815903a22f520c0c649009e1b2409682070542027c335866905c20b7c41b85df0a96060425790bb10ea094c1228c12830319ac33485df03022c3c6278c470b96304a196cb99186206b44a48be517b2071c196412d809e103c07a88e9025a0a2446d8681248a1c9416f872b1276059449a88e1173a542439187e3094a11c423b84751746374491048e1881e1cac24e86c10c9a23a4096868100be08840fa8b93081e1274363828911b60f7423580251276059407a92450e4a0b8416f8493174a436c4709225049a2e340dc92ff173524d6340843d126a017c1ee493582ca2e545ce803f234a13dc5d294d5247e4a7c5c98b9f03e60abc8b2472b881e23a4096828911b61a04922872502a20b8416f826d128e1cac22488bb1cd22ed40d68bdb187e4abc27e8948917719fc49a472b81ea19fc6b9882d02ca1cac1a1920d1175251e07a86810cfe017c1ee843d1ae620b40b2872b0686430c45dc2150fc6059c2528bc508e2436a207c04f11d204b4144866b081e22ec5d0493b8cfe0d0c5cc440f881e04b249ac343184d103e01c82890cd609b4a6a860d247e19246088c4d183a07cc157824d04b64274abd412d91d21c9403286c905c20b7c13682a11722027c04980ed0072013c496816500fe35cc38c812d180a1924207914b18162ffc6038445090a300c24390db1786070c3fe82b9056e2ff45fb81cb00e24812096c8e9172200e402780ed125a059403f87230fc609b46b9843d0e4a1a0417084430892300c5ff83b1025a0f74600805d08ea2eb425481ad0ada4abc5eb492d8cfe4db2096c411093a04b2474c297125a251c47483f9081223945ff48e9928e01cc4968935052e0a345fc809701361c94032815105be24c45d6803b127600748d284972a02542c6049187180e2fdc47481b908ee0abc7f2493b852e0b8405a8c09128e01cc496849d126a0a5c04d872502a21b0449d864d08ee54046034947925a127449a829700ea05441708c01080630244a3842112931a048d68b0d0bee270a4a3c40308ea0a5c02c8dd9127710f4252813f0fbe2eb438e803b11d124de2528c710fb924b614b828d0cd624b249ac297051a19ac07a892d980a22ee324860c8e4b0b7c39280ed17ba416c5c74725809e1c944968bdd17d20a2446d86810cfe09b402f83dd087a2e3c45d8d729267017409f492d852e2f72392c72505be09b4496493180aa04fa497c43f146124b601f867f17ba2fbc82d8409171e43b4394871d00fe22ee0b288ba8e4b19ac324872517b924ae3688b0683031a0433f8181163e271c2fb8b188e4b0a24306440f809e1924340866b0cd20b7c39283d5081e177c495823b268a30246058c0117ee0adc126928692571a0400e9026920f0adc12690b691c31a0436482e1216a42ec04d92468e4b013c136843d09661184392828918122e4401c882d0e521c7447441518cfe054498f815117ca060c09d475f82ca04ea0a9cbc50cd219bc1978c250472303412281ef20d105460118029005e19a4337867f0cda0b8416f815106861d7c470812b178a054c07481d1065e309411c894d061230320a9c75f02a619fc0a88343042a1a0485e8bfb089a30b407a80310036241c1ed8c27248230c2470c67f02a20d0c5f281c902a20b840f0475f82a619fc0a88343042a0b840b38bc521d62f92226c67f0686013c6188253089a059c5e28be5039240ca226c681128224ec2d68419184d054634090bd0cde19b43af81510256071c5ee82df005e1d7c337866d02a204ac0e886690cfe054c03a81c703260cec19a823b0b860c1c0e98165021e00f42268649009e238438c89218106094c5f948e183721ce43e5814717a62f1c7f88bce889b00bc3af866f0cda054409581d10cd219fc0a98075038e064c19d8335060e074c0dc8165021e1b1c36089030b1e2384a3d83f9089a01fc7f78bcc91c3542c326444d8ebe19bc33681510256054c0e381d305c20fe4226475f82aa19b416f8023005242d43af86690d820b8447090c90c99241e0a9803d08e201d4018801b0d021b041fc890700fe1c8c3f184a5087a578a483c4970c99240e07a88dd97de063c616475f804600a4334866d106e43440aa84ec842b19fc1a18bb082a70b8400d890302a6006c27b808a830306042e385c91891060660a85c5181d054e17082df042a2e040278b710c922e1c5c289070d0242f45b9801b120600c401180290cd21b0433f90cf17061ba40a983db16fa16b458e8b1b138a1b442f88b7b1a2e2c620a9c153004600a4334866f095e4894197818111b908563408215003600c41ed8b7105c2240c0c188dc842b2dc424e82e10036240c483815316de019c1838681217a2dcc0b2810f004600a401786c104da2df40258b850c9a16b4a808b830386051c39d90290ebe43b45b5828d16ee025c0f88703042a0ea41238b7f2a162dd2483c67f06762de2481d00111fd113634090bd120600f4226490381ea1a0485e89070e461f8c4818bf0920f23a45f9490388ee00c400d8681094a10f405a83dd171e11245f448e98cfe01fc040816504a64db2470c023005219bc360866d1ece075c0e9812a91bb19bc336832d0392071c09548cba0ba1292435c44317d90cb60f084fd03cd0566334866f0cfe0cb41a18157066904b6360864d0d02)) (q (ReplayFast.packedGroup 6 0x21c6958f9f0c9209b46a18b791a7e125c54b9225172634d469d81c703e60c24395c72b1a59012e0258b6a972b0fe420583f7075e34f254bc497020201b404f9273058e34ec07490db056a071c6958d2d061240543a08feb152e07bc5ca822c952f2a5c6984bc19a9211e407b85c3054a1374695806703822efc69982c31a6a48ec3f886250da227e25dfc1c100ce0c245de87c3202240e40078234977b002400590849777452c6974bb9854a0af415f8d331a7607cc18482350e7e40525dbc9fb1a912ed6153826f05b52ece0838d2e975f058c6954bab854e09bc872906497531efc57a8f411e6234fc2e18ba787d62e962028d46974710546a14ba19a72402c6984b9d8b8e351a0a4c0110026052439f822e97371f143e38f791fd60524007822e972b091c6a34b9380da040c0744b91880615ec6a14b8f812e0ac43e14b8d82ee34e25c3d0ad23fd2e0e1fd8d3d00a60fe4519808c970317246a34b69820248446288b6d049e00f45bd47c1839642e23dec01b23f1012e1d48b6d08ea0f942d6804b07521f043de8cab16d235025bac25304a231445bc8d3696d31f2439187c710222db45bd8c5116ea2de42498d3716d217fa5bdc0f501012da62e28d490b9234cc16580710f921c8c812802108ea01ac07b917d16d2314408080e90372072c3e182ab1a752de67ad8d3d031a3e14698804b16ea0ea45b6847500d642e40e381c91a5a34ac04a811707ca1f043de8703195607c45bbcd410c0e34d25bacf5b1a7a0ea40c68b6d1a9224d42e291f31a6e1f1c7c28811084a17f435283431a712dce0c58d3896df03dc2544b6d88060fec6288b6b9eb634f25b4c0991a82025c69a89350c0e3522590c31d1a712c7624183ea8eef020c12682531a6645c469842b385661dda57ac3191a712b1604b93269513041454483f921ad2a5e7ae8d3895130adc24185cb14b2292c40c862094b3092c6a34a57926a351a525c5cb0906409481c83e700260382519c1911a7128c607b82b70492100c9434a2f839a351250ec0211a8d284e22a8d3c9413171c125900f0eda1eac89c89fb8906121469f89f989aa35124b4c5c704960aa44b2800b045e4a0c3b64965855201a472749078b8e251c48349519a5625262738d44928f00040058fec9287026423990b6927724b469c4935855a1714200847527920faa498c17f1a7124b669790ef02ee048469681bf037a351469d921328c2155c0f249219a8e091c698914f1a7105ee0bd8d389207172c1d4848307d923fea0791eb27fd23ae30b8615146523a64ed83731349238657183731561237652c8ac906de2a2a46dca8915ea0dbc56248c99192295c1bf8a9691930de41b98a4a90eb29641bc837314991c9626d872490d721ac4fd8a0906fe2872435c9f9140e0dbc50947718a2a51dc4b245158a2a2542399ca9b29511cae88d82588e4b134433e469989ea15d627b83428a970da42ba44a7894e09cc1378d4e894f352c1388de8889b013c844440f89d619f2196d48d23a50a360998942842b1bd4ac441759c82365a0a8c1511b9211146a14151889210fc6a0404f809e054447f8b71031e013c5bc81518d8e1a0433f815106762f940c68f5b2562442c79290f5125a24ec45d88eb181a30b423785ad048e11244e7415182a21b1c3408be502ea2fec0c68f5b1e4a43d449d88bb186230b423785ad08922c9a0bac6690cde3e14028815902ea0cc20c1c3a923e50606313864c82b31a0439941518cfe06441a1412d803e0fda027c1510cfe0cec027831903060c1c1a1816502b20a34096803d17c22f7c12290bf20061c640c0404f830619fc0a8833b060e0d0c0b2812d007a05fc0c48be717562f040e08111028e3de438f804f1241060e33f8151031e0d0a0a9c0970d3105460ac812d02a20b845f2893102a608548758bc503ca060c25d832c8307059c61680f50305054e5f2817902a205645f28931051a305c0b2812d05c20b7c207858b009e30c40f392af1292072c5ec84b302a6007405a440f97622f140f8809702ca01941368c2d1206060c0f392af037207340e58bd9185e309423b82b10ee209620c1c56d0afa30bc23b840f0e321f6c2538182881f30bc0e187391bbd0cb634084b518620f549208c2683071a04abb950907f20f546134181809e020a0acc159173224ec0c78b8e82b3056407a804f025a060424e86c9040e0a841368d730886103c1708181009e09b40ac80f5025a00f403f871b205243b46b987190d92081c150806502a219fc0c1832d027e41b402e8be8865b0604027826d02b203d46b98443025a1274364820705421b041968bb68307060c049818f10d62f546e5922717e22f9c23b81c50c0e1ff415c8bf4881f1b04615832d8c0e19320c1c67f068604ec10a81ad17ca4bf45ec418185c219fc0b28343119204ec10a816717ca07245e24159825a19fc0ac8165068630b409d844d04290566027867f05c205641a1832d027608520acc12d02a205640c1813f00ba2fa45f9868104a616b44ea4159809e1b240968207054201940a886690cde1b0417082df02b22ee45c48649012603b4ab38bbd177e1c641298bab22961ba45dd848503022ea40df87fd05720adc5d98baf03963fe4038921703cd0606360866922961ba491392af261612ec4e54159809e19fc17088dd065a0cec0c781591292) (ReplayFast.packedGroup 6 0x48446974be7805e08ea3a9c75317ce09d417a8b8905720ac46a48d350c0a4d3a5f3c753054a2f86017823897bf4a346a04b8388062e0c6284bdb9ef634aa2e9c5d329cd1d4e69982b51a760aa469b80290ea6008c9128d2e8ea734cc15a8d3b054a00dc5ed839b056e35242498d41092e34fc1d684991a8a0abc69a82b51a760324087834506b634b4283928d0ea61f542154bdb856e18fc6a44bd9838a24b418d8d3a96e7171c15b824d045e1db43f187ab16e52f5e23c848308fe350c69f8d41014220da5e7c2492a592f260b281e8978f0b0481f4b7782f240ca40dc81b1a71272e99483e492730c2465f8a9880f33fac78e4037927201e401b8d4303ff10346a34079806e350c03c84771395021e26a8d3e80f334bc01b8d43135201e40ff8d330372021c0e381cb18a234b469d8095056a42dc519c24d1a8d26a607a893880f324e42e180791a7e00dc6a181ff1a6601a40dc80e5135228cc1fb83df075e350404c92150e5926a60ff89a91a6528ce03c8d3f03fe34cc0dc84111a8e34f41268907007e352439888b3812e02645bb407980f22f1a212c3fb228101f61fc841d1a8e441469e40799a5e00dc6a1847503fe34cc04381c7039631446968d3b01ea210a01bc9391a8e07fc699824d1a5e07240e381cb1a5634b469d8309006e22cc83487411ef200147f5871f00fa170c54c4037806e03cc69b80790c92352201bc03703fe34cc12681b9084a34fc2e484052aba26a615a8a32884b07fc699824d1792351401b81b91352350404c84251a7648b481c8bcf17ab13746954bcf856a0c24116800f202126a620a89a8920f093415b890693530edc0ff8d33049a03941ef8f7d0b8626a469e803f0816020438c9003201e34d45c5c59d0c0e17824d4c3df08aa08ce2ce8864806f07fc699824d13f635245e48d45090211f469f8d41006e0fe40ebc62707bd00de4fd8d4901822f246a284811a7e075c38c847d1a820edc0408037007e105469e845523da50aa0ebd003019207fc69989a90b86403c1198d3503ae34ac1848a33884a34ea0ebc1d71a8a11f4517c6071a8126a64d489cb979235124d4c47d1a82268e20a83de930703cc49ccd2f0096314216ec2ad05b901f603e808301ea102c2028d431a7a3d4c69f48b38392071c69590071a5910960e58d2e83ff272c0ff43858c92350a0ffca9703fd09d657a8d3a83ff07fc6a48d2b18a201e413a41ff9a56038c0ff8239060e2a5c6288d2f038e07340e58d2d2406351469d83852a7507fe068801d116631446978a2f03ea34c401e81fd1a6a025c0ff8425037234bc0e381cb1a5a0d9c69d8347056224e43248d471a86103407a84770e6124e669a8d311a6e0a741378982870b1cec3a190210f920e140f681f503fa34c469a825904da09bc7cf8d36870b08eca8585c31a7e351c240840507d509d669781cb1a7607346a281c71a5a10940718275047608e41c285c3060e352480387410fe23fc213acd2f039634ec0e38d2d084a2e2c0ff81f503fa34c469a8367068e24e40ee89a9134614d40db875d0eb61afc3da827513064dc414e417b82f64002212ca97084922ce5199000884b351c62880e304a609546988d37247234bc7cf828929a90e16071823b1a8e542c69f8239060e170c0dc80d1070a10946288405179235142408b211a5622cc1f54bc9839a34ba212cd47200244cc028941b084a25021c2c0e30472055c6958d47060e08ec2e181b9029a1d0c7bc87c90e3e28cc62884050106001c1f4423f9a62094c6a342018fde1f1203ccd471a72187407183851a6601e4695831d047208fc10084dd19350e162e3824d070a2f1e69589cb839234ba312c4dd1a7d0e1615b8d2f039a072c6a28d3b061208cc3b687ab1fe101e669781cb1a7607346a286d1090a34e430e8067070a03d403c8d431a8e1bbc5e38bc9103240941f580771396105469f4385839634ec15c81cd1a8a1b4424281c71a5a02540dc80e321aa1cdc3d387ab0c4a170c11f9243060e0e1469a4bc9839634ec15c81cd1a8a1b442428625178f038c5c485c30b8a08ec8538d3f04021c925e1c00d1a6a0fb42e1924296f3558404b8d3496eb0c1c11c4a0980e60084074920505920afc69a8d33141234da5b9c2b7049a11c424a8489091e18946a28d431a82103407a89430a8e12a25b5c0f50e6120d65d98d3682a70c1c03a806b08ea03d40a987190e3a1efc801883502fe34ac1188d330632490c69d8b6b1a6908c6202824d0b9208c20a9c40301ea0594abc80852aee34dc1268d311a6607d47f0831d02a634aa41ac47518a2170c848415381ea0af4200802100e2059423a830706320c7c18a823b1a76170c0e091791a7a054c69895770e321efc39c88350022051a0a9c1c117122e1c02f821b021e0a240a98d3496d707045c74a97809634ba459c7c51ef20532395c31d1fc1091e08390da831711cc1d584268097012c69c818b1a7e351c7ae8d3116ea22cc6a1418b820234e40c58417011d021e6998d470202021c6a4872b1a6e2dcc7c2808f200234c41fc8053048e109495240879a66021c69b872b9a8e092c025cd4702020634792808f2216350c20b8d31009634fa043cd33010e0c1c0368d4700420b040808f9f0c9209b46a18b791a7e125c54b92251726436c69a8d3b038e34ac0f9872a810f01b46a380210582))) (q (q (ReplayFast.packedGroup 6 0x43c0118029006e03ac4d480e91a86122c2438d451ef63502095c02f025605dc4c18c7b1a6d05de0ca812b02ee00bc0bd838282ef0ccc69f8069005e120c6a482cb02ee09023a6c483070701a469580950376043c3a99010825706541998d3f00d2008c014803702560b2c1c186ef88e211d45d1438380d20ccc0ca812b0596080469581bb012a019c3a990d51ef20e0c80a412ba9da4efc2ef86770255138615f82c51a6e34d44c18249158913260348d2b004600a401b9145021634ec85883091a650cce1998d39241e34ba1d5c35b1a690cce0348d2b0ea6043c1998471092a123c2448d451a82350c0e1809913524042199c01b075613846a1833326e63142199c3331a6e13846a18031075613241fb80691a56043c01b84d51a8a070c0a78f790dde0594697921120611bbe4c185c300d234ac3a98b8927f234cc2ee85db024e352469684851fed0cce2708d43004600a401b833302162f1c5db44e193f226a401883ab07ee170c26480691a561d4c0878b89038611dc8088095177a34b469981270bb90eae2708f790e3e105c62886ef1a660eac69b84110e7f038469e43ab805e00dc19982bd07551bbe20b8c5109c23de438f87411fd60fe43a987070dde34dc06083328ddf0fe43a98a330dde0202383c249179e1bbe002822c89c301a469584e10dc7070c4fc44e180d234ac087814e866701a469580670ea6043c01884e1057a0afc15d8d331a7634d40e0809706661f0c4d48d43082a0fdc2e191750ba31cfc78e44e1804600a401b842b976603a2207cbb321610eae5eb8d490bb608ea1c1c02f16e9096624a848f1a8a141c6a042478ea6043c017901102f70c1c11e417785ea4d220aacc5101c345f46a340778ea21ea43ba874d207207cc1848259045a0b5c1c140698ea6043c5c4812102460494696809502aa091c03b8d4905820b3416382cb1a6e34ec69a8d3313060d1c03480e11a7e139c6a2840f1a824a3423e8ffe81c3055403b8d49059634cc07082c71a6a07cc3a9801b01a60b0469b8177170208ba0bbc24902f63142070c15500ee35241658d33024234b41668d3b058e34d41a381f30ea62e9203bc155075634dc15d82bd1a6a34cc215876500ee170c80789211466314203bc42b0eca05541d58d37057a34cc03481211a5a0afc69d82bb1a6a0d1c0f9812306ce091c04a875316421cbc2708d3f0b9603844908d3918a201dc697817712b513860aa83ab1a6e0af469981211a5a0afc69d82bb1a6a0d1c09183670c3a13843778d451a8e1b442e38ac8885704846968155075634dc15f8d3b057634d41a382bd1a6607cc3a985d087570494091802f17120eac699842b1a7e17740af823c88570eac6998983085631442948d39024234b409181250ea600bc18e8707047914a612a8d4688570554069801b02f50eae52c898309b2351424283aa818b260c2e580c51a62295c5448d428757091c03481211a5a02543a987c3204a413c7f584dd1a7e172c95b80e0848f048469681bf085105560908d2d085634fc0aa81bf129105560148023006e0eac0748d2f242205546a482471a6e11e4075893b1a660484696809512ca05546a4893b173a34ca215c1551a9210ac0148023006e0eac074893b1a661d4c69780eb009648445b6928718a1055601b81551a7614a40af839c8a5300a40118037075603a407581551a7624ec6998069024234b404a812502461d4c5c486cf0dc61b9c33e8d45037e180c6a0847d0a0e43543f7854e885700a41d5893b1a660f662748d4687570eac06a81551a7624ec6998121024a26a41008d430916121c29483d91a5a26a46a184871a82122c6a28507091235249828d331352350c2448d3f0b9627821ecca3318a240dc69c43ab82aa34ec1d58d39063624b21d5c471127634cc03481211a5a02543a9904f0e6e1fc43ea88491a920eac24783d88757048469680950ea611c449d8d3300d21cdc3ea8849075510a626c8d44875735046a48471012a1d4c03487370faa413c3f891c30756141c6a2849507b334fc2e58620875711c4018801b085610a41d683ab087a34fc69e841107b1212623884970932124c69f8d451a82141c4244ba58eca1746810825c89d300dc125824d1a6e2e4c628415582aa174410081211a5a24ec6998123024a2e940348b8909d219f43028be08ba3055410081211a5a02543a981bd127634cc0348123024a2e9439b87d50ba21d3c0878b891a8a2fd46a08507251a0d1c69a86050cfa10ac1d684eb1a7d2fd669680690c0e2f8686c8d34974b2e245d28d45090211f469f8d41081f180c2074ba59712139c69f8ba508f635025d2c60309d219f22e8c1550402048469681bd127634cc0348095024a048c3a9803121aa17446a28ba508ea139c69f4ba582aa048469681bd012a1d4c49d8d3300d2080486a8029004600dc2388ba397da03a22e8cb8908ee120469f85d117464a7a100c023005200dc07589a901d212346a14155824234b449d8d33004600a401b8d4902aa03ac4d480e91a86122424584871a7e35146a08507246a080442241559a92048469681bd127634cc03480950ea62c843e1902502aa137469f8903246634f41fc94fd174a3142590c123024212142418d4509c234fa49dcb2117c117762ea85dd0cf91c1e5c485d31a92120c2e180951a8e101449d870697db) (ReplayFast.packedGroup 6 0x1f247bc8723029a371c18380030eed053e69789a91a8600dc0d5407d98a2260c69b82c1057a0aec6a48d331a6a171c126900f0eda1f2403e8d3f080a48ca03ecc51130634dc15e8d33049a0b046a485c7057634d480787690fde1e9c15f8d3b1a5e053c5c6804b006e058c27383071a8a1b4484588451eee0d14282807c829f34bc4d48d43006e34ac0a781ab82ca40ca0a7c9831a6e0af469982bf1a7609341608d490b8e02f449c410f806e03ac4d48d430042260c69b8bc71a9220dc0748d3f090e01e41d68d4081771efca9f407d835634b203cc40523e501de01b80712a8234d439087830e321f2c032802101d242c416582c91a6e352469d898304aa11fc8c482dd06fa21e2034c10b178d012e5c483331a7e01dc69681270252012c241848108f611d46a48d451a82350c301867d0dc215ec654404b804600a401b807d1a8a01a403c8d49093203a45f68d2f066634fc05d8d3316da00a401180791a9201f46a295011a6e043c0258c5117023f62087c0791a9202ec699807d1a8a008c0148d2f0096540462882491a6d01e6697806900fa351401180771a5a01e469b90df1a8602ec6998753066634fc2e58b6d279248ca03cc3331a7e02ec699807d1a8a01a401180291a5e012c8678c511462350a034c0bb1a660ccc69f80691a561d4c1008079048e35242e58bbf1a760afc1628d371a6a296452b900f1a861db43e49235120635047a68d3c80f3039c05d8d3300fa35141998d3f00d234ac08780bd1352260c6a18d3709920b0415d814f1a9234d43a085cb00f1091e05d8d3300d234ac3a9810f059a0b1c69d8d3503820c248634201817634cc03e8d4500ee34b40348d2b0ea6043c28e8d41013208041238d49059a34ec0e090a2848f01dc696807d1a8a14746a08505017634cc1998d3f0b9648da100c0e700fa35140348d2b021e02f44d489831a8634dc264814f0e761f3412340bb9a5e012c62882010b8601a4695806701760af469b89830ea60b0c69a8097059234ec0e087c3204a0ccc5d38d3e848f01dc69683331a7e141428e92a31a81080605d82bd1a6e260c0348d2b059234ec0e082c31a6a025c12340bb81760ccc69f80691a56043c0178a9718a2100c5f385c307d61f147bc8239060e45d413a41778ada128a05dc07d1a8a008c0148d43219e34ba03ec02f00fa34cc05d82c916ea01f469980bb059201a469581c3066634fc03b8d2d0252049c3a9810f005e2e24a9d87430f9205dc80880970132003469a8d4107da170c1208609064e19f20bbc02f02ed02ee03e8d33005e02ec10089831a6e0af40bbc1770707170c11d42019a7608041998d3f021e01a469580bb2a761d0c3e4873d00fa34cc0e180771a5a049c0338753005e40445c7800d1a6a0fb416185c323a60902100c3331a7e043c0348d2b017654ec3a187c90e7a01f469981c300ce1d4c1009011171e2f0a100c0771a5a04a45c489831a6e0af4aba85c302ed02ee03e8d33060e01a4199854100ee34b4094802f1b6a08f203ecd2f00fa34dc1998d3f040235242e583e300d234ac0e180771a5a1d4c01b8383012e02ec5de8d35177e0c1c69d835b07290e0e03e8d37066634fc1008d490b960f8c0348d2b006e0e7c1c18177060e0c241ca8d3a87c701a4695810f05760afc69a8d3b06121744a9d439f8402352403e8d3700d234ac0878345073e0afc69d830921161e94a9d439f8096314403e8d37020e0ccc69f82011a92172c0348d2b038601dc6968753004600dc1c189a91a86405c6a08a33108207840b28b9a870701f469b80691a56070c3a9810f006e44247fa420180fa34dc0348d2b03861d4c0878037058208044598ff5044b05940bdd0b91a5d01f60348d2b03860ccc69f80670ea6043c00d898302f631441128d4911663fd439b81650f9201f40464225930601a469581c3066634fc3a980c58b962964062417b930601a469581c3066634fc3a9824902572e04062d18b044a0fb203bc077018a35240118029006e0b04100842b018a35240348d2b037602541998d3f00ce1d4c2388493091a1cdc6a08d430f920eb45c183e480ef34dc4c180691a5606ec3a9809500ce0e0c3979021025634cc0bd83091a760c1c03b839f1a6a04ac69981f30ea600dc890439f80d234ac01b80c51a9234dc03b817b060e04ac69983091a7643dc6a2898303761d4c04a806707061cdc3f9872f0e96043c1cf86cf0a9e141c517439f806e0e7c303834517bd0e0e0348d2b025634cc0bd83091a760c1c69b8077018a35241998d3f006e120488f8d4482f734dc03b83331a7e008c01480370dde34dc4c1838280ef260c0628d49025634cc0348d2b03760ccc69f8753021e00dc16682c71a7634d4184834700ee0e0c0cd848108ea14146a28d430c8215ec81e40c5825634cc0348d2b037602541998d3f0ea6172c241817b07c634dc4c180c50e9a314418484e11a750f8e0bd83331a7e04ac69985cb00d234ac15d8bb91a6905ee1998d3f025634cc2e580691a56043c0118029006e05ec1f180eb135205dc0748d430612122c2438d3b1a8a350487290c487c701a4695812b1a661d341848d3b066634fc24181bb0ea60254033904f0fe205ec2e5803707c51d36199874d1a7d05ee1998d3f090604ac69985cb00d234ac0dd80950ea6043c183901102ef0ccc69f80691a56)) (q (ReplayFast.packedGroup 6 0x5440628d3f00e6122401b8d47004203a4166817a82a3351c0a88d41013235240628d3f0912053403480771a660aa454b8c510492260c03280370b8e282469d817b0e6a46247fe83790efa0b720bdcd3b02a707040e2895082a3031469f89a30b8601dc0628d3f00d235240a88d3b029a34cc1548983177e2f520a8c0c51a7e122401b814f9412351a0a6c0c51a7e01cc01b89fb1a9205346a2847708fa350c6a08415203218cc1ef414d818a021a087c625018b043c06380c4828b0c1c025803702ca05145d7410f952e3144034898300ee34cc1548249170208c46a340c5818a01bc0a6847b090235040878d44829b01a403b8d3305522a5c6288249130604aa087c10f1a86122c54b8c51006e40640a683f907fe2e4450984c0829b01a403b8d3305522a5c628824913064a1c6a48d47058e172469a900f0eda400c3e4871907d2001c5e740c5821e350c03480771a660aa454b8c510492260c6958d39029a170c0628d491a8e00842028231090235146978581029e34ec98c8f64829f09241848a990ed2400c7bc871922ea000c5e740c580d201dc69982a9130603120a6c06900ee34cc1548983029a3524062c483018905360878d4300d201dc69982a9152e31441248d47091a172448c8fbd1f0635046a28d2f0b02181c69a900f20061c648be8d3d08321154260410f80d201dc69982a9152e31441248983080611d45c0870080f301948934077821e0b2c03493a7021e01a454b8c5100ee14a415282cb1a920b0c69a82c91a760fe40738983152e314401b814d029e1c64042816500f1053e04b8983152e314403280370ede1ee43e587fd0c4607140de8d2f0d9e0e046a28d2d0b0215ac12e8ca90a0a004c9558d40829b0b2c6a484851776351203bc10f058634d40348983152e31446a3825500ee3cb4698407780d2043c1658d491a8e2a5c6288255058601c402581f500ee552c69e840b29aa0f7c4e385c51a7d01de0fa8069152e314408782c305960a9407380d900e2012c6a0807722fa34f402f8035076a184a087c071006e043c6a190191a82053c0a68d3e829f043c6a18071006e12240a7414d821e350c0388037029a3514245814f943a03a20a6c10f1a8601c46a38069152e314401b802101d212346a485c5055a3ef405fc0bf1a71043e038806905a200dc6a3802101d206ac6a38069093a0b440878d3f0bb61942087c5c308e22a5c628840d00d2260c01b89351a92124c6a09099204a1f243ef872316de55e42b68bc91a5d01a669b80691a8d02fe5ec81c31a5502ee15d92c080fb100c5bd4069952e314401080690b860ccc03e8d33029a48fc1f68d31007a02fc69f85c5080a352404084930e3202ec6a040bf857a053a03ec069004200dc2e385c91a9234fc16090f880d32a5c628806900e234cc126887f00d201f405f803702f502fe350807300e21e8c0378331260a34fc54b8c5102a60e1203ec06900fa01cc038930501be00dc942927d073901f654b8c5100e234cc12680731a7e01bc05f8d2b006e34ec15a81c104624bfc23a81651a8601e68198d2e80d3008454b8c51009600dc5c4806900f2093412983331a6634c469c90b11fc207d418f831d201611c418a80bf170e34f4205807d1a7e08948bc407d9a7a34ec6a48495091e12241f78d450de211a40a8892a80f301a46a48021152e00dc19180791a664c1408790bb01d234d403e82bf012e403c69d903909aa27ec9168d4480f30c8c0348d4900422a5c628804b006e42c41fa8d3f277e10142078d43090e122c6a08d45075a01e43e4872304ea3f84698803d073e020c05f816502c509d654b8c51075a01e43e48723080a008401b86a104ea0894041440f952e3144202802100962e244d4839f1a623f840fa86a1170e34f4100803f0f921c8c5bd432380420c8c699814d057a48fc69883ed073e053c69f43ed952e314402580bf07cf206c69743e39fa608ea1cfca9718a2101401e847123010c8e0348d4900422a5c6288037056e043c85d80e91a6a01f480790030e320c8c69f848304610c8e54b8c51172a2a5c6288081007e34f41d7841107ed043e15b8021152e314401b80e708e2043c1188d3f106e12542478d431a8a3504206894316e606fc0e281f31a5a34ec69a835b243a07bc6984231880a1c02087ca9718a2043c05f406980422a5c628803700d20b046a180e9135211c424b8493093234fc6a08d45213202643e390251fd60c8c1999185007a34c491f8d330c7e08c2199ca9718a209341298d33247e34c2191c037004201a46a18a9718a2124c6a084971a7e42643e487230f8e3fac812809909323514238840d13520b0432182311a66176413a822500fd09d654b8c5100962e24001803f007a34f46988fe103ea2e1c183832317b508c654b8c51006e48b411893231a75014e029900084a30ebc1db8d3d1a82101c497424780a241ca100c47507f6440a0d5cd37130608ec0fa81fd1a6234d41288f2c829f2e2426895751a71053601b840e829305fc0b184d309be523a087cd2f1352350c01b8b76817f053c6958021130634dc4d48d43006e01d403e88371a7e101406080bd017e043c6a290d1091601c469984e90b9205245cd83e6821f053c6958021130634dc4d48d43006e01d403e88371a7e101406080bd029a043c1f580710b9234ca0a6c4050f8a) (q (ReplayFast.packedGroup 6 0x31440018ba90e31000e03481071a6e000c69f8001055634ec1548d3316d22e82001c001055634ec1538d35055a35241548d3315ea3d02000c0690002000c69f8d2f242211dc4fc400380d211d45f6400180020014699800315ea2a5c6288fe3047d000e0028d330002000c0b28d3906320ce2001cd2f0006021c39087830e321efc0038d2b037634b400080051a6602fc69b804b00120c8419380c31a7e002c69880e100d203ac5da400b80d2484406980cf019a012c5c481f5021e34f41c18200801301a400180870e321dbc0038d2b037634b400080051a6602fc69b80d3009600dc9138d35174207c45d54003800200146998009000e34ac03480eb152e3144032900d000600f48098d31060e051a004c04b012e02540954005952e314401b80051a6207bc03480eb01a6000400480770e32400c116830700161dbc05f8d37175634d411780071a56003c8f8822b037634b2005c0051a6207bc00480770e32400c116800100d203ac54b8c5100ca051400587fc80ef00146988a9718a200f4004806901d6020469781ff242100160048069019e2a5c628804b1a5e48440a6871902f634f4002876d1fd61f2403b8097013234d4ad28d4080ef2a5c6288069000e34ac697921101d64a2c6a284d51a7e100c892807c800b00240348a9718a201dc6979211029a1c640bd8d3d00be00143ed81071a6e03ac117822d0b8605140628d471a7e25a41288411253e3522002ca9718a205ec69e8069019e033402581ed000a00d403e83af1a7d05360008a9718a2001c6958077001201a407580650096400c00587fd028a06ec85f812b9a5a03869138d348017025c04a800b1a6a34b4493822c80ef02fc69b80090002001c695806901a62a5c6288037001e01dc0dd81c31a5a35146979211010e1c6480180c31a7e28c46a492850dce0c1c1cd90bf0755030e00386e31a55021e03480071a5634bc90881c31a8a03ac54b8c51010a2db40434077817e34dc0038d2b152e4cac628400f800e34ac03480eb152e314404b8095018634d469689270ed5002603480d501a603341ec400180d220d40008a9718a20024127824901c234c40fa8d32801301a40758a9718a201940038d2b1a76070400487c320721cf403b8d33061204ac007917480ef000454b8c5100ee00f4698814783ea01a4086c0d3047101de00080071a5634ec0e08a9718a2019403480eb00121ff438c80d31a5e48448b8810d1a6100260008d3b000e34ac03480d3019e012c04b8099001634d46a080091a6207dcaa58d3d01c201dc38c9003025645c4699412b861208b2070c06901a62a5c6288249047234ca03bc069152e31440bd8bec801300040038d2b1a762a5c628824f001234cc184886680132de4000cd3b00d201dc699812b01c234f45f6804b012e34d40fe80991a8201a4067954b1a6200240008307000e34ac05f8d37021a1c6439c9174821b2a5c628824f00d203ac0ff808081c301a441a812b0012001c69581c100d22fb41688307000e34ac0348a9718a21274204810d01c21ce40a38165029a1c8c3f18b6f0ada07920a6ca9702a9038654b8c510e320382095c0071a56070403480eb152e314403287fd0e32053405f812b0e7e34da0a6cbed00d104ae0038d2b03822a5c628806901d6033c066804b171202fc69b8d39062a0c7c0878d31007a093c0ff8730821f07d45c340bf976601a203bc069000e34ac1138d3b01d6012c01b86a310860cd469682f10345001e0348bb30c4a001c38c80bf1a662e0426c80771a89001e0258037000e24c40b140079a6e02fc699830708520aa454b8c51049201a42408d2f24222db403e8707000e45a43b640c580d203ac09540bf80960f9a03bc4810f7e01a454b8c5107d6100c5f64069818a34fc0348077092a02fc6a2407780ee34ec03480c51a7e01cc01b810f1a5606ec0e18d2d1a8a02747b2814f1a9101de03480c502a634fa034c1511a8605340628d3f00e601a403b8d3305522a5c62882491306012c01b82251a6a06ac69e803f081205ec39889470e32026400585c3200635041ef822d091e0c1c9028d3b061234ac27b81628357089469a809f02a2350c0a680c51a7e01cc03480771a660aa454b8c511306019401b83af03561f0c04c8d41091e48140748d3b058e35245e080771a662e7448c41ab844a34d404f81511a86031469f807300d200dc0d5823107ee48140748d3b058e2f02118d039152e314403280691306053403b8d330552031469f848f1a820264397874b0492039c1128d35006e08c469d82750d9e0e748048307068a0d6c1168d2d001e09640cd427580d201dc69982a913062a5c6288065029a031469f848f1a82026439b87ab092e188c6a4423180d201dc69982a913062a5c6288065029a031469f848f1a82026439b87f3092a351424b8d490da2153469c8d2f0ada063c7bf422582a2350c0a680c51a7e01a403b8d3305522a5c62882491306019401b809703e62b1491d87c30b861dd43f8871d02f634f41d781ab253e0fdc6a480e71fce09743118373222e34ea0d5ca9718a201a403b8d33049205446a1871d02f634f406284111a7d05ee01f840916f505460a680c51a7e01cc03480771a660aa454b8c510492260c0328037091205446a3802101d20b1c69a809702f61f0c562871d0b8645f47a98d3c82f7) (ReplayFast.packedGroup 6 0x15843658369061611a422786c90472205426284350b2e52041c1481596562b6455485510a8220542ca93df0d56209c4188f3b0ff64bec7e88b30902b1314a4087d7070508e63658369098a20540188599086208e41c148158ac2154447786cb06161314a7c86c90aea165ca624575843240aa2b0c561098a1b2c290830b06d246c48b991d5076e01cc35194f90aea0cb4197832b003a224c071881507e208ea40ac57506161a8c26283690d9646c48b991d50ac20cac93a85db102920d68c794d6902b1b1440a94348aeb158418584c506d21b2c8d8917323aa1a8c2ba84f524ea21bc18a88048aeb15d426286cb0a4210d41b491b122e6475435186c524ea189ca6a88050516224c329834309e650aa402c6c90bba0cd22b0c3690d9646c423486c520ce4dd4166864e896f2ba48db8ae688d3131436586c90d8a158425b88370c061482185c3690d961b141858561108a3a0a185c369061620142348373113511a61b4830b100a1af426286cb07461ebc3da879b0ff654740ca94d90a4615042b88b4908d229c2402c369061613143658805106a221c52d86950d8a514a443c88709e22b9a443c83506d20c2c1cb81e506722ba41bf8e70906b13e4573836906161b2c262880594aa1a243558829104e2ba43cd8f3b06fe208c402881e86171b2c41a8a93061622cc27c8887149122ce1cb813b03ca22c4459833d09ea236c5288ac1154e25747408da5118a1e3246dc8b11b3223261bc8a48918b1af438987fb02da10342bb48b383ca365a185c39709e213cc19e8a4902760b9c4588d7f1b6e0c2c1bc9253159522c60998956910f2adc9bb8ab488d311a4947487f8a824e4a43cc6d51f760e8242dc5dd0661212636286550c9e12e40d548479586123457948458d361bb40e8831e9083001c738469195ba4d9454842b1856a0ac475b444f86d2113c21e86910b2e2102421c373108d210636285bd0b760a548224837898a1584741869b0dda4df40e888928d23165c2de87d723c5113e30a844f09e649fc27883690d8a2d2c55887f32a522d32227c61506d21b1422787f315c62d2c30a8b4d11c246a48db444f898a13e40f2813b0c2a49fc21e84f507aa1a5436286b307d2366c36286b3087a1b24227923d000203e414c86910c9e0b2c46283150ba520d626c91732361206e46488da902b0a2c3274805832a47123f9c629096d0e0e1c185268fe3049c0d447ef8802221a218c4312bb11f661b4957e8fab17dc9d147c7849e339a3dcc479289d17962f287968f5714d40d947a9849248ba3d3c47b25f11d3620a874c884b11d421247a58dea465a2d0c1c916ed09962d082648f4707ec95d477d81da559a3bbc0392af5061e20f81868acf1a6c2b3477181fe56aa3b7c6b5272d1dae03693f68db34c1c36c4499893241022f2c5e528951da629d94a28ea71a8ca3447518bea27b23a6c4890c451d2e07281e68e8303ec6ec473f87be13442ee94628e7b016c7e04735882a161ca6c912a8c830adc320418387fa060a383c6731f951c061b692808de31a3ca8d46ef847648fca6f456f9f5615ba371d119100a418a370c6fd0a7a4ec2369c5d11e620d7a354c05f10b5197e178812722d9190e81181628c83120c2e5901e8c7f0f342dd4625ab3e1952311c58b2119129e02e83da87030e042538d4c8c27395c734460988f24d021f1c32f06620b241f145d1859209022d8cfb70619160634486a88a9f1a3c186454d841e139a0aac36d02a914a629d92768a2b1584274c4c52381129623a84a489cf205435f88070f1e1386adb85b2899301dc33b93f2892f019c032816a891b46dc236c451106511a642884518f6e529a215cd61236d10a6573886312c1103e4288fb287df087483a822087db3c8c30843e98fd60cea1f3c41d07a90f660139379104224021dac6470d990eae33c82f505e65082034c59700ee17049388057052201a21cfc5e90d0e40ba1c2cfc910961e6c3f3945106950e0e0d181a903a614821c0c0a3094e379c13b8dfa866700bc0199413237a0f6a193c13312e10c8e2cb85bd0b76017c83942478512091a18fd1070dd90c661b7837f15ad0c26243843a85bb1c2c32f85b085870da413195cd270d046e08d81c703490aeea1b904c84eb18a412cc69b2891094654d8a8c848b18441508493253108fe21a9150847313d43eb42318b4a01da0c3c18711610236028808c845f2e2ca6a422d84c60da4150422b841e0ba481742258dfa3d0a100d02b00be454a0ffc1ff1db23ad41228d2883ff1b4c67482531d3107f6abe94d50b0e4ab20abc15705e24d620f7c6272a5506ae316913e82f7197c7a3415584ae0d220a8c15102aa247c343958b16a905460aa8151213505563428b4082a71654a3141518c521a14343862716b1053e26e8330829b0284248921e800b00146b88d6b04de35ba0a3c1c72abd051657b860c8257470cab6860a821f01c408740e18c321142067c619014e14dc3ec40c58c3a54da061c26924da454a05fc41b1f0a1952043c2630c2101de21a861080d302cc07f8f94809714d45a340378d86119c841846c801f11dc0e287fc80170b34911400982ca04ec6ed40078a2a1dc41bc837f12a500160028edb04e63a9a002c27704e23a72001c42f22f50006697800100d2041c69b82ab1a760a9c69a82ad1a920aa469980c9152e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb413a87fb23b22ada424cf370bf620c494087fb06da476494a8ab690830da44d2861d00120da45568a9302d22abc18f8a490d461b144248a9f108a2ac42fb884090933cdc2fd882710624a0479d87fb06da56147e89417156d21161b488c3117e0c7c52486c927ba454c2cb94829083187431494b1156d0c7e1b48841152605a43628aaf060e3cd498b937710620db455b87fb2b121a6c7e88541063d0cf62a1833c908305a49bd86c500121a2435588310ff657445708adf0ae2476457486290a8243fa319c2370c66518a14ec09b05390e6e1cd82bf270920ee0cc8b3e902b0e8c82c905288d311a42dd471584ae210236bc199052515be30a854c8ac7097c30745498a9211fa2abc25729a915262fb85fb15a511fe9f289ba88d346d410c85c087334f74a1043858d4a0cea19ec1990a620e120b4c4f302d10cb606c948d0d464014196417181da05c2149c13312d509460998960845f110c239876282d3094411784f100120da419e813302e60a4c9f595d306f60df455a88c1155a1a14355940126de20a441388310cca0bb43ab87e71e761c4c0db816901de1524808930708fe142219ec33d05f622c441a819912d50cf64b9952912ad094611784ef09e200241b4825106da45642af8ab71f362d02128c29312d625cc4ab897512ce06642ab951d0f3a3e64415825120990a4e0998293156a3e6c59f429387461ebc3d88787105646ca128cfcd24fa0c9a117c4f100120da411786c515be25845748a9302661a6c2ab86ed05d20664826836d1f5d08e62a091a6845f0da411c400986d20a4c117800908d22ba411cc96115262b9c0999528801313cc004422f801213cc1b494d9032a11a41178239026625d441a88b0847308bc00484ef06d253648b9846904721b2c2a884c5262214dc12891b7091a4d74a00883314920b943db86a323aa0e8c93a836d100909468e68b2c845f0a4c3658369001213cc27794d922e6154423484c516a608bc35191d524ea0d0c12842fb826625ca128c13b22e62054449865f01a2023c6ed8972845f04ec1cb833d153625cc6db91731c1a39c40b3916d0f7a33f2004c0090d461a7c341829306d208e413682fb08d208bc35a84690d9614d440b83990f5e40d42b186d70a8246c40ca949104a1158e35a949115350bee1b48aaf00121a8c1498369047211a434f822f168e2d14538871513a508be5a48b53045e1ae455b422f8a6a5242004c3690472131436580090a461504117846916920bec55b455f826625d2117c009045e1b2c262852304720a4c2a086b50096481c5a3422f845e1a1411c86b524c508be36584c50012148c2a089110ac6157ca7c856f0dfd00261b48239098a1b2ca7c8195001215042af85630346008c117883b0d6a211440b884b260e15be30e856e908b0da429a8ae12bb64bec82f94d690770da4234883b108714d45a4483b86d211a455b83690012150423482390d7220ec9038af09077065411c86b91c7a081c8ce825710761d6c0d993fb01462106168829c845f0da40048541052611a411c822f16c22b2c17dc5350d72481a117c369001215040ca829304721ad402588170732212c81a8ab515ce0dcca6994cc80130da40ca829308d208e436282fb0012012c5a9884105d22ad2004c4c506d245cc276822f09ee105c0f2829308d208e44218343001225d2421d2c92bb612349db48418d6a0e6481a8fad026610a4a6b8ab4845f0da436484c522e613b436592750b3a1c9444991c12856148411785db23752056364885a85f71314365836922e613b414984690d9220540e3819d108249d42ce872505f6080ca6a4841872e13dc20b813b067a376c42042519086293c128951c9087210c411952515f5210e565926b143520de29a92c8902b1314365852106d245cc27686c9112619f42478073098a1b2ca7c86030adf1b1440a429386d213c4234836904720a4c2b78ab706d21b1436595db04721ad441d87fb0d7e1d743db8a93155e49ac5248863116220da2b7c6c50add20de7e8887f27d915be27a856f10c61ae49cf86bf10761edc3fd869115b22b3ca448ae08d23529c44d83a28adf1ae49cf86910add0a4e27a82928d231afc3db813312ea529c4b0456f85d23eb49db853502e62d222b0d3b706e6576a227cda518ca09546ca443189f2514a185cda52a2e378a149c4f10d2a131436594f906d21b248e093f3086a158c44981a311de19f400d8597227649c414980af0356183a11cc23909ea10c411c85610aa215041b4830b08d21a8c22784c50d9653e434893dd106e13dc59593df0d5620a441887870ff615bc54892c712bd20de8ee9249256a0bd4936469184720c2c351869107e255f495694d48d2308e427b84310ac215442a0836908d2113c5938b2b27be1aac41b88310ff615bc4af81330d2115be2b78fd1155520de2d585e9064e4d4a2b7c843165910c611c84b30d8a195414c84350b1108e62b782390ac2158c262843088df4a84a7e8f2508dd15be2b78561089e0184595456f906e15842a8823906d2158c2a08469089e13141b486c50ade10c63658369086253e421a83830046006c1ed9271053221222b7c6bd15b24f7c35588310ff62cb437f88430c3a15bc55548378ac21b2c1b48541061611a422784c50d921674a408383086a2b6459688431551205685a864e8473) (ReplayFast.packedGroup 6 0x39fa0a8c43522f504d62f685b482531a2c2a18fb2801309f409a800902520da459f8ab5033221fcae1836d04ea2d4a094c27d02a205a40048369036a0c7c09442bb8b620e8a094c4f909ea25c44ab893d0576259c0cc894d0be604a218fc16502660c0c0f2813b1566269427a93b3153d0c0e0998f9a857705b44ab41b586d2054413e8009155a2cf427a8b0913a21b140aa896b10c606d4537427d84fa04d4573427d86d22a4c27a8acf136a055415d416d833205b20dac36f2552544a0a8c13502a209b40da8a1b00122bb40cc816915de09f457d8627286a45ec12b8423232a3e8c8dc427d826a054413681b514360024576819902d22d5c34f86c50f2e0db4a8e879f0c721ba48bd8541084646820dac135001205441b48ab51076570c43f925f16a505460da815104fa3e6c09982bb89f2258213ec151036a3e6c0998151036a066427c92bf10c2570ca828974836b05440b48369036a04cc27c8956836b2abc27a84f9027607946d28021117e2a7c4ab9505156e47643fc874727ce2692094c6c510c604a40f28e4882db0dbc3cc952482a300241b48151152a26dc27a8ad109f2258c0aac13302d9054627a816900120da427c81e502aa04cc0a88ab9162a27740b6d04d00f61d243c6415182661b1427a869f0a6a05440da820f060a1e3438993e7154223cc47a81732a0a2c4a0a8c69f0d8a05b40a881b5934e41340b9878706e227920b6c4f51611054603d815102da0aec55d415582d2002427c81e509ea24fc0aa897926420a5409d808d0526113a0aac36912b20ba410790490f121e141b78373206a253c0aa897a82a3059427a93210276023496e4135801205440da8841026a09f492a83f905d217bc2fd89bd136e066401086c510da11fc9909505040e0a544e083030c9e1e1430e943e84fb05440da8841026a05a40048aeb033209f42fd89b884fb2bacae8827d0d360ba4362904d063e1e1432d87e5206a142ca97834a863f1dfc826427da6ca2bc20a8c84105d204d40b480090d8a41343c287e5206a09f418f9365265e196c341868702a10c7e0da85ef0d8a002409a884104fa41343c788330f0a40d43f282e902d237148db865b0d0605460a8853103320d2c285836d0a821bb43fb8b5e84fb41343c687fb0a6a359c13e42398a8215c20dac135108208e4826878d0eb606d40b4800927a632dc362904d0f0e1ebc3c687fb0746529c13e836d16820b4434d86ed0a8215ca11cc841026a002411c904d0f0a1e3c81a883315be2b8c0cc927b232a155c572423982d20024ae881b5108204d4362904d0f0a40d43f282e915be08e40cc86a3063d08e6174932d14a906d60b48ae110820ba409a8009036a06640a89252836b06d409a8841209a1e1481a82e92a4a1b5c0b4891100122c5448f815114f64cbc38a93c516a906d609a8841209a1e1481a82e906960db4a6b91950f1a1d6c3f286d70d7205a436285311f5a06d44128805088e143411c8b48904b095c58b869b0dda1504443850c900b05a43f8c69116491b5e0b48b43108204d40b48009209a1e343c7875b106649ec36b8cb716a91b5e09a8841209a1e1481a86d70c2a05a400486c50fee066458a87f1165d1fde2ab91948fe3189c9d746d790820ba435c813502d200249e98fac808706dc155804320361c3a348c3cd22a512de4578aa6869f15047e841a98202435a094c1a9025200c435187f1034e4d8407281d3109a074440283f6863f54741a7836d11661b5c2864135826a0c7c52a86a3001204cc4b088d911aa1a441b486c9096e130c2cb87f70b7619f41d8948d2626555c2c391d68fef478c81544b7826a0c7c52a86a31082002456f819902d22b84ae886c5104a1fdc41484b7106a1e7c3f4850b0a8246aa41ac1992a3a0db436b8570896f1a9425b48258f361f9ca8e850b06da1b5e2a085430dda2ba2348c135001221045718adf033226d410787d5104a21245744135801221041b48835001221040998691026a49fc36b87d510fe21244ba483593a2066443f836d04ea23a209ac4f702691a460048169026a4f4c420831f06d21b148158207052a41243c6878f0f0e1fec41987af0d221a8c41a83a306da15cc2a094a70dda13dc2af483582d2244448989d30e2a2d143b0c6870be21a9a2b9c573093a448a348c8a9114a1a441d1869b06da5624375959d0c691c9e1b9881486e31fdc3d7837107451c5636493dd23ba1654a4141558d8a18e494a815528690dc6a978570826b20d4004816927a6210418f86c5091a04d45378b4116121a8c1b886ad250220c41b687fb2a610dc648785ef0bca2cf209ac841106a123409a800902d24f4c136819910fe0db438a837104ea2c4a1b8c19910fe0dc42fa85fb0ec241243c687870eb61fec3d787ab29120e9c07787268ec3066443f837105d21b143b087af2ab11d863cd8761069d1c5617486ad26be20a441982070eae1e6c3db87ab069e0e9c0518714906b21040b48009106a066459c4835908200240b493d3161621fc1b6883505d20c7c3628b3914e22d2435186ed0a82274c2fd86ad26be20a4107879b0fce2d0c1a7850d1167095c443c423226d08be078822e90ff547c1d1485b8d4a140a424c36d04e92116099895490830da44d2836915260c7c524884100122ab40b48aaf0d8a212454f8845156217dc35692811062)) (q (ReplayFast.packedGroup 6 0x1a6c3e3484990920e8a42cc5f116311f1e37a87c68e0714d4551466381a63d5232dc1d509d9037e42b8acf161a23b447880df1622196c414883110661fec3db866316161c0c21e85351fa20e8c1d3857708ee071415593408e0701bca0888588cc7037c5868b110cb620a4331806f15fa1c0caee465b9e6a49ec52f945b161d005e00b865a8feb005c3fa4835802e20d2412c0171049201600b88049083005c420473d802e1cf2223c017088d0cb600b832c8733005c1cc4625802e18921f6c01707d9030e00b80c28757005c1d5414d802e0532199c017066506ae00b81aa9223005c80c490f802e2e1a481c0172a95002e00b800a9203005caeb48fd802e4ae247cc0172b9d23de00b91b4919b005c46648f5802e4d42479c0172b4523be00b950291cf005ca0648e3802e405a31ac0170c69237e00b950091b7005ca5b48d5802e5312255c0170955234600b9216918b005ca4642f7802e0bda45cc0172811227e00b91bc9133005c9364893802e49ca441c0172175220600b922090ff005c9024871802e4892436c0172169217600b918690a7005c867482f802e3d923f9c017228903a600b80e8806b005c01a47c78c52098c03886e88e071bd42aa862900e6098c8d180710ce21ba22aac6171101037e175870280e718a42aa807301be3fa4339869d2a6647c49f8471182664bba383d02d0a49199e107859305ce199c9aa4703953e2b3c5848199109221fa359c017115618a437a86690cd6013c3d286e92a66554c32981d9058a423a34cc6292135198e25a85cf8dea46622e6c0170dea156c8c6936880e3454403895328a1b18a4227850d0c99172e2fb85e9138d143600b869d252a451437443d9802e165c21a861104d20f6441283d322a50f6600b84350b2e184413493f306a20e141aa83d30796573a1c2c01727e6067c8e084350a76459c7ca84b9112606ac133860e86a3005c9f981a1238210d41ad83ed0c1e3d9425c80ad0b1101be03786b516250cae13193e1010d088600b95cb0b2e3ea4110806885db14ec21a80772ae21492037c06f05d71bd43f9422180ee0f4c13483531069042e00b88252aa200d206fc5390aaa19dc33885210c0601ca06ec0171e4501ce2aa91fa80df005c35b862911ea201403740718b46555a037c6b9153d01b637e90ae80c7042c8584027840e4bda011c5392395005e011801701ba009c85c92bc804f008c038806d06a2005c63540258a0a10ea011c02710e2008c27a88828047008c3528343002f13dc01180df066e009c9bc8871002e009c10788f7040e1434038806f00da1f1c2de93210cf219c447c83350be21a1c38840178046037c19b9379004e21c41838017004a0e1447c85f10ec21a1c414882f10061e1c40582ff2092198c17282eb05da22e46e7890100c640ac10d82210b9a01cc2e742218c3a0dc2039c0271b9e23e403885cb07b20db4a0a4063804e21c42f8885300e601c4037806d00c6005c01288f7044204d47588cd11d2e37c401f83a906561c0c39d953a870b01cc038859d29c1037e013838501be13e447e452f8d6e14ba280c0bd00fd0e1601185010675037e1c280238046217427b80de8657172c2e48cac8047059406f8023002e04f427792e081bf037c9bc850d004e0cac34c889e865701c4037832b2a2a0db4013807300e20e8c3d8882b29c21aac34388f88d333cd441987b725ee0e9c10382d10d31037e96880de8d3301c4036947281bf13d406f80dd1f1e0e742868f8f00e601c4013889f12020de437c88d10d661a4c57c88f88a1b143446f8699002e009498482208d331a64038806d0fa221b2286c5c3118a1a94a3886990e0e01cc038850c8e0f01bc34c80710e0e0db4195889911aa2312383c61d0d3201cc038806f11b62264195870711c6239c37391d491cf231441088e691c7170ca3788c491b7231434c807111ab499c43648d180e201bcacc48c591c61be434c95270d65230e981867723811a6634c88d0917f19f41ae9572916722cc45f8b630bf22c7a45fc5f30bda2c6a459c9c913de17ac4f948a98fde3494a8c8f26914b19e433a867b0bc64a449df47ef9b061fbc68f4893895a12e4466459b8b3607d42de488787260852402c69b071a1bd412c864d0c9e1ba41c790d08ff3110c41647f78d8219323fac09d25d905662479586821b0024151408b80da01440fa81590ff2022c08680cd01a648e43fa85d5100a0ebca7a47f580a21fe404580d32472189c02887f90116034c91c81f50fee0432006c7f5001a272a28dc51b09220ee2430c36906bd21362398443094641740544841a84a53d241dc83b1c4211f4712483b890211ec71547f9883a07d420f880503ea1fe241ac67d104b13342658034900b014411085952ac51fe663d8af70ca11fde0fa8dbd044112a623c84a88f330144110477f810e124c8d1476980ae08823a3c6b50d722b2a38ac61523391b5e20883de8b4b1694130860c8d070da4131829e8cb7027c90045b1812a42921acc1d106b2224a2b9c0f304aa41e48be41358b26083c09a45579e6a3cf49b5410d821a022a286cf1b2a923b2a285c59d0e490f1e1e3876888ff025c15387c288d31bf429e84b50caa11ac07e827c889f1bd4a9a444788d24f74936437184c654da18fc6750cf2178213ec46b18de119a0dac6170c2a28b20b4c69d0aaa) (ReplayFast.packedGroup 6 0xa5e3a9941d283102de14b80b6856b0ad48b2495589ee52e24a9c1d1213d25462f48874929f15a487f494d89ee079246ec19f114a149433d94d0914b067c293487590ea237231ac66f1149096637a95890c6a096210ac38f0429250e05d8a850bd22a0a4a0c951127f17a42fb89bc924f14dc596488d8a6a29c22abcf3510661edc2ab93a928ad1d4e34f92648e9314d45a146ed8a6a274a052c0a518c6344c2038d1c8dab526c68284051e1518de34286d48c631e143c88f8c8bbf4bdc4d045b9a5ee29e20cec825033a386225fc369096324fc14d43f78dfa42aa1f9c0af08d50c862dc893481770c8405d421b872218dca23412f904a1482087c5b9108102ee08784ef025e043c37e821b27ba0fd41f9865505c21d2410c80bb0dda3e2c46d913687e7043c10d812f07ea0fcc37e83b3004212fc1fb864f22a6443c3a981aa87ef043c25f812f0c920fdc05d953687ef043c2588021043621b409783f507e60ecc2e08f530ea50fce09783b30dfa16542ef83f707e619521fbc12f23ba0ebc6de863100421d4c43643f58dfa1a04855853d20560a548e5421b825e043c1fa815b02c222341fb803304350fde097810f07ea056c0b083f7111b1364446421b803e086ca7543f78b2e177a1fac12f021e0fd48a9902b00be1bf41fb90710caa1a8c340821b1fae524c1eb8f6f08b618ce2678f9f0b1d0fde25a84b1076615ec8ea83f71ea646fa1fac6fd03020fce2ca86330d460fd401084b5097e0ecc2ef80e907e61d4a3a5c6810b2e5202286cad90c32285a0a2d2430289123644c88f70b7510863159296821f043c3a586a5025e123401083ab0d460d0c286815f09ba134c22389271fae108420c915288431a040108f6f0ed62264210492780421704a6f8898821f1d2c097848d23ba4c8401083ab0d4a043a3a5c4f70919177e2dd913d0b791236246874b0bbe04bc3a48597124d24fe9ce829e924f1a9409783b30b761f5c02f83d7075e51ec2a086ff0c3a182a423c679108d21ee010887a913f0234a7e85c090f700d447b885b879616ea42cc5c10796227a423d4310b791d2e3a5885a8a1b0cc4286832e8e97008409786ed07960f4c462848d0d461a042ef87490b7224d4102859b295e0db40628ac68e9340ac097472d857a55d238bc4b9095a03a2376d153025d177ea6389b08a1b166ca56449781aa1d2a246c12f091a16548ee88652859043e2ca86a10d0200849249481021e24fca2f448d80424774990805f079623142ca86a10d020084a408725021e4aca1c9c69d0726157437643218dea0084286416b8c2a548a097c48d025e51641908497025e254442c816b0b95125e19088590b9604bc2f485f7137a05ae342936f05a243ea097c48d11da0c844a7830710b2211c4a085df12a2125c2f88919236e20cc3db88310ff61c4c7e883a70e92151c2a2825505aa0b64097901102d5125e19088470bbe253c4a0895110b21d4443d91b710621c4c24b88330f6e1fec34286b50a6a3f448c9857726de0e8c2a3854501ee0dec39686190e2d211e19088590bd217dc4de848d05e227a429a92c9129a098c927448d908e0c84246862910b1211e19085cb00da0c84493848d10b21bd4326448d92a612342f88846891b26ac24689ba924f0c842e58021093a12cc4aa89271285255619085cb09661274a23894390b2254c2ef8943236e14cc99b49538bd217dc4d6848d1379254657985f11375253e19084f70b95251e29b8b2690b321644a345df8bbe279a4a0c9410be225f24a6c5e90bee185c4c5494793e217c45b24943966617c44e748598bd217dc4fa45df8be22d722e5c7510b961d4442c89c487eb18c41fa85de927719dc290456b81a203542b5492787260e44257c4af097a03a245dc387071203a2190c6270641152636086548643152419047f78c4e15261f885488fe71fcc32647698a76162429080ad104918be14d8769053d0c8619085410fee187431786ff12751fde19084d50a93167464d43218c4e49f419085490d421a94281815b117617542ef84d107ea1fdc2ee82e505e224ec8db88290f0e1e6ca6a825728f2576c55892c90b560bfa3fbc7f700421b04327844d00c522ee350884e911b1bf485590b90dc10c86313894907aa13cca2a86a50686250c91e88bb064215f47394321928e1a8444683250642249c2eac6770baa13b24a4c6fd275922361ea8943247a223449d49478d424c1418f814e928717dc2fd8b0c927f19dc27194e092772c4c2fa8b4c927341248f590608e931a148db936f106209543a448398d6a20e249ac8c5108124c61b4950c925b4dac9e89456925714dc50f49278e4a326a18cc53114450c3e1578b1085df150c173868929fe247c98e884b0b564bd20fec69f03f90abe06f8319124e1a2449886ab1052209c3cd879112720594495892d05de208cac0830f061a07cc1578935091a1a24355882900de4edc9e6825b20a243f249cc5031263249c06f8930926b4ddc5694931863224ac8db88290f3624b44119377032a0664a6c8ad0925b4ddc547492ba62e2b5a493c0df14d2291c2468a52924310e4305491f8a864b7a457d56128c512de31d863d01d10c6625b8a53096e0c6454744b7896e0dbc4578a6891e30a7c7b7876880e30b140384853841a410a312c8530c490e7e173839e91db1a741c587a48f8f))) (q (q (ReplayFast.packedGroup 6 0x98c1d2406d86ee00542c08207132e4e943c287871e761ebc10e89970bea17a4352806d0b9a189c0f7830e8b9b1bf456d8b05166e12ec496458186ee154e00a820727b629aa1e0c207233d0dde00a82070c2a14dc8cf4375884649ba188c36d12d1084e21182570c2105a641388331e761edc43c40ff90a24daa00ad02b002a084c4a380ff062202ec0b4884906ed0c4607f902b002a251c188802125922d34038c2eb0c5220140384311a0560054188821281ff40ac00a821306ea2724004924d07822d3410d86f50ace221c43680e9054603fc44b43c18176414c41987b7294e2ac41c9c2f105f90dde96d8b4c86eb084c00a902b139229cc344837526f62ac21bad3d919010c46539915706da0de413a8b4c85bb320416e804f00450b761ba95c90cf2007c5464213a056005457141698f5e1ec450f8816802b05a4109801501762cb434e87a506da4a0456c416982d24e7c16e41698426005405d83112732564c4b8839306ee249c2988b230e0205a21c9c2f106e90dde82988330f6e529c55443118426005405d902b05ba0c4417883752b2628aa1bac22d2b92471c8cd8c811202006c0e881a52b061dfc2a9843712750c461888b2d15521ae49de945516510c461888a9102631bf434e83930c5222ac09843118d3223aa16ec213002a02ec81592db20a620cc3db82dd05e22b644e482fda3363f1464042dd9512084e109801511da14dc00a80bb0c2a4b6cac689da842714dc30a958d002a02ec4d286b920ad04c610d85cd0dd1005609880150bee2a54535419b8f0e257a098c6152b1a00564e68015004217a409885e513ad04c630a80150bd217d4815819b0a6e04c43b789da833725043fb89b2826326543fb899c802b14dc30a89b51faa082410995930d4a0cec96d82dd15320f0417e89990d12160435386b70d722d9c4138791062200544d289d313b627444c486f70a7246ba00ac6890d4e20cc3db88290f0e1d5c098933f23220e8c00a870906ee0dd43c1874f03361c3c3d54659966e1fdc583465794da1fdc52e42dd85ba196432b88b4953336ec32b8661265d2a5eac98a0887b3572c1ec419d80360672219c5a3086512fe06884be8ed303343b442218d02088213dc6bd04f5067606b819c8217296c085490181fa2402036c0210c52179403685ca952b083c9ed47d984c61f648c14a918c2a2cb2546c0870efe10ea544caa90faa2732542c36d1507187449848d186ae234253dc6152a9d26a62ce89a8873f083c1cf4a5b813a0284292412f91b604ba52cc15f07c52136078884c94af1874a9044218b2e18442109536859f099c1674a5185ae4cfa2c7c4cf0b1d138e271959a949f1a0446a4a4782060a8a519c6292a6d28c69fe8fc70ec128be1b69134848b0da4131824482e341ac0b84a2dab920164116469f83a603a20efc69f11e907760ee81df0355289e4c486191399287e32b9176943b23a44da44fb8c4e01b2002c09f0042026c002444f90da113a002c00509f65512276c17f09d9284e1ef929f0c1d27d621780e88dcb1b9437385cc939f152c0d246dd832213ea258c6dd01b902de02b80b680e318a437a869b04ea174403886e888c7034c16f82c509620a7c2318652938f08347b9423d8b3608f2255c4ab1ec500de01b94fb139d19ce16689208ce319c43398a13124125964e38b1085930b2412c45d18dea18a44fa87a4848309042e889649437183430785a308750156ae48055045927d68a486e880fb00f403e498b83561832475c8eb13e924869ba94e50a450fb601a843907d903764c5809f01ba248401a4a13859a0b1430649dd93ba2712504c531146927e6a9289f91e650c3e35285f500da0c3a4fdc6150d7d27e612b8195099127d659a8619148927ce35a86b716b527b62a0861d118527a61af839d13cf0d7c0e8836493cb4e3456f49e187be443c30549dd805e0e0a3a8c751138d273e944803493971ad4a0f49c99392185430b8a2a8aab15545818619144d271e4e38b4a939328e430c8b26919314c459f489b913651d41b988c8938f0f0c59549519036254439949c5a92e182a4e0c1c31ca526f60b78840886710cc30844918922183a4ddd40b0d4d26e6a6a83de936f135c33e49b1a5d23a424d6c3df253e470a4d5cd551c0209c470349a98c4e22bca6a49a1934233624d3cb6b0e6203b46bb49a39346171c2e48f1093473b0c2e28ecc93433b0c2018ec69317183430780a101b925f61268e5e915300ec01c8000814b0294454497b92f625f4206840719fd25f668484091e091b5636a897c93070414047497d9a123c542018f0e92f73c54682840b1e0125c629b8a2a92d714c459d49698d3a51324adc24f12b5259616586ea871b14c453d42dd8d4e20a4415880305b908560048215013e026c150421580121a6c2b38215071a21b4ad680e892c714d44b6495f841e4e92459c0df1625175633885d4855f1a9415745cb8b9622ca254c0f7095105ee32b817a866700ac199495d896a3d5a195c3690655036e06a80da87271bdc1c9485b8b32216a122c2450c19256e032900c874b14d41d2422b8bee08aa070c53701c1182615686089203026c48048f9880a55aa377c2bd0ddd030e04f80c282f71aec0bd4333803a0cca0a0c14111f123ce35c8e3c81b7036c47948e7a80e239a4acc6fd235d21ae40d861710d5) (ReplayFast.packedGroup 6 0x400c39181531cbe48fc2ec92491fe6357c3be859b121e049408f8dda82a7172478e41058116181c73291532056017c73d8021076202ec18385a7054e03cc12a8601101a203c8018781217e0b6c72f826d0b36395c01a408ba056454c2d38e7b1cfa54dc8e181871cea120c2e2808b017605f46578105080a39ac156862102a617f20c3d153238640aca9b81f700be165c73d802117ca061c8a995371cfa165c2d38e7b115e3cc44f08f531cbe0fe42098e77056e171c65784790c4209342ff8153901e2062082d15323860ec4815953703ee39f402f85971cf600845f2921d020a39d40c38fe11cbe054c4f08f5311ea0fe473b84e509d603d423c8e791bba070c4834187876224d2082d1c32a6e39f481591530b4e39ec1f0840501160c1c6de923f1cbe08d41268640811739ec04595611cbe09341258caf048e39aa045c4830c3a39ec5f28187195e022c72f82471cd644e440c8a4b07f2100473b8105090e3d3422a84c1299e008a0c3c5c5080a17fc40687cb0b8a120cab08e5f056e18820bece7b0b8a169c05d841b0e8605f42fe880d0f7e2c720bec30708020ff473b8e731e9e061c0b2817d1b2e052c6ee441b8b8a02ec3e48813030639cc2fe8401083508d62d382b71cf602ec18385c500260ea411a8e730eda204c2fe83f9080239dc22a87098b2e1f5a20dc41b1ced11ce239843f1e7d12961fd84a48e0f26444c947019d0a101465946d3a1ea291c04746b99b4232e40b38de08d6701940358d008d333b0c2408ec88cb302ec4104657a5b216ea196c3d107920cb444c464b90ba0a8a1afd243295a0d7a2e6c6810cee16642e645f7a7ba00d410c88588b9b1a8c4628a5900690cb60af82f5065a08ea17ac6a305e916ae21a94928b47486c4c545638d021d1c4f982f10b2e49e22abc597260514b60fa814489fb16ec2de805f108112ce1e583d3118911a635094d51e92213a227c535146d0bd617a94f683a700240e98658885b0bc48cd43cf85e20e2c8cd43c7931606ac13389f50c150f0621788ba871b12dc3064377a17a39a2016d4350c2218ec1dc4019803200b41ed94fa86a31bd431488970f4a1ba40ec8716867b19ec420429d813e0a7217ecf6f00690bbe17789c11ba50bbe0dd81bf1c210abe019933a8503564c50741b58c2e271a0b6c82113da4c72036c1b50bea01b42d3870902da01b4157862703de53544a482570fee01b42ce9303036a17d40379463044e0bbc1408689057628a42968f4485770b9c1bc82ba850301bc036843d13fa29a4530889d071a298c450861704220a043428543123e272c7da837d0c110bbe0378a53142a57447a242af836a17dc2f4893f133a4ddc5a8416d836a17d42d382af0fee01b40da85f50b4e0abc38082fd0bd21a944a8893f067a0d44177937702da2d62177cac9157a0bbc55f4351896613f449485570abd0cf62f491cd27722acc35c89f90f3a1e847cc86bf0b56412217ec2fd036903fe4fc80ff26050bf62fa85a7055e01b4380806d0bd217d42d382af05fa10d41a887f70d4a25445458a4d14fe0cf44a1435189f629d217ec5f70bd255f44ce40ff8f42187407f41eb885e183a058c36904c632041168433013602c417b88e7270224020dac06d036a0bf445586f503d60da413187d922a20e3c217844e83d701b417e81b50d661bd4314800904ea253c0f5846307290bf61bb8351036a01b42d383c106d2098c0f7924d0866502c35388330f6e0f1c53c93db15d2081c11682fd01620bda1e3d40b0d4e20c43fd88271e760f1c1e7881523b227921e7c6a710661edc9358a70878f2b7c57085432b0a2a1498e43c186a20ddc1e08a790d121a9c55b8ae910660dbc86043c1a0a620cc3db83c111360e8a1e0cadf11362b841778a5486ef0d4403681b506ee074e21a853b0a221314216907b2382074c1e0846b015e23340d58562878319142b1871686ef0d4403681b50a7614440048658851712d437e862729aa194c027828b04490d4603681b506670024112804f07ed0b3e13189e8836b0b3c03681b50a2a564c4ff868927a618a451b86f50d361ba42a08fab1f250b3e34c81b58e1e06d432b83770d4e20cc3db88310ff601b42d393f50b9a4b6c16784b30a7610d41e38f9508d609f41e780d128c203f41999123028209a4473433390d652d438341b58e1e195c1bb86a710661edc41887fb27ea06d4167c46924d6285a0dac06d0b4e14ec21a82cf1f2a11ac02c83db0b46132c0da42cf80da10d4abe865706ee14ec28885cd25b6169c25c87ab098a1d3c1a88385114a06d41e087a306661c5c0d586790c961b4c16747ab86d621ac1e0931d0c8a1e0e2a088c28b9b1af42e6474f898a41ec45283550356183a32bc6850d12195a1bbc06d06ee1a9c54b870f10521ad49e683f705a24dbc50b470fab2628fa384c0df0e0318a43f646f78a7614442a946598a7610d47d4866d0cd6148470c930303a618b40d583f38e2e0fca32bd593140d173682988290d6a205c29a95b48b03561452b926e8aa710d4043832b0cee0d421c6c535071911a650191d914010f067d4866d0cd606d21bbc43508d106d698191c100e31874a3f406d8b4e00541bb806d0aa600842f485f50cae01c42c08535078217d40da81ef0fee0aba2c0c7f7160101c600a8207274a1e1c3d78adb074601c41bc8658861f)) (q (ReplayFast.packedGroup 6 0x9c475b86071d9a0ab43048fdb0a8e44743f0412181a2034c06a81411d8e397c42e8d6d0202336423b858701d6232c41640ef82823b1c72f80d101a6035442e8d6d08ee0eb40a08ec70886161c075893680cf05047638ec908ee161c0338ec3019635b472f8101020e336475c803900fa3b142218467109a0b4c888407d820233640838eb902c6050476384770b0e03ac00984a30fba40a4416827104c1004e0838eb902023364049806b02823b1c23b858701d6035406880cd181a10f422486070c063b0475b83b1252e0a9c009877320421dd438e872f25161df403e81bf1bea059402f8e4d0242106a009c271054e01ac12d91f503da004c74a890318ae03bc0df81c31c9a04846fa41639d9a17f4049806b02823b1c23b858701d603540688c0d05a20ab425487df0fba1f6c72f871d20521ff400785b1020201f40e18ebf1c9a33642338df500721df47628121035e059421e844902c63b0419495871ede240a03eccd919ea01f474a40679d92019c2e38ec50bfa0ab415382611d99171e0a08ec708ee171c3ef871d0bb217f675c81071cbd17662c380cb1ada15842e9c7a90eed171e2c381411d8e03ac25184431ada03f45b78eb880cf019c2e2cd6d019703ec72f406782823b1c76484770b0e03ac04984dd1bea019c0e180ca88cf336401c80651d72024c0a08ec708ee161c07580d308862134251911104da09c43ed8cf51d6e16c4007921b1c9a0d6c75f40cb8ffa032c3ed8505094610f422184668b0f05047638ecb081a158666c84cb8202397a233c5871d89113e2058eca87b3336476182ed880a3b2a130c6071d6d08863038ec4835f02a413892271d6d05060848e5e826f13646fa411f823e21fa07fc21b01d1012e295813701fe1d24036804b23c21714376813701fe1d24446895f0f16201c88c89a9277103fe0a08843026e22349cf93d3276e165c07f83d92bb505069cf851527a504de29581af23c2012c05d8137089e0504421940304c1050629581af23c2012c05d90530d0a209c79d81410a823ecc2b0852b035e478402580bb026e113c1108261ab261d22110d3d3273e1b3c1ec4141a7a64e7c29581af23c2012c21a91c1118619b433b84cb0c3a1b3430882ed0cb219142b0846b08ce09a402c8140826f04dc3a4852b035e4784110804a826f4f4c9cf852b035e478402580bb026e500c4219053104e3cec034c0690b2e01dc13091d107a62092110d5d50dd906be2e293b7035e4ee437682210dc61d22110c1af27721bb49db939f04da0dac36293d3276a20cc3b0804b0d2e08820d7c1af0b8b002422741af8dda1b140d7826d06d60bc436493d30b2a49e20d7c20b04da1af43a4821d2b1a012c431813b03ca06bc4b1456b8266259a2a5c133127915160b381708a3f10bc87191c28a27063c0f244eb8cf209d41ab95328567151415943ed83420fb2272c5970a7610d426283d913b912ae30c870a88ff1ad49eb44018a3a555a171c2e308fe10142008cb888ff3a2c2068cb4843f454c10f4037806a42b401b4437a7d227bc1058a4288271624255856a848b165c13185c1048a01dc51643958d1a0c343ca881e86ff0dfc378432386e20ad61919536855317a4393429586da10b207bc0bb27e9022e1b48263228d001e1ca9363000e10ec8a9902b01ce0354249842125821942003c395000e194430185bd0c4e14b413a8395000e19449b186070caa1be430185bb0c4e16f4891805f11ce022c1eb833b01ee1074263870681ef3b8c75f8ef71df61b5c20e82a901ee3bd467e847511f1022e0508395000e194430185bd0b76017c9b18a4e800f4d8c0508681000e147c815808b23ba165402f88fd1fc2189ca31415d8432085c01a408ba056001c28c868101160a54144815c811740ac003808b2112395c0d1408ba05648fc05b80070a32147c1f0827519520e540508681271e067c734883d086e165c8a994c101d22e4c33e87d700be236c7cf80eb018607b404582b509ee0ce434b8342856b195c6578ddb07f222a41b3871d082239ec20982b512fa11dc42a8e5f245a39c2045d1530b2e1a0436b814912aa32bc0458e74856b3b2477c8f19056a3c32209cef71d8e3c2c78a82b122c90d9e454807e85c726c465e415d876a54da003c5970b7a165c00386c50d960d9c8d8410399fa3afc1268efa814f28fc0538b2c800f104c32384930fae0f841b380a1000e0e64436815d129a076a003c41326c61f5c16080b70b76017c45c827505c63e7c84481031cae017c0508681000e13dc20dc8d502c5001e49980a109ee235419c8ddb000e22da209d3630b2e454c306805f117248721b3c51d0a2640ac1ca864d261a181c14a836687c30e5437e864d0c0613bc3eb436786d620f41b34395a2a6106438442dba43a193a125c2db072a347c1258cde872b09541248ed285b73bb467c824d1d750b3e33e8f6f024e240a15bc2cb2aea174c18a8634848f261444a820b143108d694f91610c99061e38083fd081632d20bec3690d02154c2cb837104c64c4c21988e705ee0b348e3854b059e3ce4a32415380124534151411f81a603441ca41059052209c3f38f3b0b0103be077847e811739ec20280bb2056165c2d381051cd6022c30085fd049a170c2968e5e8117022c73d840500ea181c73291532056017c01083b1118a0c1c5f2880d1026) (q (ReplayFast.packedGroup 6 0x60c241891922f202f40414085814206aa041ccd9007240943e487c30e4603cc0418eb9016e15e2008c05d090e031c6b684590c460fe43a68ec300163b0405080531b5e00e4006814d11c6436c76486991c9a37d4089801080bb0174763407d81c63b1c66c80f500ca00340428ebf038253bc03e8883171e3ada042c2cd10e2194202ec00b1d8200e404287192b4e33640c6805c810b002c76087bf0e7210940428ec280bb0174063c00b1d82014c6d780c7031a03bc76180eb1d8e03c4224842508ea0fec0d690251c9a1f7c0bb814681df031c06bc00d01ad031e051800b1d8200e466c80ed018e135476480411ef21c7c80e8eca818f33640058ec100a636bc01c8ec324d20d9c38c87bf0e72450406386991bbe04da075c18d1e4900466e387430f924502005c011001635b2065d5b100fd021626a8ec90083014c6d7803909ba03aa008c00d2b71002e1d880a100720034049804107f2104420e84191d8633643598ec71d9603d43be8475010a1c643ef87bf07ca0fac00889a3027e124c6fa84d91d92397c00590da8083014c6d780390082032c26a84dd1d9237d40e18ddf1ef21c7c3be80ee80830104763848708aa188c72f4041808203be0778cd88083014c6d78e5f00260ec4761812101e200e40298daf008201fc39187e308ea1c643df83e5002204fc6fa81cf09b23b240358093014200340a0849301d2002e00582a5001e3afa0a0cec308ea00e40298daf008203c403f87190f7e0fac4d18eca827f00e494e8f7908ea43f46e38e4d1d9242842004121893a2684077cf5b1cbd032e26a8ec901de0fe41d8848f1efa0f7c60680cb02b21674167932107a9032e1fc848f001a115422e8ec71ada03c423b811b1bea21cc065411b8126014c6d78039001a04440e18ff5054a1fd472f40ef87f2014c6d78e4d01de11740d68d6c81df08cc1ef40ebaa8637d206bc417031a023a066d5a7210e11ca029c05309e604ea065c4dd134102a666c803901061df4054405380a613dc09d408599b200e438e877d010a02a66b684c71fe61f42029d35b00a5019e17386311d01014e7ac8e5e808b0eb423d92d50ef900e672f8165007243a476340399cbe059400681e10072059487a8e5f0392014a01cc039008a014e6fa8cd902ce1d7c6d7403980723b040b2800d00a5011672f81c902ca00340f0403982ca003401c83f90812023c66c40399ada397c0b28039008a035c85c40459cbe01f422480f1008a09b446590ec808b05948b58e5e807300e466c8eb91ada011422487290f9e1f7c41687b904e23b3475b860703163b12022ceb90376336201ccd6d00ce014474a8ecb0b5a00e402284171d8500e60b28038808b112402283a9078a058c3dd406782ca019a03ec47908ee3b3446f8ec880cf0034800405da1ea35b201cc08f001b397c06a80d101a621740838d6d1d72019c6d7800d019a004e0d68e4c801b003439480d101a6035442e8d6d0202336401c805d02823b1c07590ed0ff202a47608ec5087a4a5a006c0671b5e034406980d510ba35b40808cd9001a3b242c390250e3a1df40b38df509ba3b0c009953f00f9019e080810700ba0034764811b1c9a06fc2638067019607e406880d301aa21746b680930202336401c81071d720504763800d1d9211dc2c38777134e1c6c15582ad054e40a475f8ecd1d6e0d5c135860704da1fe476240cb81a2034c06a885d1ada024c0808cd90072041c75c81411d8e003476484770b0e33d474a8777134e09dc38d82ad054e40a47668eb70ff2088202ec00d00ce19ec0a08ec701de393429186cb0a76032c6b681ad1cbe36bc08081071d72048402d805d19ea3a541518ec104ee11244c3412180ce03bc72680cb1ada06b46d7811d027d03be2e285fd00ce049c06881a306ba3adc04b83591d7e0ac40068ec9038a0b44138856102823b1c0068ec908ee019c33c86750cf6161c0758c0d00ea019401c8b6b045e1d8c67a8ec508920b3c760407d80fa3b12066c0670cf219d433d80d3181a09b413880cc801b003476081411d8e135476180d501a2034c72f885d1ada11240f6400d82823b1c006847509aa3b0a066c8bf1d6d003603381411d8e003426a84d91d8637d407784cb19b24a747bc80cc81df0594899816500ce33640b38daf023a430a066d0fd06b23932006cebf019a03540698e5f11023ae415580cb1ada040466c803900ca024c033858701d6135426c8ec31bea070400687370e62059c3e48cf51b5e54fc0fc811d12063b12033c4cb019635b40a08ec702423b0c23a806701aa034c0668cd91cbe220475c81af01dd07b60a08ec701d612943ef9025084906be06680d500ce034c0658e5f11023ae466c8d6d0b0e06bc0ddc71d0ba506be21e8067019635b40a08ec708863b142248ec107621004726851b019a035406981211d86397c4408eb908ea01ac60684d709b219f46fa860303764a4c76641638f7e1092090c4d500cf050476380d501a2034c76484771cbe040442e810719b235b475c806701df161c0a08ec701d648242e9406780ce004c76180d101a603540a08ec71cbe21746b68c0d088611247628ec10a161b5a009c0d101a603540a08ec91cbe21746b6810701de3b1409080130ca104860778ec501a2034c06a81411d8e397c42e8d6d0126040466c8065020e3ae423b85870242) (ReplayFast.packedGroup 6 0x31b203fcdf1049e382203ec597010e085c10c95cd087200d2035c3bf22a501a6114800a80bb001c266892080b727dc4df8301135d012629e86fa808301240208aaf008e017402d833712da1c44570404980822abc570837300d22d22020c041146e098c02386f9008228dc1b4804916864c3402e82f10d2e19fc7c0859722a6021c3bf90ad0a32116c21d405b808e479c02e404980b6274c02e8047161617e437c8863009225b202ec9a900ba2d0c53889d300d6066c3c9406b95c229c40208a3713a62d14a898aaf05ce01f4a35836d169213ac8cd405d808e1be45708a71008228dc4e9806b040e4e943c2879100fe2d1402e951306d22aba03fc0470df21a4c218407d968a52cc2a7406b808e1be45389321296640ec1f4800a80d3215c023405d95c22d144e98041146e29c434794b305ce4e943c287912a260c34a358aaf06da1f645a4405b89ea011a024c1e5027604cc6d24047808e01245a14047808e01145a38041146e016c4e9805d0be22d14abe800703de0e5a02ecb472056081c02293db14e1016e5a3804514e2010451b804716921a24489805b0d4e20a441393db0f363cec103824500d22abc59c81991045016e8a983cd2775011e0248b43008a29c45a389132056081c9ed89d30be2011a024cb4700da01165a38ae1008a2abc024861d00a618a45a4405386e61962024cb4715c2011455780491692014c5a1805b04ae565c5a286870456274a02dcb4715c2011455780491692014c5a1869d1226016c30a8b250436511c1a8836d05a23efa02dcb4715c2011455780491692014c5a1958d13a5014ea9b82572056081c8248785288e40d45174049817601143938aae808b010451b80bb1226012c1e78263085a2d241b6905325b61964419861d0f6e0dc430783a116860b4430a8683164a02bc1e0404195c201145388041168e1a244e980490c2e18645a18b250b2e18fc58585fb0d4e20a43c393fc8093274c16b8041168e01145388913009611fc5a48a31008f17945a24041809201044e982d7008a29c413689a9047a215c2cb94b31d7a2d24a60908906f20e74767404193a601140238041161626a42f98b44808f274c023805280932d0c30b804700961afc4e9820d008a476c53840478d6a011a022c045155e274c024805b0c2e01045a18b0b064617cc3138b4480b7274c0228aaf11da2d2435a805385ae012c9fd40498092274c0228aaf11da2d2435a804b284e1be433f82f10c2e01045a191e70b2e40ac3a58863113e4204a43896d03ca0c2a024c045155e2d1c05d88ed1692414c41987b728860e9a022c04513a60b5c1058939008f215c5a44045968e02ec1a2826d08d22d1434386a710521e1ca4f89d28083185c30c87f1168500e60468c64802713d401c80bb13b200e4009800b09ea1d4c05d8b4f0b92572c00886a3049a34041d5814e8073011c009800b060e00441fc8d09008201146bc80391dbd011e009902b2b960bd4351868100ae23dc1cc8fd7118a521c198404580261d4c81595cb03ee0cb48a94041808205840ad80130022131cae582f50756190c3e08e7a8083004cae586a307560cc201cd1130eed004e815801107f207d400985c307e20a5c18386b30072027404f809b014200846bc8d091dbe3c4c7878e5501da55a423d87c5204a3de480a8e13064a3bec0de8b8e80731a040098595205607d414b948111324772009d02b20fe48e406c81f5065a16ec815907f247203640fa8fdf247e19e4a7485cd2392057c02b805b01c6034c57b90fb299e0d7c0f481a302e9004620e9152801b2be477d400b801a0fe40228cd90022002c7628039082a10447638ec101ea569c39187e3125d00360228cd9001a3b04227805d1d92014c6d7804519b200ec00880411ef21c7c054400d808a3364008800b1d8a014c6d7800d008e3b1c24480491bea56ac6b680ed09aa3b2423e811b0025012626e8010808f004402384dd1be9011e01c804519b23b2c20680531b5e00ec07a807f0e321ce438e849d004200441d78e5f001a377c87e81c31c9a3b2424a94ab00fa1fd2022c01101ae397a008c0111d86397c0058ec500a636bc01c80471d8e01147af8cd9134200ec07a80ca808b397c00881c9001a15b47b480471d8e002c7628ec308f633644d08044808f397c2c58e5f00220724006817903c5011672f800b1d8a014c6d78039007603d4066807f1d821c8c3f184a3087a110c3a08d6c80230114008800b1d8a3b0c024953f008e1cec3e687a70a0a017476485071c9a397c0e383f90f7a069202ece5f039a00342be81e6808f002c7628ec31bea0044024953f07f20eb423d804500a636bc088806b1cbe026401c800d1bbe052c6e390fd2b5206e41838ec91c9a3afc86b8e95008e109c3e7870503e23adc449904706b615940d3404980163b141d6847b262901166fa8ec300163b140298daf0072336401d83d9008a54fa008c0531b5e37d40058ec51d8611ec01c843d00223b042228d6d01f233649348049228201163e287c91ef21c8c2808dde80233b0c72f80111ada01147ad8cd8808b002c762803905da0112008c011087a002c7628e5f088610fc6b687411d8100463b88ec68017397c0298daf00163b040248039001a031c6b6805d090e11643a686231d860fe420f806b19b23b2c00880e3054a021476692d71346))))) (q (q (q (ReplayFast.packedGroup 6 0x134471a80591c2a0cfc05d897300f63794084874d0b1603fc22f845513d625fc29089e280b312242688f5317a60ebc7be80591bf2177470a8315067101662788bd3044e178418f8595243244ec6f283d500b2042422f86f90c9e054c84481e281330fe44c18c8f081638da04ac47d090238bc1ef8e26812717b48f44031868604ec0f280308123466c131836d074a103a043c087012220a40b1809310ce02444148f35010d024e0488829037502460498091010e06cc04a83cf0236247204ac095040e024c0d98087002a025e10a80b0812b1e1c04a93a5114d02560488787010e4f040b340918f361d5c04881b50126241491588c10aa6025409b8914812b021c03680bb012620cc3db890d0fce1e1c04380950132025c10382ff1faa199435e850e812f021c46b81b3072601b2049c1bd2056081c3bc88d70126025c448827f05ae21da0dec77911ae024c48a8891050e21da0dac1b5087a1e6c3c38779012224548158207037a22449d2922b114e01f446041bd8126025c14241b5810e01b430a843d1056021c05d81e1123a06f4ac9804b036a0f3c44841e1810e02ec53d41bd923a01cc297890c8377021c3b089a9123106ce3cd922b1181021e46b8087112221dc04a8093012e0b5c0dd82830d7a06cc3ad87b520c506ee3bd87b320c504de8c881be810f06f40438097026e079409d890d10be04cc1818d9304c6230209bc91b026e1bcc4318137037a246c37980870cfe025404980090d9a14fc02088d7114e06ecaa688c08377010445391910eb23e649d28207042904de09b8041010a06ec043890c8377021c49181e1122a14c404a8093037627ea0f0c009123601244824137923a021c04a809923221d543f291b91219021e46b81e11236021c8c8875d0eb61ffc3da81370745078604380730081021e48e88d703c21ad448d8095012e14d48c887550eba3cec81a834d03d2021c4fd81f903e2231a0fcc1e1012a025c8c88755206a0d340f480fd118107c635a867f0df246bc0f789190d1607b433c82f12346187435f936b0c2a22b20f6c26303d9021e33f88bd04c61be48d781ef12321a2c043867903db471c8cd851906da49643074087a346021c30e851726d64f5445141e98012246c29d91e083c3246c0e6c4f1008106fe0428040837b13c448d41bb8eba06ca0dcc45923bd06d604a8097120a1c5446041b183b2233208fc6f50c52159c1758275129e286c3e3811e835f169c10e41ad80da02ecac941a991e20a6a0d3d0750545062e779818b006900c617d8d96805300c400d8029005e1a04190410f8d0212cc08741a38346454c2b382eb252e54420d2c5990779068eae5821b110e1c5c2e7419d8b2617b40da419b97621b320c5c1f903ee273c7c4418787b6016415141838d7a3f520bcc2e7287a0de49678243072905de3c795b682eb470c1cb800681ff159c44380fe82cf02ec353416381761ab20b0c59312be083c2f6916e82bf3d2c47986bf05a2081c3d08f0705350566401820f2b7d053e14a83a281df061c07740fdab9603f208ec11d1cd10536017819c800718ec001414b89da140a01ec03d12b5051e2ae86e4825f296c09741418a6a09dc13c93ee827f04cc9f6413786da0d3c969407d85e201f4161412194d22c3409b81210df204fc4a5808514c601bc29a8133060a1e343c7875b0ff61afc0d881b7032a4764492857114c2112c2a0923114b904fe44f8995040e4c8481d83390fa104de58684f90243294c4ca8a6914ce0cec342902b1352299483f85f100164cfc73d82490352342208dc0bb20a5044e3168462822342f40d240b7816e40aa073c5972b96021c481817d2b99038604686d2819f22ec216405da9aa097c31385a52afa16740f785e523ba02b43eb88990d8601740fe406ba056081c03580cf0426038206ac597294a0eec21d80e701aa03942d140fd80fa091207ccdcd0812370207ac85b0bed03c662383ff187d03be7468e8707fe32f2013c027205503ae29e91ae81d352ec2de40d9a7421932059c68b2599021604283f701de02cc04285970dfa12d4a6d8f9e816703ac2cb86fd010a1a0429e86cd01b20a647f980fd0b7e0f4c05940d9810a1b8425a86fd0b2e536c29e95cb0a3e03642ac80e881df0fd404240d9810a257407582e1010a0f2c1e985970d0214f437e86cd096a572c06c82f706d503ae1fb80858b2e02141f080872925036637e93390b1e26da066d0a92aa502162cb85bb0b2e16f42778597019a15442628084819b1bf42cb88850d02108490e8f8710d102de16d9536815b52fc92b40a98d46532201bc037016e1bf429d86f50a2213141c24037806e016429d80b70dfa1bd428886c5086a02b446e846b04ce1c5a01bc0a9016e1bf429d86f50a221b0405680cd04d220949f981a106ba135c01b40d791aa5182066c53b016e1bf437a85110d8a10d405688c311ba09a43228769035502de05b80ac819728144c082111335031e34a8430817b263c4f8820b148902b629d84351f721324118823f0c22183c1f6819f0cee18b40d587170a4202b420940b7886a14ec05b86cd06aa41ea05bc53b0cda229429080b7017a162205bc66d0a76148445280b7017b12b425c8883002e193a05bc0a90a76424c13e40a98a760da4054930d249a154a054c6fd0dea1bda042c5390a4247043eb4083880e) (ReplayFast.packedGroup 6 0x13fc128414995c6285c30b814715ca214c4da4147829213ec0a98ae70292021457188d9136a055450b814715d21f540f78a92828f1e5c93e8147072201b20aac15315ce05240428ae3159e17d49fa945515d1052646c85e511b25354abe859d02a62b9c0a481ef04d2285c0d68ae30d020eec07481de82a71674abe94d50c4e19fc37c88cf10de4d5c0c09561062a105439f4149952655f43138ae900962364573814915c6477499094bf040e194422a805d0a1a23ca0a4c7d5136904b627c812c826f26d4549814915d2054c09b8ae682a72a4c174816504a250020a4ca9305d2059446c814915ce1794572868704a2494a0a4c9b5152604de27a8155159d04b60d19444824b15a432d958881b3036432741238c5228cc2cb86f50d021a6c13a81a30dd20b142e88357099e4df208dc0370075041e0b188290176205c96d86b71681021e5058aa501be2c3407b8aa6807b021c01e4079810e01e2007c087001d032604386088183021c80940b7810e3fd2050c0870e6d027e04387c28137376c0c98972812b025410789c2812b059404a811b105215ac98d40958b4e22ca040ca151452529c505407f811e131a031c4232925016630b84e680af1bd431480b6807f28d40d68b3a8077087400a401b807600fc02c864908fa1204238826d0036137430380571836308403f826f0372300202bc48108e211f400d84dd00ae020418b806281031204238847d0036137402b817f067101fe5cf8c1b04e2308202bc6071dca09b476e87d304de06e4754401b9e12137477480570036048c09284df188609b433e86051dc209c48418d7a80af1374774808109ba3ba462184d309be01fc770827104de35ec756809b00ae0bf203fc4dd00fe3a22040c03309ba310c0bf826d09a6137c0408ee10c0a52540a49487077a03441a984190b061304281845f0d621b32040c01f188609b4138826f1af63ab486e81a5222901fe0e488ee80b31214240803b007e04b426e803f8902121401f8e2708fa38bc01d841509a211c41db8f7d012a2f4c70a826d0a82167439f94d50406020404f94bd1e92382c6fc824900fe01644e1409f84ce0d741ab82f106a6244439a81db08ae063c8f08340810304246f2403f807600fc13684710a8220ec23e86491c0a38b412a809e807f00ec240803f03c21924701403f807610540eb403b807e11f42408477090a04dc7078e291c66388c01d8d8103120edc0508bcd09b6134430194670e7a37bca198d5504e6059a01dc477090a38cc2408e2308fa38a45e6803b0c061c9201dc477090a38cc2408e2308fa38a406080c908e2054c6f086790cea19ec01d8e31179a071c0da85c30bb637dc12681b320061c64040840b1c3a0b3c0508607096e041c07d8380836b063c05083df09ea181c0e383410c5a06ac1789547020e26aa0a9ce311bae181c7008de1036a176c0a98df7060e0c4c12687671c2d06d60c78e3107be13d41a080bb05f5054e2e185db0c7a18e46fb824d03e6403c3b2902104ba0d1c70b9229073904de26e848108ee121478581b51e51018e3019486807f120423b8485007e054c01f8063090a120426e812d8b423a3a031c03f00c501fe2428e15031e3792031c4851c2a37942c58512807f018c23e848108ee150401f807f037604b47028607026d04b6238826d037a20ec04fc09f1aa6437470d84151c5a102c4e1409f882a2f2c136827704e237b46ff81f7013e1814a4a812d00be078a096c21f0c4e04b20f1c3af1efa23d20dec1bd03c307843038dfc83c309b4138826f1aa206e46f541bd882a0edc8b08f7d0bb6213a0ddc07f090206ec2d084dd1ce906e602b81b8837701fc01f847d090216840dd84dd0c063a220ddc4dd02fe168423e848117d63a247369487062e048c1a0814909ea13c4a15860708b2399c1388d6280ff00fc031847d090211dc03f84dd1e1606d62eb8c4509a6137c301867d1d160c5c09190ee80ff383c7148e230c4e38c45e68e0704da1b5c1ef8e1d07f213d427b84db09a245f41a087210176204430085a70b5a37bc303911500ae26aa01fc06308fa120423b80c1019209b4324807f1c1e38a47118bcd09a206ec36b83df0e5a38741fc84f509ee37dc01f8341036a0204183915e8377192426884db076e38c45e682c100ea170c2ed83f11bee270c2058e1d0366400c38c81bb1bde41f47cf9321094e1ae20ddcf6f285d06d60f981668367403c0b3c6071c0101fe13682c10c92120423b8f9f09ba3a2a031c47d090211dc13682d700fe018c0b3864903663c2c7118eaf1e4e09343958ed0836711dc0d9824d09ba38c20d9c4dd1bde37dc2ed923e82cf059c70384dd1dd5059e0b38e051c0610541ef8e090bb609346f9416780ea13747728c2109a60adc125406380fe120424280631c1613747774063890211dc2428471299642240b3824d00c638cc78b8eb30e563b5a031c0631bf2137476a41679c6e137479541539c661374794407f80ea120423b8485040e094c03f8ef1299642240ff8477090a11c40318f2e80ff094c0a98253040e01fc26e8eec82a7192471884dd1e4d04de7038e051c0610544dc408f811e040473d408f811e063473d40ff834e1e6204cc48b0d3d016602c8e330132387c2038e368133016471983f929fa323c2068e3680b30fe44c18c8f0132387c71b802109aa)) (q (ReplayFast.packedGroup 6 0xa4586809300a619fc03789c30bda083c033854d00121854024802305ba2a7441f8afe80cf009c0148b0d0df2083c05b816510c6019c52f40b783ca04ec2b58d8e812b009c37c80870161002e4e180270192025418385c320fe08a43f5800a80cf08a48978fb1018e05e48e7806705aa0b6430f8115016d03260048092812b297c013802913862c342f685930d16024c029802700522c34103806f1ee6185457e80270df219fc0248fa9161201042a18095107e2a7a04ac2f10121024e013802902c2014c586809300de270c0ce8a290bda009c107821d26b61be404a89fd010e259c0998daa812b1a2c11482ba8127014c0378a1501262c340ce89c2812700a4013408790c6009a040c78705ca4ffa029c6bd004e014c0148b0d0102270c049820f10121e3c182870309fe2112040c02700522c3417489c30d7a024c1078f7080a7014c29580270cfe1be48d78319006e24aa029c02700522c344e1911910121e3ca4f80530dc62a3a029c02700522c3488c88090f6e14dc8318531159a00dc5684027804e2c34588806d004e2c44090818702c620ac03781890e16020458686151066032404a84b500a628542288086812b2b342288a9c80a72c44586809512ce1bf406f806b00a60a2c31394d529ba0052029c6fd0c9a2c440b188271e7602ec30e86d91042014c2a0870d153a077437040c99622009c5868121030e058c415806f03121c2c04086150d0a2884216836d0cb218744a48acd0dfa05a2040cb0d0c2a2c44342816310661edc41887fb104e3cec05d80df02da222c5128a15010215541d1933f006e0df4511958501923d820b6c0411622058c41987b702da05fca538a9e82ff2c440bf8a8e82db2c440b188271e7620cc05d82f103de098c21683a506da2b3456a812902da2b420c9c163104e3cec41487870176412497d8fa100a60aa410482b283132c4458695d51385061e01388b282ff1f544e14121835a2c32013cb1100de009c0b1883310561edc0908085138605fca0884ab20c62b320bfc1231622058c41487871386527c042817f006e2a7a0bfcb1102c620a43c389c327fe19942cb804116260414584412194422c44013816310521e1c2cb95cb0d024f742de820705fe0b9427e40279622048c2d380270241039e9ee824501ce454a0b0c12301bd04f68e681d2826f1a6c31488ab02fd0366504959312d5031e33386bb02c102ce7c8857080c34f1c0c34029805213d403040298b2e064c01486f9018e218c34b84f5113e0624a6591e7108e069409181b3046a4d2c042908921660b4434080e9027a521c19a836d057e4e8406c861d026e06d40d180b300d506d617189c2826f0b8c09b89c283671a042ca87250bc50696340831d0dde166c2ea84fc8347157c220419389ea00a437c865525ca1abc0c9915308aa524a0c9c029108e1a048a9820122c5062600f8fd710b653aa014c597005103d633880068053031c04291e7066e07942de813b0b7603a49ee8029031221ec07a88891b4906262dd86f901d24f7434084f52252498419c89bd00c20c5c998415f86e600240af40b7838602da0c0c99f137e3ec44fb412fa71e04ba0bfc6f50c9e1bac3f986e882fb058c4dd4167ab9605f20aac2e12b5905260b188290f0e051e8248ab6826f0c9c09d8440825b165cae68263226e0e643eb40c78df2031a02cc21100b101ae03589b5026e2b8c09680bf817e29544da813715c6051c572833b047a01a205fc06b136a04dc0d18ae280d726d45748155008201ac56f80bf15ce059c0a48597142e051c5728761105204143c3866527fd01ae05f8ae702ce285c0a38ae500d62a4c4da876110521e1ca4f406b817e2b9c0b381490b2e285c57486b5006e01ac56c4167817e2b9c0aa8ae90082051c572817f0a862b7c0c0820702ce2b8c4da85f128da2a4c07ec03701f906060aa804115d205fc2a18adf017e2b9c46c81d3002905fe05f8ae715d2051c57289b50be21d84656931d105218741b6878712622a4c82482072056083c57140bf936a02fc5718137841e059a05fc0bf2056165c33f815515d201042a0854315be131434a84f90cfa47044b0883d01fa04da05fd153205626d437c814715ca05fc52a886312c202fc27a8acf00c217cc693417f8df20c1c0a38ae5136a40ec1f4806882cf051c57281670bda26d20b3c14715ca164c0aa804b02ce29540368ae710ae2ba435a8f730c2e285c9d2878b0f0a202c3c889b50d1e3e9c880836d1506226a0b3c1550096051c57289b502ce285c30b91191012201c3c7949f23de2a4c4768ae882cf051c572817f15ce26d42f686f90cfe164c0aa804102ce2b6430a85b31002202479d878f20922a4c17888ed085a46bc574836d0d1604a40f68ade82cf05fc57381470d2e19fc0c0836905e2098c8e3803702ce4e249b08f3910960f8c98d833704a106060bf8ae70df204dc214417f828e2b942c985a70d0e17a40a48163122e20a44138ad90f0e3cec0b390491525059e0aa8041028e2b94476842d006e2ba41b6812915bd05564da808515c6083c2788ae702ce29540b1882910060214571814715ca17a40aa859311b216cc2da8615077e2b64098895d22ce02bc574842f0faa033c549416789e22b9c0428ae3028e0e7c5724155810a2b8c50b821102922b9c0a38ae5136a4464404878f060a) (ReplayFast.packedGroup 6 0x12400b86c30b2e03a481595cb000e44dc0fb88251132149c290812709ae20d2024c01700ae4f74a498007000a1b0c00b83b300ca148c02b82052a6e00cc024804f0b2e03a4ae581d1059a23541ce4065800a015c81593dd2926005c1d98f6f0092013c36286c30a3a3e2407a4057800a005c1d980490d8a1b0c2cb80e922a6236c08580dd226e149c1c1922706ba135ca02404f8d86165c074804f0962042a027c005205608147b786db2a6d012600b8f8b22a5005e361859701d240acae5885b086a155c03b82c703ee209401a93f3238205340d0801707e6271201fc2e706f21e22013c6150d6a16dc0bb89fa8043009c59f804900d6058c09b8b4108da013c41987b7017600844b5818301b2574c10383928043012409b81070042013c59d86151645008609b804900d6058c5a0846d009e008429e8b3b000a04dc5a080f7007d012601080850091014e1b4818a809f0214010403f955a256451a402789e200860298b410042013c01f806b0052009c4bb8979127a14d410782930d6a05cc999830512ae185c3c389450f5e053a013c0410042013c03580531682009c02b800b13a204cc107943927cd015e27a8020804f04cc0b986b50052277c01382f100ae4f9c27a800a80af14d409987450e261d5cae287b5027e06dc13d83a3032a4a9c520405390ae0082027c02110ae29bc01f8b4100d60a4c9ae403f89f200860358041167e013c0108049155a058c41987b707460a5401f4021809e2ab4025805302462d0435a85970042039c9c68e63032d008608380211cc5014e0918b410b2e169c21e863f001646dc964883110661fec3db83a31fa215dc485837b0942003c30d906313a1013e174804f040e41243c687870ff61ebc0298b57294e1e245a0836d06de2a0411c896880a741243c78833068a058c024805708562d02027cb3f205601240b188330f6e20c43fd846d1fa20e8c5a085410621012600c806d14f900f6036933702c500ae00280ea804f00a455d402186d210b41318a8d07120e1c9e5401b8712044200cc06b026e0c1c0369377169900160158021000a00640c8803d0032001402486810d9219fc04692a105460bec00d8026807b0064002802103220014363808d08de0052010c005083e028200dc005030a04ea00cc0050092006420f85488033006433f8503000a06345f240198d0219fc05084bb096a002c61883d5184e189c3a84005800a006400d80490d8e1b0432a864f01b643ec25e806e800b0014010866f0cfe02a403240058cde00f436483610cd2008400d86c7000a3a0c26c8335009d0016024801921f61b04327866f007a1b241b080210036001424c804e800b006402486c10caa12f4010868104b24914002403d803213bc01e801b026e32a201ec03d013a006400d80490d82195432784bd058e026201ec66b0c2100ae02486c10c9d008602980210032028425e803d0cd619a4360866d024a563c120802b059212ba029c0210032028425d84bd0036122c2a080490d8e1b0427b864f059601bc466910d00cd013e340867f009d008602486c10c9e008431392428043006c165861d0a82012434086c90d8219fc043829b00a6008405d8625086e2f72029cc090d0219fc21b813700a501be37382cd0361019619d8c2480a732b405e40198032031a01ec4d50035006600d84d50032002c34083d500dd0066005806f087a006c02486810cfe006461080a10af611842818b9f02ca00f40b8826d04ee1aa4600403d80923084127807518010066005801b0806006425a857d17dd0066050867f0d021b1c00c800b080a140c0b2801b09b2012436084b908aa1184049864f18462f44625882f08f630dc15581c1007a01d4604401b8036032405086810cd219fc336805307aa115425a814b2afa3d4a029c01b001602dc05080c900a6102c04a8bf280a702545f4401b819202dc0508415003636e42d08bf080370124360864f0832105425d84bd07f236e40a180df01960194079801b090201e461f8c3722820714155805280f3120412a80791866450484a917c80f3120407981c5055601e200dc0f300ca30e46238c3522fa0714155871d0ae6006c04f40df8636046487840cbaa7a2f8a064cbe5014216840508db9082a002c05b88fb014236e420a80b700921b1c34086c90d822f1460f8c2711ca0ebc1ea93c71732129c21e8bfb0336093c13b8544816f02dc0508db9082a031e02486c10c9e189c5c286810cfe172a05bc0a10b422dc2050c0490a91021e02486810d9207d404340958cfe162c7b54093809203cc0768b96810f18bc10e407580be012434086c9043a0abc8bf83dd08c2069a037c07501e201bc72c8b7e80df0ff42028b7c80cf1a0433786c90cfe309461794d1009d014e3e480a0809f1ccc036881a80930124027844d0cfe0cec340821d17f6091c065813728ba02f41bc8c24809319a4337867f00920afc15e94c88093013c7cf8681043a0b4433f8bdd086e091c09b906f0179009e21b8bac8017002c0a9802680172c3c00581611625002e024800b159d01264e18049004e00a458686f90126058433f8053041e019c54791af012a14f405b4067804e00a4586809300920584029820f20921e143c8837f14a6009c37c88d3027a2b44043830312cd014e0138029161a17b4024805300de15bc5664049804e))) (q (q (ReplayFast.packedGroup 6 0x16740468021026e1a8403b84c302c6209c79d88290fce011400d8b4d0b020102016c59d011a023c350807700ae2a340168015243a55f437e93910771015e2ce808d0d4201dc2ce957d0dfa03341dc40518b3a18f411b85e6808b167499094d501d241cc01ac59d01d2572c8ee957d07624c84a6a81f7006a189c091837104be0a24056865108aa3d3402b80068087027c0218051014a03f402180a500a20114010854306e2187437f40a58152029451340af817600f2054c837008902968db88310ff60144022803723b20082028c9a5013e46dc0288832813f04dc4ed406d8a8201862748020808b06fc021c01b13a900f63488048803701b40228163105201841038787007a010c824801b1551010e05d95bc8037010c2d3836905e210b48e380230035011635280bb02c620a4030820702f6010c01e806b008a05ac0b188290f0e20cc82482ff15520b941874061807a0052028c45100d500f602180090086027c01e851501ad00f604f80430b4e018401080a505220a241f7805100da169c03092450152010c0b188290176081c06c87870082060c15787e70d4a00f4a50957d0846030201ec0d9001601b405d818302c620a4ae083bf0079029606c800b008601b42d3806102c620a405d82072b820efc04f804103060abca6a8a13014a034486b803d8fde00f2052d4d5055e284c92280a50c5e0a7c2d280af03550296005858d05be1c5c05240c786d20bc401b8263270d018603080c701b5016e43e81ef04c6033c02d8433142610bc31584ad0935031e168806d02c620cc3db80c681b704dc021829d07ee037c09e86a500863204036816310521e1c05d804501d6412406d8eab134a490c36e40eb80da04dc10789db143a01ba06fd57d0c4e10d432894cf2a720a8a06dc1370042058c4138f3b10521f9c3c380410292561417f861d0cca0dd430740d989ee0182060c04505fe1994172850f24de06548e3814680c3030409b806d00861a9403082510abe0114037836d06e610b4458406180da058c414843d2636083c025806100d5035e29d85110279031e1d3806a81830ccc02140b3835607aa054c21b0d3a0d42037c163104e3cec05d86591f924d1c30e80d880a71484010404380da014c0d6804301ad014e020805300860dac04f405380da058c4148787100602ec00a820700a61854270405380da02ec00a820702c620a43c388030086138430b8a0c808701bc01086b700da058c41485a7008614c44e48816808701bc0108531087a1adc03681631052014c9e6853100da058c41987b710521e1c3ab828d00d60c141078043074501be03682f1011a164401b806d02c620a440180bb0b4e005410389c90b6501860b188330f6e20a43ab80bb2502010e02183a680a713cc09b81af002a01b40b188310ff603747e880df018d00ce1bb8014803b13cc00e813700de1a8c0c7805305e2055c05491c9092e088c0f388710202042427b800b00660024030897a80a7063c00e813700de058c41987b702b61a8c05d830702ca198c7fc832f28fa53cc32f818d00a6475c2a080b280a713542ed82ef1c26342477d8f1b1e32395408b848505721b440608ae901e60e9a019c2f10d4a058c4138f3b10521f9c351811b0042167403b80b30986037c5a6858100890076037801d00660bc40c78fce80670074331823b026e198c7fc806f031e51f200ec66301b604dc037801d005e00cc17980eb03f607d4046941500a63fe2075c06f05e6198c24b80eb01b60024076818f239103b60e588710c9503ae06d80092499036e09b806f0d4a00ec06d85410a52008406f8b4d0a86011206fc1ad01ba150c51f40dd8d4a011206dc06f0167012c05d80b3008103663c1802081af01ac05d8137147e064c14040cb81964d0c9f740cb8d7a09ec0db87590eb63e643da830502820e9a064c7af0f5a1f9c79d937f1039031e01b8020817b0f4c2e040b79e063bfc2838e50810702dc09c808318e502de07c8c76800b00140d44023800a008a054c0050b3d02860028958813f0014112409d800a0ed204cc00521e50256002876a81270014a40408f800a5092046c00524f1021e00291ae80ff00142c14079800a15fa03bc0050cf901d645d8f9680bf001433b833c80b721f42168263019e20bc248404f8a760082024c06f026e1a94ae5804f00be039c4d4833b00b6023c09e804880bf26a4037804f056a187409b940b2056081c04285ab0d5600844138f3b026e0104ac285b8809f01bc2cb86a5026e40ac03a805f07ae21948e191372afa1874642940b1fae081cae5812d05120cec0274075a2a601ba027c04f00b601fa037c06d00cf00645394065a3b22d3202dd02b040e002c091805b0bde17cc4df89f729e226ba02dd02b040e002c5a780bb0bf64bdc4ce404f8e0e016c56385de8093165c31f800b22a640ac4f086d508be3d348e191e30c8a4c3200bd02b0b563f5ca49800522a6165c07483d70246572c003801701ae456a00bd04522a5004e0098017098a013a00bc00500261a6c361859701d2572c0178835024e3a0a009c0170b2e004c30580072b9601248a9902b0b2e004c30681f711320f241628057ab96165c07488250d8a1b0c8a98921025e068417b94d10e964792009c05700921b14361859701d2454c81584c5002619cc4a992851f1204ba02bc00522a6) (ReplayFast.packedGroup 6 0xda41b1832b01a202acab7807d05ed005600e842d01cd000e001803b026e0b9c01680bf00360de447f80068007000c00a8137010a0194011802d00d6032c02040158046000403383050f163e64403801525c6000430b802c802b019c182878b100e000402393330c2e16a400a813501261fdc0374047826e1ad400d4003804600b40268007026e006c35a80030002016427b809280070214023802d017e001c09b801b0b2e000c261807320c61ebc3f3806324dd02362a194a706e60664064407b855e0092029c02d0416001a017c08b009e27140468053005e5592018c4f70061000e35180028043013c0458020801701ec00540938bf2002a047c5050a7d00862928020811b149c010408b886a0082043c19f004101f621c802080ef14640104073898a008202fc2190179014609b8b4c806f05bc1e3400f8a82003a011c007009601dc01b820d005a017c0258009004500de039805100be00dc00b94f1017d01ce025805f00e6006a03cc3c300150186365846522620a82019c0ef001500ae17091f6803b01e403e82450002021c040807d048a00041b6802b0d6a00cc00e402b80560db4030407d80f201f4043c38b023d020e24f800a80fb01e4131802b06da01f4ae5812c80fb081c00e800100fa020630a803c803b1ad43308789003901f600d806b29aa01bc345804b0d7e20e4023861d234619e41d2407980fa098c1b48691249a01e40aa821501620e2405980ce80f30da403e8691249a098c2198079010219ec33a867905e20be408e84eb0c1a1dfca308095059a4574038c33b00e102061b48691006e279c088836480fb01f4000885b2056572c2cb81670126057203ec00b006e0084131802b06da535403785eb00fa020202dc36902aa085402d80b0810301ac1d187af02b2001a03ec36d00fa16bc020806b07461e243d682e71e7600ec094838b003501f635b80618082065c035402b80c201f41b486fd0142044c015939511a2195203ec0610dfa00ac13184be80c30da401180210dfa00ac042807900fa03941c481d503a2076419d808100c202dc870893307ce01c2030c4ef00c102061b480230dfa00ac042843b055e0b7203ec07d06d21bf40508113010501f60428369071e01f4926886c80fb1a6c2ad4079839601e4040807d1b85020e1b480230dfa00ac042808b217a0b72040c07903963fec90581310396370c03c407f8c2a000203cc1cb00fe01e432a86df0ca101e603c81cb03ce03ec341407f80f2072c7e1407980fe002403c407f839601f437e839b0b0a002404c407d8dfa16140434033841e00ca03bc085000300045a54031800200c203ac001030101c6000809a80df00045a74067800210da032c0010ac50186000896480bf0004464405780021d1a028c0012735013600082fa80930004399404580025272021c001121100f60008b2a8077000453b4033800227da016c001147900760008afa803700045a940198002284200bc00115690056000898c802700044cf400780022762001c2f100ed000600080132b96005c00a800300fa039a001c00700060122003c0170026000400a820702c620a43c39049026e001c55b40038026000400b8015042e081c2ba95cb00861234096800300321d82001c0132b96005c000812d002a085c2cb8575091a048c001852d00861a943a5833b072e21d40088102802f004c3488016803320a43c3874b0059005e0099153205600049ee85752b96043c02440138036019c00d816310521e1c0098017002a081c18284f724fd005e00b8000802700040098017826e006c1998041169a01bc1b6842d11c1004e352800b0002002400d801500660f5400b80130a0649fc03f8082802f01342c680fe8027002c0b188310ff613cc020801b29122c9a007c54300c1001e815915327ba02142ba95cb01761a943a5805f021e111c481912928f601c409540018006010c00d8001043a001c1058013001e02ec2f88019150d004e00d86a5027649fc1828da90f1e0cfc4198162801f010c003820b0002087400e8e5a800f000400d8a388003004c021800f0416165c0918085000200f40b188290f0e0bfc020866509ca008408281468003005430995cb00260354a5280b90246010c007820b0b2e005c024800702ea0db430e802d0f0a3cec31b84f70abe029c000402da74a4124524401782c6023404088288027003c00980430416058c414878705fe197405d8a5100d5004e352833b0b2e00f402480150b76395c06184210026005a007c085005a02bc091800302fa20cc3db88310ff610f4021801b009628ec50b888f008228fc3438fd107464cfc96d857706f60b64007861a805b000c021802d0be228ea016c0151fae00b489e9152805b048c2cb85bb07a2524c83980072a6e0db430e8821147d000e4d48045000600ec0018051008a5354313957d0dfa00b402b400380a2000c17982f10516535431386fd297a412a028c59d02de1794022816300a2189c0a88021008220c43fd801b00c9015e00a82af05120c24329405180060b940b188290f0e005410382fe805b008c14780148007015c016828b005a167404686a100ee130c04780dd013e000c2ce816f0d4201dc06980e304ca08dc028838d00ea138a04fc53d0c4e1bf425a86332095023e2ce8021026e058c022801b020a2d32016c02d00af)) (q (ReplayFast.packedGroup 5 0x28e400480e0801f000c000802913a9000e00081cd0002000c2b6800f026e1be427a89db10c6083c0f2813b0abe25d46c7800b0071003e2b6800503ca04ec19c8d97026e157a002c4f90001000e35a806b0ada000c002820f002200fc00789fe80234f34a14400f8002169c10e86f909ea218c04981e51cb5001600080030df21ad403580051312032c431854a800b000c03580050b4e01ac30b89c913fe003c04440058ede2662001c00100d6169c0a98011002613d400491e1000a29d410780030d1653c45358a49001e098c04b809100c200ac21990d70cf200dc509938b0065001600085a7001249348f084f50d2a1be4035856d10c607940708017011e01cc00c8015085a0bc41318389238e0014436807722a9006603594a70f5e1e1c97940178ada07940278017011a005200bc0c7217a016a00ac13b12ae22c40058c6480270044000806b09ea004c00189cc8027000400491e102a61b3c035804f00260e8c3d68f3b0252275a009c36d00d623a4216899880071ad403c80830c2a27ec22980030f6e028c10383a705a20432008c06b24d602243b787af0c2a1e1c4af800f139900360148000800f13c4000400380f214cc013400180d6000c011802d000204dc00d86b5102e1ebc83180068007007400b8137003a015c011800102be006a000c001000618640164003800600f2000c003003a00340008016801b010cae5807e8003000c006902b00010036001800d00030204000400d80d6000c09b801d0b2e01748a9852d001a00547c5874b002201241cb833b0206004a00ad153042e165c10389030c22095c9b3801a801b0c1c0018137003a572c02e902b02ea08f40378207067618740348074800704dc00d800305d2003435e8019002a01bca6a957d04ae108c04580410692150c3cf87a10fd221449bf85088033000c1a28044802b1a2c001801500323ecc42887b7294e02fa00cc1950a82066401040158d16000c174800d06961e844288041025201b47d9400d801a000430b83330059000e00680010c2e00540018018802b007400b400d810a00c400f93dd10b604dc00a805f2b96165c01a91532056051403789ad021e01241cb833b0019007e001801f0006005c0178003010a01040298199004a4cd43c28257018a50fa017c1370035007e2cb801e804b412400b401f80e600ba00ec01d2bd600541b48263085a0cac498919b06c618ac33d867505f2009400f803b038e073c043807b08660254038403b926218acaf581ab10da00ec341401f8c56098c1b4829b012e08b4170809d003e01da012c01d085a466c08e809700a9007e05a801f004900ee131886105f2) (q (ReplayFast.packedGroup 1 0x1c02540018006003c006805100d60004539800527d625ba000c00109ea1be4431896f0276002c278800100d649fc27a80510d6a01040f280cb18ca) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32248 : (runProg 6 (evenMask 217) (s32248,get4 s32248 0) p32248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h42 h64 h78 h84 h90 h96 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32248 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5214,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z6374,Z1824,Z1824⟩,⟨(R Z2692 u56 56),Z7233,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z164,(R Z4172 u84 84),Z164,Z164⟩,⟨(R Z1098 u30 30),Z5486,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6754 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7455 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4510,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5656,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),(R Z6841 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3318,(R Z7743 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z584,(R Z5058 u84 84),Z584,Z584⟩,⟨Z1569,Z6010,Z1569,Z1569⟩,⟨Z2489,Z7048,Z2489,Z2489⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5248 u42 42) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),Z6506,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7272,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4323,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),Z5524,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2048,Z6773,Z2048,Z2048⟩,⟨(R u121 Z3059 121),Z7513,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5701,Z1378,Z1378⟩,⟨(R Z2342 u125 125),Z6869,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,(R Z7810 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z644,(R Z5101 u84 84),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6082,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7077 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5286,Z969,Z969⟩,⟨Z1927,Z6626,Z1927,Z1927⟩,⟨(R u117 Z2866 117),(R (R Z7297 u16 16) u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4383 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5571,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,Z6793,Z2078,Z2078⟩,⟨(R u126 Z3200 126),(R Z7589 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4762 u84 84),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5767 u42 42) u106 106),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3428⟩,⟨⟨(R u7 Z722 7),(R (R Z5126 u84 84) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,(R Z6174 u16 16),Z1718,Z1718⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7150 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3644⟩⟩,⟨⟨⟨Z87,(R (R Z4012 u42 42) u106 106),Z87,Z87⟩,⟨(R u117 Z1056 117),Z5446,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6728,Z1963,Z1963⟩,⟨(R u57 Z2944 57),(R Z7416 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4452 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5610 u42 42) u96 96) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2226 107),Z6812,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3254,Z7667,Z3254,Z3254⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4828 u42 42) u96 96) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1496 u125 125),Z5852,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2439 107),(R Z6937 u16 16),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3491⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5167 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,(R Z6302 u16 16),Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z7197 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z873 26),(R Z5222 u96 96),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1831,(R Z6394 u116 116),Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z7246 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z189,Z4196,Z189,Z189⟩,⟨Z1103,Z5498,Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z7468 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4548,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R Z5664 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2316,(R (R Z6846 u28 28) u116 116),Z2316,Z2316⟩,⟨Z3323,(R Z7748 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1591,Z6030,Z1591,Z1591⟩,⟨(R u108 Z2497 108),Z7061,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5257,Z926,Z926⟩,⟨(R Z1895 u53 53),(R Z6542 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7278,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z270,(R (R Z4332 u42 42) u106 106),Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5532 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z6780 u16 16),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7524 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5712 u42 42) u106 106),Z1386,Z1386⟩,⟨(R Z2347 u125 125),(R Z6883 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7826,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u78 78),(R Z5108 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),Z6106,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,(R Z7085 u28 28),Z2572,Z2572⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R (R Z5421 u42 42) u106 106),Z976,Z976⟩,⟨Z1937,Z6650,Z1937,Z1937⟩,⟨(R u120 Z2914 120),(R (R Z7305 u16 16) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4400,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5580,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6797,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R Z7594 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4800 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1469 u30 30),(R (R Z5773 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z6900,Z2415,Z2415⟩,Z3437⟩,⟨⟨(R u71 Z736 71),(R Z5136 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z6202,Z1741,Z1741⟩,⟨Z2623,Z7158,Z2623,Z2623⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4132 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),Z5453,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1973 u118 118),Z6737,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2949 121),(R (R Z7432 u16 16) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4468 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5616 u42 42) u96 96) u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2234 107),Z6817,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3258 u125 125),Z7712,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4844,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),(R Z5947 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2446 107),Z6948,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3503⟩,⟨⟨(R Z809 u96 96),(R Z5173 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1789 u43 43),(R Z6318 u16 16),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2668,Z7204,Z2668,Z2668⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z882 26),Z5233,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u108 Z1846 108),Z6430,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7254 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z194,(R (R Z4215 u42 42) u106 106),Z194,Z194⟩,⟨Z1108,(R Z5510 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z6764 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),(R (R Z7481 u16 16) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4562 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z5670 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2322,Z6853,Z2322,Z2322⟩,⟨Z3333,(R Z7753 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z592 108),(R Z5088 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1597,Z6046,Z1597,Z1597⟩,⟨Z2507,(R Z7069 u16 16),Z2507,Z2507⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5266,Z941,Z941⟩,⟨Z1902,(R (R Z6562 u28 28) u116 116),Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R Z7285 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R u7 Z1143 7),(R (R Z5545 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),(R Z6784 u16 16),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u108 Z3116 108),(R Z7550 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4692,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1391,Z5737,Z1391,Z1391⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6887,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3385⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5114 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R Z6130 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),Z7100,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,Z5430,Z983,Z983⟩,⟨Z1949,Z6713,Z1949,Z1949⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7354 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4422 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5590 u96 96),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6804 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3231,Z7613,Z3231,Z3231⟩⟩,⟨⟨Z520,Z4812,Z520,Z520⟩,⟨Z1476,(R (R Z5782 u42 42) u106 106),Z1476,Z1476⟩,⟨(R u107 Z2428 107),Z6910,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3447⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z6226 u116 116),Z1754,Z1754⟩,⟨Z2651,(R Z7172 u116 116),Z2651,Z2651⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5466 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z7444 u16 16) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4475 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5637 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6824,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3263 u125 125),(R Z7732 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z575,(R (R Z4863 u42 42) u106 106),Z575,Z575⟩,⟨Z1555,(R Z5970 u16 16),Z1555,Z1555⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6990 u116 116),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3519⟩,⟨⟨(R u1 Z817 1),(R Z5182 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),(R Z6338 u16 16),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2675,(R Z7213 u116 116),Z2675,Z2675⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R Z5241 u96 96),Z909,Z909⟩,⟨(R u108 Z1855 108),Z6462,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2792 62),Z7262,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4318 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z5516 u96 96),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z6768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z7500,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4571 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5693,Z1372,Z1372⟩,⟨Z2330,(R Z6861 u116 116),Z2330,Z2330⟩,⟨Z3351,(R (R Z7766 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1602 u96 96),(R Z6062 u28 28),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2541 121),(R Z7073 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z5271 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1914 117),Z6602,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2862 117),(R Z7293 u16 16),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z298 u78 78),Z4374,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),Z5559,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),(R Z6788 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4754 u84 84),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5761 u42 42) u106 106),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2377 126),(R Z6891 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩,⟨⟨Z705,(R (R Z5120 u84 84) u96 96),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6150,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z7130 u28 28),Z2596,Z2596⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5438 u96 96),Z1044,Z1044⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z7404 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4432 u42 42) u96 96) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1199,(R (R (R Z5598 u42 42) u96 96) u106 106),Z1199,Z1199⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3235 u64 64),(R Z7632 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4818,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1485,Z5831,Z1485,Z1485⟩,⟨(R u107 Z2434 107),(R Z6933 u16 16),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3454⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R Z6254 u28 28),Z1761,Z1761⟩,⟨Z2657,Z7185,Z2657,Z2657⟩,Z3677⟩⟩,⟨⟨⟨Z159,(R (R (R Z4152 u42 42) u84 84) u106 106),Z159,Z159⟩,⟨Z1089,(R (R Z5472 u42 42) u106 106),Z1089,Z1089⟩,⟨(R u7 Z1987 7),Z6748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R (R Z7450 u16 16) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5646 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6832,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7738 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4877,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1560,(R Z5990 u28 28),Z1560,Z1560⟩,⟨Z2482,(R (R Z6999 u28 28) u116 116),Z2482,Z2482⟩,Z3528⟩,⟨⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨Z2682,Z7226,Z2682,Z2682⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5215,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z6378,Z1825,Z1825⟩,⟨(R u117 Z2757 117),Z7241,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z165,(R Z4182 u84 84),Z165,Z165⟩,⟨(R Z1100 u30 30),Z5488,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R (R Z7459 u16 16) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4512,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5657,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z6842 u28 28),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3319,(R Z7745 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z585 108),(R Z5059 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1574,Z6018,Z1574,Z1574⟩,⟨(R u108 Z2491 108),(R Z7051 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z5250,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z6526 u116 116),Z1871,Z1871⟩,⟨(R (R Z2849 u53 53) u56 56),Z7273,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z247,Z4327,Z247,Z247⟩,⟨(R Z1128 u118 118),Z5525,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2052,Z6774,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7515,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4647,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5709 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2344 u125 125),Z6871,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,Z7818,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5102 u84 84) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6090,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7079 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5301,Z971,Z971⟩,⟨Z1928,Z6630,Z1928,Z1928⟩,⟨Z2868,(R Z7298 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4384 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z5572,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6794,Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R Z7590 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R (R Z4774 u42 42) u106 106),Z493,Z493⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5768 u42 42) u106 106),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2404,Z6896,Z2404,Z2404⟩,Z3430⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6178,Z1724,Z1724⟩,⟨Z2613,Z7153,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,⟨(R u117 Z1058 117),Z5447,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z6732,Z1965,Z1965⟩,⟨(R u57 Z2946 57),(R (R Z7421 u16 16) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4462 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5611 u42 42) u96 96) u106 106),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2230 107),Z6813,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3255,(R Z7688 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z540,(R Z4830 u96 96),Z540,Z540⟩,⟨(R Z1497 u125 125),Z5855,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2440 107),(R Z6939 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3498⟩,⟨⟨(R Z806 u78 78),(R Z5170 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1768,(R Z6306 u16 16),Z1768,Z1768⟩,⟨(R Z2663 u116 116),(R (R Z7200 u16 16) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z875 26),Z5223,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1834,Z6398,Z1834,Z1834⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7247,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z4205,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1104,Z5502,Z1104,Z1104⟩,⟨(R u71 Z2012 71),Z6761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R Z7469 u16 16),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4557 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1360,(R (R Z5665 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2318,Z6848,Z2318,Z2318⟩,⟨Z3325,(R Z7749 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z589,(R Z5068 u84 84),Z589,Z589⟩,⟨Z1592,Z6031,Z1592,Z1592⟩,⟨(R u108 Z2498 108),Z7062,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5258 u42 42) u106 106),Z935,Z935⟩,⟨(R Z1897 u53 53),(R Z6546 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7280,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z285,Z4340,Z285,Z285⟩,⟨(R u7 Z1137 7),Z5535,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,(R Z6781 u16 16),Z2058,Z2058⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7529 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4668,Z436,Z436⟩,⟨Z1388,(R (R Z5715 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2348,Z6884,Z2348,Z2348⟩,⟨Z3380,(R Z7832 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z651,(R Z5109 u84 84),Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z6110 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,(R Z7093 u116 116),Z2573,Z2573⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,Z5425,Z977,Z977⟩,⟨Z1940,(R Z6666 u116 116),Z1940,Z1940⟩,⟨(R u120 Z2924 120),Z7309,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4404,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5586,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4801,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5777 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),Z6903,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3443⟩,⟨⟨(R u71 Z739 71),(R Z5137 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z6210,Z1744,Z1744⟩,⟨Z2632,(R Z7161 u116 116),Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R Z5454 u42 42) u106 106),Z1070,Z1070⟩,⟨(R Z1974 u118 118),(R Z6738 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),(R (R Z7434 u16 16) u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4472,Z334,Z334⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5625 u96 96),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 Z2235 107),Z6820,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3259 u125 125),Z7713,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4860 u42 42) u106 106),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5954,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2451,(R Z6957 u116 116),Z2451,Z2451⟩,Z3505⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5176 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1790 u43 43),(R Z6322 u16 16),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2669,Z7208,Z2669,Z2669⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z884 26),Z5234,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1848,(R Z6442 u116 116),Z1848,Z1848⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7255 u28 28) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4232,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R (R Z5511 u42 42) u96 96) u106 106),Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z6765,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4564 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R (R Z5671 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2323,Z6856,Z2323,Z2323⟩,⟨Z3337,(R (R Z7757 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z593,(R (R Z5089 u84 84) u96 96),Z593,Z593⟩,⟨Z1598,Z6050,Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z7070 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z5267,Z942,Z942⟩,⟨(R u117 Z1903 117),Z6570,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2858 120),Z7286,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4364,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5546 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2068 120),(R Z6785 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3119 u116 116),Z7560,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4704,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1392,Z5738,Z1392,Z1392⟩,⟨(R u62 Z2362 62),Z6888,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3386⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5115 u84 84) u96 96),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1694 65),Z6134,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R Z7105 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5431 u96 96),Z986,Z986⟩,⟨Z1950,Z6714,Z1950,Z1950⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7359 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4424 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R Z5592 u96 96),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6805,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7616 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z522,(R Z4813 u96 96),Z522,Z522⟩,⟨Z1478,(R (R Z5788 u42 42) u106 106),Z1478,Z1478⟩,⟨Z2429,Z6911,Z2429,Z2429⟩,Z3449⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z6230,Z1757,Z1757⟩,⟨Z2652,(R Z7178 u28 28),Z2652,Z2652⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R Z5467 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R (R Z7445 u16 16) u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4482,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5638 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6826,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7733 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4866 u42 42) u106 106),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1557,Z5974,Z1557,Z1557⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6992 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3521⟩,⟨⟨(R u1 Z823 1),(R Z5185 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),(R (R Z6342 u16 16) u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2676,Z7216,Z2676,Z2676⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5245 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,Z6466,Z1857,Z1857⟩,⟨(R (R Z2795 u53 53) u56 56),Z7266,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4320 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5519 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2024,(R Z6769 u28 28),Z2024,Z2024⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7501,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4583 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5696,Z1373,Z1373⟩,⟨Z2332,Z6862,Z2332,Z2332⟩,⟨Z3352,(R (R Z7768 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z5096 u84 84),Z625,Z625⟩,⟨(R Z1603 u96 96),Z6066,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2542 121),(R Z7074 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5272 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,Z6610,Z1919,Z1919⟩,⟨(R u117 Z2863 117),(R Z7294 u16 16),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4376,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5560,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2073 120),(R Z6790 u16 16),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 Z3181 62),Z7581,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4756 u84 84),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5762 u42 42) u106 106),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2382 126),Z6892,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3424⟩,⟨⟨(R u7 Z716 7),(R (R Z5121 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6158,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7135 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R Z5441 u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1955,Z6719,Z1955,Z1955⟩,⟨(R u57 Z2940 57),(R (R Z7409 u16 16) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4440 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z5603 u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6809,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3242,(R Z7641 u116 116),Z3242,Z3242⟩⟩,⟨⟨(R u107 Z529 107),Z4821,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1487,Z5837,Z1487,Z1487⟩,⟨Z2435,(R Z6934 u16 16),Z2435,Z2435⟩,Z3456⟩,⟨⟨Z754,(R (R (R Z5156 u42 42) u84 84) u106 106),Z754,Z754⟩,⟨(R Z1762 u106 106),Z6262,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,(R Z7189 u16 16),Z2658,Z2658⟩,Z3689⟩⟩,⟨⟨⟨Z161,(R Z4167 u84 84),Z161,Z161⟩,⟨Z1092,Z5481,Z1092,Z1092⟩,⟨(R u7 Z1990 7),(R Z6749 u16 16),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4496,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R Z5652 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2285 108),(R Z6837 u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3302 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z580,Z4882,Z580,Z580⟩,⟨Z1562,Z5994,Z1562,Z1562⟩,⟨(R u108 Z2485 108),Z7016,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3531⟩,⟨⟨(R u65 Z847 65),(R Z5209 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z6362 u28 28),Z1819,Z1819⟩,⟨Z2686,Z7227,Z2686,Z2686⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6382,Z1828,Z1828⟩,⟨(R u117 Z2758 117),Z7242,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z166,(R Z4184 u84 84),Z166,Z166⟩,⟨(R Z1101 u30 30),Z5489,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z7461 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4515 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5658,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6843 u28 28),Z2295,Z2295⟩,⟨Z3321,(R (R Z7746 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z586,(R (R Z5060 u84 84) u96 96),Z586,Z586⟩,⟨Z1579,(R Z6022 u116 116),Z1579,Z1579⟩,⟨(R u108 Z2493 108),(R Z7053 u16 16),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5251,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z6534 u28 28),Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z7275,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4330 u42 42) u106 106),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1129,Z5530,Z1129,Z1129⟩,⟨(R Z2053 u56 56),Z6776,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5710 u42 42) u106 106),Z1384,Z1384⟩,⟨(R Z2345 u125 125),(R Z6876 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7820,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5105 u42 42) u84 84) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6094 u116 116),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7080 u16 16) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z5302,Z973,Z973⟩,⟨Z1931,Z6634,Z1931,Z1931⟩,⟨(R u120 Z2912 120),(R Z7300 u16 16),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4392,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z5576,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6795,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7591 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z499,Z4776,Z499,Z499⟩,⟨Z1447,(R (R Z5769 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2409,Z6898,Z2409,Z2409⟩,Z3433⟩,⟨⟨(R u7 Z725 7),(R Z5132 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z6194 u28 28),Z1735,Z1735⟩,⟨Z2619,Z7155,Z2619,Z2619⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1062 117),Z5449,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z6733 u16 16),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R (R Z7424 u16 16) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4464 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R (R Z5612 u42 42) u96 96) u106 106),Z1235,Z1235⟩,⟨(R u107 Z2232 107),Z6815,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3256,(R Z7690 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z546,(R Z4837 u96 96),Z546,Z546⟩,⟨(R Z1498 u125 125),Z5856,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2441,(R Z6940 u16 16),Z2441,Z2441⟩,Z3500⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5171 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1787 u43 43),(R (R Z6310 u16 16) u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2664 u116 116),(R Z7201 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z5224,Z877,Z877⟩,⟨Z1837,(R Z6410 u28 28),Z1837,Z1837⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7248 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z4208,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1105,Z5508,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6762 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R (R Z7472 u16 16) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,(R (R Z4559 u42 42) u106 106),Z386,Z386⟩,⟨(R Z1363 u28 28),(R (R Z5666 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,Z6850,Z2319,Z2319⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z590 108),(R Z5071 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1594,Z6034,Z1594,Z1594⟩,⟨Z2500,Z7063,Z2500,Z2500⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z5262,Z938,Z938⟩,⟨Z1899,(R Z6550 u28 28),Z1899,Z1899⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7281 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z286,Z4347,Z286,Z286⟩,⟨(R u7 Z1139 7),(R (R Z5543 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2059 120),(R Z6782 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7546,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4676,Z440,Z440⟩,⟨Z1389,(R (R Z5716 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z6885,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z657 14),(R Z5110 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1672 1),Z6114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z7096,Z2576,Z2576⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5426,Z980,Z980⟩,⟨Z1942,(R Z6682 u116 116),Z1942,Z1942⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7322 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4416,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5587 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6800,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7596 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4803 u42 42) u106 106),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1471 u30 30),(R (R Z5778 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2426 u43 43),Z6905,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3445⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,Z6214,Z1750,Z1750⟩,⟨Z2634,(R Z7165 u116 116),Z2634,Z2634⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4138 u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5459,Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z6740,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),(R Z7437 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4473 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5630 u96 96),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2241 107),Z6821,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3260 u125 125),(R Z7716 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4861 u42 42) u106 106),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨Z2454,(R Z6961 u28 28),Z2454,Z2454⟩,Z3506⟩,⟨⟨Z811,(R Z5178 u84 84),Z811,Z811⟩,⟨(R Z1791 u43 43),(R Z6326 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2670,Z7209,Z2670,Z2670⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R Z5235 u96 96),Z887,Z887⟩,⟨(R u108 Z1849 108),Z6446,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 Z2789 62),(R Z7256 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R Z5513 u96 96),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4567 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,Z5680,Z1369,Z1369⟩,⟨Z2325,Z6857,Z2325,Z2325⟩,⟨Z3339,(R (R Z7761 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z5090 u84 84),Z599,Z599⟩,⟨(R Z1600 u96 96),Z6054,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2535 121),(R Z7071 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5269 u42 42) u106 106),Z943,Z943⟩,⟨(R u117 Z1905 117),Z6574,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2859 120),Z7291,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4368,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1146 7),(R (R Z5549 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),(R Z6786 u16 16),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7566 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4708,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1393,Z5742,Z1393,Z1393⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6889,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3388⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R (R Z5117 u42 42) u84 84) u96 96) u106 106),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1695 65),Z6138,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),(R Z7126 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3979 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R (R Z5433 u42 42) u96 96) u106 106),Z989,Z989⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z7360 u28 28) u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4430 u42 42) u96 96) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R Z5593 u96 96),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6806,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3233 u64 64),Z7617,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4814,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1481,Z5818,Z1481,Z1481⟩,⟨Z2430,Z6912,Z2430,Z2430⟩,Z3451⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u106 106),(R Z6234 u16 16),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2655,Z7179,Z2655,Z2655⟩,Z3670⟩⟩,⟨⟨⟨Z141,(R (R (R Z4150 u42 42) u84 84) u106 106),Z141,Z141⟩,⟨Z1083,(R (R Z5468 u42 42) u106 106),Z1083,Z1083⟩,⟨(R u7 Z1984 7),Z6745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R (R Z7446 u16 16) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4484,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5642 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7734 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z577,(R (R Z4867 u42 42) u106 106),Z577,Z577⟩,⟨Z1558,Z5978,Z1558,Z1558⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6994 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3524⟩,⟨⟨(R u65 Z840 65),(R Z5186 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R Z6346 u16 16),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2680,(R Z7217 u28 28),Z2680,Z2680⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5246 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),Z6474,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2825,Z7267,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4321,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),Z5521,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,Z6770,Z2030,Z2030⟩,⟨(R u121 Z3057 121),(R Z7510 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4587 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5697,Z1375,Z1375⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨Z638,(R Z5097 u84 84),Z638,Z638⟩,⟨(R Z1604 u96 96),Z6070,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7075 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z5275 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z6618,Z1924,Z1924⟩,⟨(R u117 Z2864 117),(R Z7295 u16 16),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4379,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5561,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2075 120),(R (R Z6791 u16 16) u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3191 62),(R Z7586 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4758 u42 42) u84 84) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5763 u42 42) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2388 126),Z6893,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩,⟨⟨(R u7 Z719 7),(R (R Z5122 u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z6162 u116 116),Z1706,Z1706⟩,⟨(R (R Z2608 u116 116) u118 118),Z7145,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4010 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),Z5443,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,Z6722,Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z7412 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4448 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5607 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6810,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3245,(R Z7645 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u107 Z532 107),Z4825,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1490,Z5838,Z1490,Z1490⟩,⟨Z2437,(R Z6935 u16 16),Z2437,Z2437⟩,Z3458⟩,⟨⟨Z791,(R Z5165 u84 84),Z791,Z791⟩,⟨(R Z1763 u106 106),(R Z6294 u16 16),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,(R (R Z7192 u16 16) u28 28),Z2659,Z2659⟩,Z3690⟩⟩,⟨⟨⟨Z162,(R Z4168 u84 84),Z162,Z162⟩,⟨Z1095,Z5482,Z1095,Z1095⟩,⟨(R u7 Z1992 7),Z6751,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7452 u16 16) u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4506,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u26 Z1296 26),(R (R Z5653 u42 42) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2286 108),(R Z6839 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7741 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4889,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1563,Z5998,Z1563,Z1563⟩,⟨(R u108 Z2487 108),Z7037,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3545⟩,⟨⟨(R u65 Z849 65),Z5210,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z6366,Z1821,Z1821⟩,⟨(R Z2687 u56 56),Z7231,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5221,Z864,Z864⟩,⟨Z1830,Z6390,Z1830,Z1830⟩,⟨(R u117 Z2761 117),Z7243,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4188 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1102 u30 30),Z5494,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),Z6758,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R (R Z7466 u16 16) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4516 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z5662,Z1341,Z1341⟩,⟨Z2310,(R Z6845 u28 28),Z2310,Z2310⟩,⟨Z3322,(R Z7747 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z587 108),(R Z5062 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1590,Z6026,Z1590,Z1590⟩,⟨Z2495,Z7059,Z2495,Z2495⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨(R Z1894 u53 53),(R Z6538 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7277,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4331 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1132 7),Z5531,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),(R Z6779 u16 16),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7520 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R (R Z5711 u42 42) u106 106),Z1385,Z1385⟩,⟨(R Z2346 u125 125),(R Z6881 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7825 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u78 78),(R Z5107 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6102,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5419,Z974,Z974⟩,⟨Z1934,(R Z6646 u116 116),Z1934,Z1934⟩,⟨(R u120 Z2913 120),(R Z7301 u16 16),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4399,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z5579,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7592 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z514,Z4799,Z514,Z514⟩,⟨Z1461,(R (R Z5772 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2411,(R Z6899 u116 116),Z2411,Z2411⟩,Z3434⟩,⟨⟨(R u71 Z733 71),(R Z5133 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,Z6198,Z1739,Z1739⟩,⟨Z2620,(R Z7156 u116 116),Z2620,Z2620⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),Z5452,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u118 118),Z6735,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7427 u16 16),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4466 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5615 u42 42) u96 96) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2233 107),(R Z6816 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3257,(R (R Z7695 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z548,(R (R Z4839 u42 42) u106 106),Z548,Z548⟩,⟨(R Z1499 u125 125),(R Z5915 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2444 107),(R (R Z6944 u16 16) u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3501⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5172 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1788,(R Z6314 u16 16),Z1788,Z1788⟩,⟨Z2665,Z7203,Z2665,Z2665⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R (R Z5225 u42 42) u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1845,Z6422,Z1845,Z1845⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7252 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4213 u42 42) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1107,(R Z5509 u96 96),Z1107,Z1107⟩,⟨(R u71 Z2016 71),Z6763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z7473 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R Z4560 u42 42) u106 106),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R Z5667 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,Z6851,Z2320,Z2320⟩,⟨Z3328,(R (R Z7752 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z591 108),(R Z5072 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1595,(R Z6042 u16 16),Z1595,Z1595⟩,⟨Z2504,(R Z7068 u16 16),Z2504,Z2504⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z5263,Z940,Z940⟩,⟨(R u117 Z1900 117),(R Z6558 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2856 120),Z7282,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z289,Z4348,Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5544 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2062 120),(R (R Z6783 u16 16) u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u108 Z3107 108),Z7547,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u14 Z441 14),Z4688,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1390,Z5725,Z1390,Z1390⟩,⟨(R u62 Z2356 62),(R Z6886 u16 16),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7848 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z661 14),(R Z5113 u84 84),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z7097 u28 28),Z2579,Z2579⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,Z5429,Z982,Z982⟩,⟨Z1943,(R Z6710 u116 116),Z1943,Z1943⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7353 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4420,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R (R (R Z5588 u42 42) u96 96) u106 106),Z1177,Z1177⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6803,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3211,(R Z7603 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z519 u43 43),Z4805,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5781 u42 42) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2427 u43 43),Z6906,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3446⟩,⟨⟨(R u71 Z742 71),(R Z5142 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z6222,Z1751,Z1751⟩,⟨Z2635,(R Z7170 u116 116),Z2635,Z2635⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4140 u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R (R Z5465 u42 42) u106 106),Z1077,Z1077⟩,⟨(R Z1976 u118 118),Z6741,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z7442 u16 16) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4474 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5636 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6823,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3261 u125 125),Z7717,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z573,(R (R Z4862 u42 42) u106 106),Z573,Z573⟩,⟨Z1554,Z5962,Z1554,Z1554⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6980 u116 116),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3517⟩,⟨⟨(R u1 Z814 1),(R Z5181 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z6330 u16 16),Z1797,Z1797⟩,⟨Z2674,Z7210,Z2674,Z2674⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R (R Z5237 u42 42) u96 96) u106 106),Z897,Z897⟩,⟨(R u108 Z1853 108),(R Z6454 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2790 62),Z7260,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4316,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5515 u96 96),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6767,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7499 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4570 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5692,Z1370,Z1370⟩,⟨Z2326,Z6858,Z2326,Z2326⟩,⟨Z3341,(R Z7762 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z602 14),(R Z5091 u84 84),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1601 u96 96),Z6058,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7072 u16 16) u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3579⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z961,(R (R Z5270 u42 42) u106 106),Z961,Z961⟩,⟨(R u117 Z1911 117),(R Z6594 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2860 120),(R Z7292 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z296,(R Z4372 u96 96),Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5550 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z6787 u16 16),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4732,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1430,Z5746,Z1430,Z1430⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6890,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3390⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5119 u84 84) u96 96),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z6146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R Z7128 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5437 u96 96),Z1023,Z1023⟩,⟨Z1952,(R Z6716 u16 16),Z1952,Z1952⟩,⟨(R u57 Z2938 57),Z7367,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4431 u42 42) u96 96) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R Z5597 u96 96),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6807,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3234 u64 64),Z7626,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4816 u42 42) u106 106),Z525,Z525⟩,⟨Z1484,Z5821,Z1484,Z1484⟩,⟨(R u107 Z2433 107),(R Z6932 u16 16),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3452⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u106 106),Z6238,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2656,Z7183,Z2656,Z2656⟩,Z3675⟩⟩,⟨⟨⟨Z158,(R (R (R Z4151 u42 42) u84 84) u106 106),Z158,Z158⟩,⟨Z1088,(R (R Z5471 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z6746 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R (R Z7448 u16 16) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4490,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R Z5645 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6830,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3293 126),(R Z7736 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z578,Z4876,Z578,Z578⟩,⟨Z1559,Z5982,Z1559,Z1559⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6996 u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3525⟩,⟨⟨(R u65 Z843 65),(R Z5192 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6350,Z1814,Z1814⟩,⟨Z2681,Z7222,Z2681,Z2681⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5247,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1862 108),(R Z6494 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2842,Z7271,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5522 u42 42) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,Z6771,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7512 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨Z2339,(R Z6867 u116 116),Z2339,Z2339⟩,⟨Z3355,(R Z7801 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z641,(R Z5100 u84 84),Z641,Z641⟩,⟨Z1605,Z6074,Z1605,Z1605⟩,⟨(R u121 Z2547 121),(R Z7076 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z5276 u42 42) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,(R Z6622 u116 116),Z1925,Z1925⟩,⟨(R u117 Z2865 117),(R Z7296 u16 16),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4382 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5567,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),(R Z6792 u16 16),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7588 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4760 u84 84),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5766 u42 42) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6894,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3427⟩,⟨⟨(R u7 Z720 7),(R (R Z5125 u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6166,Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z7147,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4011 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R (R Z5444 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z6725,Z1961,Z1961⟩,⟨(R u57 Z2942 57),(R (R Z7413 u16 16) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4450 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5609 u42 42) u96 96) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6811,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3246,(R (R Z7650 u28 28) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u107 Z535 107),(R Z4827 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1495 u125 125),Z5846,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2438 107),(R (R Z6936 u16 16) u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3489⟩,⟨⟨Z802,(R Z5166 u84 84),Z802,Z802⟩,⟨(R Z1764 u106 106),(R Z6298 u16 16),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2660 u116 116),(R Z7195 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨Z163,(R Z4170 u84 84),Z163,Z163⟩,⟨(R Z1097 u30 30),Z5483,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),Z6752,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7454 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4508,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5655,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),(R Z6840 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3317,(R Z7742 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z582 108),Z4903,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1566,Z6002,Z1566,Z1566⟩,⟨Z2488,(R Z7043 u28 28),Z2488,Z2488⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R (R Z5212 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z6370,Z1822,Z1822⟩,⟨(R Z2689 u56 56),Z7232,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32248 ok32248)
