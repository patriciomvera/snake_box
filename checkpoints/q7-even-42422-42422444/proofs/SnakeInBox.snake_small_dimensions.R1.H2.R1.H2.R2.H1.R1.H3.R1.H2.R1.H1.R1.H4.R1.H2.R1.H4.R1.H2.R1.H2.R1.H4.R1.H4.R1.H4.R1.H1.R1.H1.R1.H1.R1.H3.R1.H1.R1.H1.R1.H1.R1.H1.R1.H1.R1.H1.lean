import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38697 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138712) (lf 101165405372442) (lf 90117)) (node (lf 125355869642884) (lf 131948911951912) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062970472097415308) (lf 1080969471202246720) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107185) (lf 138000521297968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000833945388945089052676) (lf 7114014731) (lf 891803991993270310) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1008900880973856812) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 8855419056655101018196) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 101165136265224) (lf 2056413) (lf 2056413))) (node (node (lf 46731190542357) (lf 139646432919576) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 1116998268757737524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364451359) (lf 1130485979237498892) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293473) (lf 666609717644263436) (lf 3293473) (lf 3293473))) (node (node (lf 2214830101) (lf 85769020932124) (lf 2214830101) (lf 2214830101)) (node (lf 117111747289283) (lf 981890277923356730) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1130514567479771162) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 747678908312502292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 112155286634507) (lf 12348882976) (lf 1204359)) (node (lf 126456052375686) (lf 136347495383080) (lf 126456052375686) (lf 126456052375686)) (node (lf 62128917192783) (lf 126458065109076) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 138001460740158) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 981902375571374166) (lf 909834889216999492) (lf 385041)) (node (lf 91882494649641645491191824) (lf 1144008871808286764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 9372026971011221946454) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 747687700647411720) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044749778962) (lf 963882476215304216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 69823216705591) (lf 1008922871206674484) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843416) (lf 1130514566540247052) (lf 1843416) (lf 1843416)) (node (lf 3260721) (lf 882806691430170636) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 1144000075715264540) (lf 4228112411) (lf 4228112411)) (node (lf 1468229558850871362) (lf 1035940071326974010) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1630363545429098538) (lf 138002265882656) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424613) (lf 7453376399873705295892) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 3892740107) (lf 8781397866791225835556) (lf 2483134469)) (node (lf 58827831861283) (lf 16643981352) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 131956025983066) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 138002266128458) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 10469212184) (lf 972885278631592004) (lf 1695903)) (node (lf 3557072917) (lf 8043744281021662281772) (lf 3557072917) (lf 3557072917)) (node (lf 136354006221012) (lf 9150621013826612281444) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293449) (lf 101166478606344) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346057) (lf 1026943867054456856) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 139646433312820) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 1103489670777962516) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3547567) (lf 675621313334919188) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 9150503880653881835548) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979639883) (lf 1035947767908483130) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897103) (lf 137999715794980) (lf 62129856897103) (lf 62129856897103)) (node (lf 3309935) (lf 101165136347158) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740061028098951421956) (lf 100059450884107) (lf 7231889380094826070054) (lf 9740061028098951421956)) (node (lf 97318390292621) (lf 1117019159478976552) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 139653412798566) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 693635708220506120) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 100059182432280) (lf 1071975465952723032) (lf 1543675923)) (node (lf 135801968320663) (lf 105557411708980) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 137999849668616) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 130849266532360) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1116978477548240924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 117659958689846) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1130512368188047382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 81369229426708) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 9372026939125384740892) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 112163071557696) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058063) (lf 1130500274902138922) (lf 132507192058063) (lf 132507192058063)) (node (lf 3449251) (lf 1071957876451164182) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 85765396856843) (lf 747687700647411744) (lf 155659)) (node (lf 56628003282983) (lf 981884780365135912) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 117661435084876) (lf 6376005711) (lf 6376005711)) (node (lf 16175169712) (lf 138001998348358) (lf 16175169712) (lf 16175169712))) (node (node (lf 112710479126669) (lf 1144019866924613643) (lf 972868785286086694) (lf 112710479126669)) (node (lf 7449468967) (lf 819749694074175532) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 9372026969911710318676) (lf 135804250415303) (lf 135804250415303)) (node (lf 137455329968348) (lf 972859988789870600) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117108525670547) (lf 1144019866924613656) (lf 117108525670547) (lf 117108525670547)) (node (lf 483357) (lf 14630469684) (lf 483357) (lf 483357)) (node (lf 105785658228184424395685918) (lf 1103472078054785036) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211559) (lf 675616916899020812) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 13690830906) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 1130534358689366042) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 765693307493105684) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 94561490010123) (lf 6979977248) (lf 1335435)) (node (lf 57727112241189) (lf 981890277923356712) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298487312) (lf 139652204838996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 134703328395332) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 1035947770123173978) (lf 108864000032838) (lf 385055)) (node (lf 132504104607917) (lf 9371810775139363586092) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 8855446081551400173658) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293443) (lf 972867685371379720) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 116555346771992) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608856825886) (lf 1144030862041055284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 137998105296908) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 101164465848332) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 112160655638556) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 1008922871206674490) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177933) (lf 16845094944) (lf 16175177933) (lf 16175177933)) (node (lf 3408231) (lf 909808495569223700) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630814725) (lf 425995) (lf 882806693040783396) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1035947767908483112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 15033253984) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 138004682096720) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1144000075715018776) (lf 108858631127110) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 981879283881033772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 9372026979807314968678) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 108863999754248) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233353) (lf 139646433312792) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389105) (lf 954863182198292534) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681093) (lf 134700107169812) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162439) (lf 6051225691885624573972) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 8486457122796149047324) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1035951066443415610) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 1130496976098770982) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441009) (lf 82470351667222) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 1105978) (lf 855785095410728998) (lf 1138699)) (node (lf 130304007577765) (lf 139646433312808) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 136355548954736) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264484952) (lf 792714901499052040) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10134659219) (lf 7113965592) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 117653516009524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 16845832200) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 6051198665889813790732) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 7822194192156302082076) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 126456051843126) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 137998776385558) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260753) (lf 7231862348601457147924) (lf 3260753) (lf 3260753))) (node (node (lf 29140078370853) (lf 11543085096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 123158187999296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235982) (lf 1130512369530224682) (lf 131957436235982) (lf 131957436235982)) (node (lf 3219847) (lf 82470352060438) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 85771235573788) (lf 792724797103849504) (lf 548883)) (node (lf 10847144907794660253730) (lf 112155286781992) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7449731147) (lf 13691076684) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 134704671424600) (lf 811091) (lf 811091))) (node (node (lf 112711552835717) (lf 15033171979) (lf 101166479114282) (lf 112711552835717)) (node (lf 62126769446959) (lf 11543199788) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108004270019068102) (lf 981902373625217110) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1720444884563640382) (lf 91262015504392) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558702747794) (lf 14630469656) (lf 116558702747794) (lf 116558702747794)) (node (lf 434221) (lf 868404) (lf 434221) (lf 434221)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247))) (node (node (lf 990878240020267148) (lf 10469457948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 15033172026) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227497) (lf 138000118136864) (lf 62129454227497) (lf 62129454227497)) (node (lf 3318163) (lf 101165002522644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 130849266532384) (lf 1597603)) (node (lf 26940786647049) (lf 1144019866924613672) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 14362165334) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1130534361507938372) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 1144034161180262490) (lf 118759604600920) (lf 1187979)) (node (lf 131954281685164) (lf 126455380754476) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769369) (lf 8855473103149164445786) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 792724797103849480) (lf 3449251) (lf 3449251))) (node (node (lf 963870385950048390) (lf 981902372551442456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200686117047) (lf 1144031961552699444) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 972854492306014220) (lf 3408183) (lf 3408183))) (node (node (lf 104464276209814) (lf 126454307012636) (lf 104464276209814) (lf 104464276209814)) (node (lf 1035941177349128326) (lf 1144030862041055290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 1130496975964553252) (lf 15906480301) (lf 15906480301)) (node (lf 3342697) (lf 972858889681436692) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 116553870114827) (lf 891802893152731172) (lf 11074183301)) (node (lf 1417261) (lf 1144034160575987752) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 126459138850916) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 138004682096734) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 105557411561496) (lf 111057654382666) (lf 3288473609)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 9372063014101892137072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 104459913379848) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 85765396955164) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953567408) (lf 100062672142390) (lf 12953567408) (lf 12953567408)) (node (lf 1099008066820260004) (lf 1130488178931875862) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 693635713455046676) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 1080989262411497530) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324271) (lf 1130507971215212582) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391859) (lf 738672809240461334) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 117653516009483) (lf 101166210482214) (lf 614411)) (node (lf 1062946280693907620) (lf 819749693805723692) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002017000365523092) (lf 8043744298613848326220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775325369) (lf 81369229328392) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 475160) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 126450682773556) (lf 136352328261814) (lf 136352328261814)) (node (lf 8265136760400524181660) (lf 138002265882632) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 828743704692031500) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 85765799706652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1130493676758532122) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 738671709057744916) (lf 3391829) (lf 3391829))) (node (node (lf 88253503491431971867082756) (lf 94565113888808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886871693) (lf 131954281152576) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 138000118644778) (lf 1974385) (lf 1974385)) (node (lf 3408255) (lf 738675003700281370) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 94567060045864) (lf 96764002959392) (lf 1204357)) (node (lf 127005875298467) (lf 125351036928040) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 117661971955796) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1130511271360757822) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 981896878281670732) (lf 96764003221552) (lf 7527046280383705464964)) (node (lf 35737416572945) (lf 1008900880973905964) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108004270018969750) (lf 9371954913417183887446) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204511772862) (lf 111055640723464) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1237015) (lf 868376) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 954875276826345524) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 1130507969470382092) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 909804095509102604) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 1008892084880883740) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 16107044922) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13282196226605860028456) (lf 138001460477984) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490145) (lf 7453340371076686266388) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 94565113888779) (lf 747687703466000420) (lf 1409359877)) (node (lf 1400875) (lf 15301640232) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 123159932829786) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 138001997692998) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 1144040757645852683) (lf 882809987549134910) (lf 1302667)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 9372026973210245202010) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 91265773649928) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1008926169741606936) (lf 13745439023113) (lf 13745439023113)) (node (lf 139650863194294) (lf 1026943867054456884) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876069) (lf 1130496974890811412) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 6124994653782087483412) (lf 3244351) (lf 3244351))) (node (node (lf 53328528777241) (lf 139648446742556) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 117654858416186) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 1130507971080994852) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457387) (lf 693636812295585814) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 126450682724363) (lf 972867686445547556) (lf 1368199)) (node (lf 24741897609229) (lf 1117018059967332392) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 139653278580836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 76967961526280) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 94561490010136) (lf 118754235842640) (lf 5436219409)) (node (lf 135802102669479) (lf 1026920777309929524) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 137999044263944) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 6979977224) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 954848888546983964) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130496975025029142) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 101165002129428) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 8855473069064303984668) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 1117019159478976570) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 110620845065368920025317422) (lf 137999850012710) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3252619) (lf 828755799991205910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1663115) (lf 123154631229498) (lf 1071957877524906022) (lf 1663115)) (node (lf 3288719403) (lf 918828887084269612) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 981896876067078220) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905573990584) (lf 82465519747080) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161240211) (lf 123151745237016) (lf 14161240211) (lf 14161240211)) (node (lf 3959840795) (lf 139646432919604) (lf 3959840795) (lf 3959840795)) (node (lf 69825498701911) (lf 16845176840) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785))) (node (node (lf 2214830107) (lf 954848888547082268) (lf 2214830107) (lf 2214830107)) (node (lf 55530505150469) (lf 9371981917422762115126) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720846502) (lf 138001058578458) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 828753600833699860) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642914) (lf 426024) (lf 125355869642914) (lf 125355869642914)) (node (lf 990904631520952460) (lf 981890278997311552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454063665) (lf 1130512369932877872) (lf 62129454063665) (lf 62129454063665)) (node (lf 85763786211339) (lf 7969732114849716273178) (lf 85763786211339) (lf 85763786211339)))))) (node (node (node (node (node (lf 155653) (lf 119852807421963) (lf 855768597904474138) (lf 155653)) (node (lf 1368103) (lf 139646432870440) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1144019866924957760) (lf 1695823) (lf 1695823)) (node (lf 16175186156) (lf 1130534360165761072) (lf 16175186156) (lf 16175186156))) (node (node (lf 81000834017446539126980612) (lf 131948912001035) (lf 909818391173873702) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1035922479140732972) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 8412724220483030745172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 891795194289242120) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 12885426200) (lf 46732801155093) (lf 46732801155093)) (node (lf 532539) (lf 13690830900) (lf 532539) (lf 532539)) (node (lf 69825364418639) (lf 1130488178260787212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 8781316788803793485836) (lf 3178789) (lf 3178789))) (node (node (lf 1946329101) (lf 1080949679992504348) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311491) (lf 105560230330426) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 137999044706330) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391835) (lf 747678908983590932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 119856096297000) (lf 130854232637472) (lf 1335431)) (node (lf 1035927981061849222) (lf 139646432919592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 14227947604) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 138001460822078) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 1008923970718318603) (lf 107764488208452) (lf 647185)) (node (lf 91882494649641645491159056) (lf 105564659515436) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603545) (lf 8412724223781565628506) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 792723697592205320) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291973655) (lf 1117004865827602456) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 69823216705583) (lf 1026937269984591924) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101296856) (lf 134699570298892) (lf 15101296856) (lf 15101296856)) (node (lf 3309873) (lf 909828289194442764) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 1468229559387742274) (lf 112157300195386) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1630363545428901930) (lf 16442327072) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457381) (lf 891794097059708948) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 9328607284) (lf 828759099465662500) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 981896874993221672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 136354072559706) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495))) (node (node (lf 927828394321723526) (lf 1026906483658555416) (lf 1071964470836527172) (lf 927828394321723526)) (node (lf 1387137825643986964) (lf 8265105209906579554348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007638) (lf 9150666049822886068324) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326217) (lf 101166881308680) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 123152416636952) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592305) (lf 1144046255204073524) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339044) (lf 1130511268542185492) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195205) (lf 7969669061156398088212) (lf 3195205) (lf 3195205))) (node (node (lf 87046200935750735069642768) (lf 7896161312436369653788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979607107) (lf 119853881704506) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856897071) (lf 137999715909668) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342703) (lf 891795194289324054) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188963496839159812) (lf 864791188308672523) (lf 828759099599880230) (lf 1188963496839159812)) (node (lf 95119232770189) (lf 1144040757645852712) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 16107044970) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 81366008102920) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 426008) (lf 130849266532446) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 475188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 138000118136840) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 5534689831825006821388) (lf 3211543) (lf 3211543))) (node (node (lf 87421711769747) (lf 774704901304713244) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 119858981978166) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130514567211335702) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 972858889278324756) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 94561490010152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 138001058709546) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473785) (lf 855766398881218582) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 85771235524636) (lf 101166075904032) (lf 286731)) (node (lf 56628540153895) (lf 1144014369366392872) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 119860458373196) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 138002266783818) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 13691347020) (lf 91266445197350) (lf 112711552868493)) (node (lf 7449600047) (lf 100067101294636) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 8265123247394833252438) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 82470351585288) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670533) (lf 13690830872) (lf 117108525670533) (lf 117108525670533)) (node (lf 532533) (lf 15033172020) (lf 532533) (lf 532533)) (node (lf 105785658223678075989245982) (lf 1130493675819008012) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 6051225687487578062860) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 7822239228152575868956) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311429) (lf 14227767354) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 134701180551200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162463) (lf 7969786154746709934100) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597579) (lf 94567328546860) (lf 118753564753952) (lf 1597579)) (node (lf 26940786663433) (lf 1026926274868150312) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771728) (lf 119861129461846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056419) (lf 138001863278660) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 119856096428122) (lf 111063023091786) (lf 647199)) (node (lf 132503030833297) (lf 116559775957036) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 9371954915616207143002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 90166262005768) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 1080980466318344216) (lf 118209782210711) (lf 118209782210711)) (node (lf 96114251527134608588390430) (lf 981902372551442484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 134699570495500) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 891789699013197836) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 1035944469373550650) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 16845176864) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 8781559987581718446100) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 1138740) (lf 101166076461092) (lf 10000375941)) (node (lf 11544125578) (lf 119853881704488) (lf 11544125578) (lf 11544125578)) (node (lf 14698569923) (lf 131956428636256) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 138003205570648) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 94560953106456) (lf 972886378143219782) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 9371972904725949218860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 9372063008604333998182) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 118759604551688) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 1117024657037197336) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 981884780365168694) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909316706469) (lf 137998642053140) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 6125012668180596998164) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 954848890023739420) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 123152416636986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 1130500274633703462) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457393) (lf 828752501456273430) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 1138746) (lf 882806693175001126) (lf 106507)) (node (lf 130304007577741) (lf 1117024657037197352) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 139654083887216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161192) (lf 101165002031112) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 136347495333912) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 119852807700532) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 138001460477960) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 6124985642184786214924) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 12214681654) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 137998776467478) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293521) (lf 7305649324896429572116) (lf 3293521) (lf 3293521))) (node (node (lf 55528357437477) (lf 963864884028997672) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920055308) (lf 125357211287616) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 139654084813006) (lf 1130514568553513002) (lf 139654084813006) (lf 139654084813006)) (node (lf 3416479) (lf 972859989193064470) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 101166210138144) (lf 548899)) (node (lf 10847144912192706764834) (lf 116553870164008) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6375989319) (lf 131955086458956) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 16845832286) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 15033524320) (lf 93465468338218) (lf 112711552966797)) (node (lf 35737416605737) (lf 918828887084318764) (lf 35737416605737) (lf 35737416605737)) (node (lf 972895731106496662) (lf 9371927891819419615318) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884563509310) (lf 96760244731912) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 116558232961156) (lf 15033171992) (lf 116558232961156) (lf 116558232961156)) (node (lf 434205) (lf 16107044916) (lf 434205) (lf 434205)) (node (lf 53332287299617) (lf 1130500272888872972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 738667307118886924) (lf 3195179) (lf 3195179))) (node (node (lf 120956816359564) (lf 918820090991296540) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026932878448541828) (lf 15301640250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 138000520839200) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342687) (lf 972878684514615316) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 918828887084204043) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 14227767336) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704933443) (lf 131955757547606) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 1130514570432561222) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 1144034161448697946) (lf 118759604682840) (lf 1187975)) (node (lf 131953275011216) (lf 11543593004) (lf 131953275011216) (lf 131953275011216)) (node (lf 123709622509781) (lf 9371981937213971415130) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 101166210138120) (lf 3482023) (lf 3482023))) (node (node (lf 963870386419851398) (lf 1008923970718318616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140200686117023) (lf 1080983764853276724) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 137998641659924) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 76972794036236) (lf 3424567) (lf 3424567))) (node (node (lf 53328528793629) (lf 10469851164) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035945575395639430) (lf 981902372551442490) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080994217999302828) (lf 1130500274499485732) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3359083) (lf 972858890352525332) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 119852807651339) (lf 909817291662245924) (lf 13221666949)) (node (lf 26941055131685) (lf 1117015860944044072) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 15301689444) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800375) (lf 138004682096744) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 327704) (lf 972888577166475338) (lf 5435957257)) (node (lf 105015777091751) (lf 954863182198259764) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820241098) (lf 137998104625160) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211535) (lf 909835981346619400) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 85765799608348) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953518256) (lf 1080963973643714614) (lf 12953518256) (lf 12953518256)) (node (lf 1099004218327990436) (lf 137998775877654) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 738671705165398036) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 9371927859933582409756) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 1144039658134208570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 1130511269750145062) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 828753600967917590) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 119852807700491) (lf 972878685722574886) (lf 1155211)) (node (lf 1062946280693907596) (lf 94561892728876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 8486466156383682871372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905708437720) (lf 972858889278226440) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013723795) (lf 112155286781976) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 7114014772) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 16844980232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7010429357724455305228) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 55530505150531) (lf 9371909859828724056118) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 1130494776270176282) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 738671709728833556) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 1144008871808172072) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 136352327729216) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 1130534359763107882) (lf 62129856913489) (lf 62129856913489)) (node (lf 3441023) (lf 747682203089240090) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 94560953106443) (lf 108863999754272) (lf 1335429)) (node (lf 100066766635142) (lf 126450682773544) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 119860995244116) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 1130512370872401982) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980976582794) (lf 1026932871938015243) (lf 1071953475720249392) (lf 7527046286980976582794)) (node (lf 62126769446953) (lf 1026915279751823404) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 9371972927815693402198) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204511707326) (lf 5368971272) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 47832447000599) (lf 16107044888) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956091) (lf 1008918473160097844) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101296856) (lf 1103489670241091596) (lf 15101296856) (lf 15101296856)) (node (lf 3178801) (lf 76972793528332) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 1026906483658801180) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 16643981370) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 134703328296992) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 855765300040679444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 1080958476085461003) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 58827026571307) (lf 15435874344) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107586579) (lf 125358956118106) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 139646433312779) (lf 104460584615998) (lf 1695883)) (node (lf 12282388643) (lf 9371864818334892130348) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 9371972933313251541088) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211529) (lf 91266444738568) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 119853881704472) (lf 48929945346069) (lf 48929945346069)) (node (lf 139650863194270) (lf 1144039658134208564) (lf 139650863194270) (lf 139650863194270)) (node (lf 57731139264581) (lf 1130500273425743892) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277119) (lf 6493929535256949604372) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777233) (lf 7822338307344378200092) (lf 53328528777233) (lf 53328528777233)) (node (lf 50032947060803) (lf 1080981565829988410) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 1130512369127571492) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506539) (lf 738672804677025814) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1630343) (lf 9329000500) (lf 90166933569572) (lf 1630343)) (node (lf 26941055082509) (lf 1144039658134208552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 15435907174) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783975) (lf 101164465094664) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 94561892663320) (lf 6980091984) (lf 11879456909)) (node (lf 105015642841239) (lf 1035927976698888244) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 16441933832) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 118753564753928) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1008892084880736284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 864791191127326774) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 1130500273559961622) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260747) (lf 882786895388737556) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 9371981903129110954012) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 1144040757645852730) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110621361578709332567638062) (lf 137999850127398) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375481) (lf 972878684648833046) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155085) (lf 125351036928011) (lf 855775194974240806) (lf 1155085)) (node (lf 3288719399) (lf 954857684640104492) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 8855419052257054507084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 738672804676943880) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 7114014744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959775259) (lf 12885426228) (lf 3959775259) (lf 3959775259)) (node (lf 69825498701855) (lf 138004682096648) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 666609716033650700) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 1008892084880834588) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 1144014369366818870) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071983720075411622) (lf 1130507970409906202) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359063) (lf 7010510426915794632724) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 112155286732840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062962225558880396) (lf 9371927879724791709760) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662138960) (lf 1130514568956166192) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 9060024344) (lf 828753601236353050) (lf 9060024344) (lf 9060024344)))))) (node (node (node (node (node (lf 286725) (lf 85764591550475) (lf 882790196339834906) (lf 286725)) (node (lf 30239321546787) (lf 12214255656) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 9372026958916594040896) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 138001461477438) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000834017453136398098442) (lf 136347495383051) (lf 8781559997477323096102) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1080958476085526572) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748167) (lf 8855446078252865290324) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007261) (lf 909809593067159560) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 963875879145439256) (lf 46732801187861) (lf 46732801187861)) (node (lf 483381) (lf 14227767348) (lf 483381) (lf 483381)) (node (lf 105784551419033653416149022) (lf 134699569905676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 675616912067182604) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 1116978477548339228) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 1080969471201902650) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 137999044821018) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 8781397857995132813332) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 126450682626059) (lf 108858631045152) (lf 1597575)) (node (lf 26940786663461) (lf 12885426216) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292496) (lf 131955623329876) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 1130534361105285182) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 1035945568885194763) (lf 1071964475802632260) (lf 253963)) (node (lf 91882494649641645356941328) (lf 7896071249239915102252) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 66526963769431) (lf 8486511200076538052698) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 101166075904008) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965458) (lf 1026937269984591896) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 69823216705567) (lf 1035944469373550644) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 137998105182220) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 101164465651724) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 8043645193033766928412) (lf 4228112407) (lf 4228112407)) (node (lf 1468229559387799623) (lf 1144026463994478650) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1630361895557480490) (lf 16844980256) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506533) (lf 909808493958610964) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 105557411659787) (lf 7969786163542802956324) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1117004865827602472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 139652607492186) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 16845094992) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1035913683047514136) (lf 909835983359918150) (lf 1187857)) (node (lf 1499191) (lf 8486466138791496826924) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 1117019159479009382) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178765) (lf 972874282441244680) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 1144037459110920216) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362592289) (lf 12214288438) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 1130512368053829652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227973) (lf 675621314274443284) (lf 3227973) (lf 3227973))) (node (node (lf 87046201075363972919820304) (lf 8043735265026314502172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99739700883462732043010058) (lf 1080983764853276730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 137999715991588) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375473) (lf 82468741054486) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188972292932182020) (lf 1026920777309929483) (lf 7969786164642314584102) (lf 1188972292932182020)) (node (lf 130303739125925) (lf 131948912394280) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237781) (lf 16643981418) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 738671705165299720) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 125351036878872) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 112155286782004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 138000520839176) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 5682263784414951669772) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 774704901707366428) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 123157516910646) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 137998776270870) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 81370840039444) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 94561892663336) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 117660629778496) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 1130507971483648042) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506553) (lf 882787997316579350) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 819740903416971292) (lf 972867685371379744) (lf 548875)) (node (lf 56628540203047) (lf 105557411708968) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 123158993305676) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 16443179088) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 14227767307) (lf 1071947978162028582) (lf 95118293049477)) (node (lf 1450033) (lf 8412535047308448284716) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 8412697199984778100822) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 84664543035400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85771907383428) (lf 14227767320) (lf 85771907383428) (lf 85771907383428)) (node (lf 532525) (lf 15301640244) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 1103473177566429196) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 6125012663782550487052) (lf 3260711) (lf 3260711))) (node (node (lf 120956816408724) (lf 8486322014807327686684) (lf 120956816408724) (lf 120956816408724)) (node (lf 125908377182341) (lf 14362001466) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 137999715434528) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244383) (lf 792714905257377812) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335443) (lf 94561892663307) (lf 118754235842592) (lf 1335443)) (node (lf 57727649128487) (lf 105560230330408) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 1103500669115629636) (lf 2056403) (lf 2056403))) (node (node (lf 647215) (lf 1080983766665396314) (lf 111063023288394) (lf 647215)) (node (lf 132504104607889) (lf 119858310889516) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332377) (lf 9371972930014716657754) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 90166933094408) (lf 3326211) (lf 3326211))) (node (node (lf 819742003734659206) (lf 1117009263874179096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251522628260181950494) (lf 1035945568885194804) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 1130534357749841932) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 909804097522712588) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 116555346772026) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676941) (lf 138004682096672) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 972858889278717972) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 112155286732811) (lf 855774096133701668) (lf 11074117765)) (node (lf 94569476931722) (lf 1080983764853276712) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 1130534362850115672) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 3489988632) (lf 108858631241798) (lf 5435957261)) (node (lf 105015777091763) (lf 100059450884148) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275482) (lf 1117024657037197418) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 12348882952) (lf 3293453) (lf 3293453))) (node (node (lf 50029859676187) (lf 1144050653250650136) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115624272048) (lf 1008906378532044854) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497435301) (lf 137998642167828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227975) (lf 7305604288900155785236) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 9371900838335818137628) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1144037459110920250) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 134702523793446) (lf 61030076833839) (lf 61030076833839)) (node (lf 3482023) (lf 7969732112650693017622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 112155286781963) (lf 891813892429758502) (lf 221195)) (node (lf 130303739076749) (lf 1144046255204073512) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 139654620758136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 891794094777597960) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 139646432870424) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 123151745237044) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 138001863180296) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 6272559594774731063308) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 8412490002516081475612) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235375299) (lf 131953610063926) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 1130534358420930582) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 738671708118220820) (lf 3342673) (lf 3342673))) (node (node (lf 55528894308389) (lf 981879282806915112) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886871749) (lf 126456722931776) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788341966) (lf 138000118448170) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3359103) (lf 972859989864153110) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 9518817198302440800260) (lf 954848888546885643) (lf 972868784883023904) (lf 9518817198302440800260)) (node (lf 10847144912193109426215) (lf 119852807700520) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7449731143) (lf 136353133035596) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 16443179112) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 16107044875) (lf 101166881767472) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 954857684640153644) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004270019068054) (lf 8412724221582542372950) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204511772910) (lf 12348293128) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 954848892909928580) (lf 15301640216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 368669) (lf 16643981364) (lf 368669) (lf 368669)) (node (lf 1585320401457315920) (lf 134702523580428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 747674506507845644) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 954848888547131420) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 15435874362) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 16443179040) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 101165002719252) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 981879286095626284) (lf 828753601907441700) (lf 1089541)) (node (lf 57727112224777) (lf 14630469672) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933395) (lf 136353804124246) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 138001997496390) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 125351439925259) (lf 12348883038) (lf 1302673)) (node (lf 131954281685136) (lf 131952938975276) (lf 131954281685136) (lf 131954281685136)) (node (lf 136903762043093) (lf 1080983764853407834) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 91264834125832) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 117654858416152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200551833759) (lf 1117012562409111604) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 1130493676355878932) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 1071933684510949388) (lf 3391803) (lf 3391803))) (node (node (lf 53328528793625) (lf 131951865233436) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035945575865442438) (lf 1008923970718318650) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1957999) (lf 134702523777060) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 81370840547348) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 119856096297012) (lf 90166933454884) (lf 13221798021)) (node (lf 3288703019) (lf 1035953265466703912) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522516036) (lf 131956697071716) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130791) (lf 666609712007053320) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 7113867288) (lf 111057654497354) (lf 3288604689)) (node (lf 105015777091735) (lf 981884780365135924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241050) (lf 137998641561608) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244303) (lf 108858631045128) (lf 3244303) (lf 3244303))) (node (node (lf 50029859659795) (lf 10469310492) (lf 50029859659795) (lf 50029859659795)) (node (lf 1597507) (lf 1144014369366425654) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1130493676490096662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 747678904554356756) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 8412724189696705167388) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 126450951569466) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438291503) (lf 1130512369261789222) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473779) (lf 7969741119849947774998) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 119856096297018) (lf 101166210596902) (lf 1269899)) (node (lf 1062944631225090188) (lf 864785690750517292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 8265123241897275113548) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 81370168852488) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 116553870163992) (lf 14161207443) (lf 14161207443)) (node (lf 4228341803) (lf 131948912001076) (lf 4228341803) (lf 4228341803)) (node (lf 53332690034767) (lf 138003205521416) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 7231790286609372577804) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 10469408796) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 8265123229802647207990) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1130496975293464602) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 6272640663966070390804) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565637) (lf 3892740136) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 139650862661696) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 138001058758704) (lf 62129856913457) (lf 62129856913457)) (node (lf 3473791) (lf 891797393312579610) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 94567328481320) (lf 12348686368) (lf 1597573)) (node (lf 126455045701766) (lf 7114014760) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 123159530176596) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1130514569895690302) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 112157300195339) (lf 104465953439806) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 1035922479140782124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 1035945569153761366) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 118753161641992) (lf 3162371) (lf 3162371))) (node (node (lf 47832446984211) (lf 16643981336) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356211759) (lf 1080976068271767604) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101296856) (lf 1130511268005314572) (lf 15101296856) (lf 15101296856)) (node (lf 3211569) (lf 7969732107153134878732) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 85769020981276) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 17046683706) (lf 56630687883331) (lf 56630687883331)) (node (lf 58830516477995) (lf 138001863180320) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 7453367392674450538516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 1144008871808172043) (lf 747687704405524516) (lf 4630585349)) (node (lf 58827831877675) (lf 868392) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 126458467762266) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 138002265931850) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 774704900767711256) (lf 104460584730686) (lf 1302663)) (node (lf 12282388627) (lf 7896161321232462676012) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687700) (lf 1080987063388291168) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227913) (lf 1071947978161569800) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 1117012562409111576) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019871287656606) (lf 1080990361923141684) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 55531981545509) (lf 134702523645972) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 828744804740546580) (lf 3309887) (lf 3309887))) (node (node (lf 53328528744465) (lf 8486421093999130017820) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829040083011) (lf 1144031961552699450) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929839) (lf 1130514568150859812) (lf 62129856929839) (lf 62129856929839)) (node (lf 3162479) (lf 747680004065984534) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13745036271621) (lf 136347495333899) (lf 1071946878650482724) (lf 13745036271621)) (node (lf 11068262641749675245580) (lf 126450951569448) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307530437) (lf 131956831289446) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 909804095508938760) (lf 17114783959) (lf 17114783959))) (node (node (lf 11812348044) (lf 11543085080) (lf 130849266532432) (lf 11812348044)) (node (lf 100617327796375) (lf 100062672109620) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 16844587016) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 118754235842568) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 1026906483658653724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 112162400469046) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 138001058545686) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 891794094777696276) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 139646433312826) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 137999850209318) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408249) (lf 101165136855062) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 126452897726522) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 4228259887) (lf 963864884029063212) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 9371927886321861476428) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056411) (lf 747680004065902600) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 131948912001048) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 954868679756480564) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909938767) (lf 1103463281961631756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 7969660049559096819724) (lf 3244321) (lf 3244321))) (node (node (lf 1946378261) (lf 1026906483658752028) (lf 1946378261) (lf 1946378261)) (node (lf 11953940565910645915652) (lf 12885426234) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108012517094375590) (lf 1130511268944838682) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408215) (lf 7305658332095684329492) (lf 3408215) (lf 3408215))) (node (node (lf 125355399856260) (lf 123151745187880) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464460) (lf 1035933474525855808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792662138928) (lf 138000521101360) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 2684551179) (lf 101165405175834) (lf 2684551179) (lf 2684551179)))))) (node (node (node (node (node (lf 548869) (lf 774704900767711243) (lf 972862188216320026) (lf 548869)) (node (lf 30239724216359) (lf 918834384642424872) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 116561923440716) (lf 5436465223) (lf 5436465223)) (node (lf 16175186096) (lf 134703329247300) (lf 16175186096) (lf 16175186096))) (node (node (lf 95118293082253) (lf 139646432919563) (lf 91266445082662) (lf 95118293082253)) (node (lf 4228243495) (lf 1144008871808237612) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748119) (lf 9150593983432754987092) (lf 119311441748119) (lf 119311441748119)) (node (lf 1941725) (lf 82468740972552) (lf 1941725) (lf 1941725))) (node (node (lf 83417800140907063963435012) (lf 105560230330392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483373) (lf 14362001460) (lf 483373) (lf 483373)) (node (lf 105785658228184424664121374) (lf 137998104789004) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 828744804203675660) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 1144000075715215388) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377247941) (lf 1144019866924613690) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 137999044902938) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473755) (lf 7305676346494193844244) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 139646432772107) (lf 111057654333472) (lf 1204363)) (node (lf 22542605918217) (lf 963875879145439272) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226540220432) (lf 136353669906516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 1130512371275055172) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 1008926172627337306) (lf 909835988728627270) (lf 385035)) (node (lf 106114751766673) (lf 8043645201829859950636) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 1008926170412744794) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 90165322481672) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 1035944469373550616) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 116555346772020) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 134699570413580) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 972878683977744396) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511682) (lf 963886874261880890) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 138003205521440) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 909808494898135060) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 1105972) (lf 792723701350400036) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 1008926169741606952) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 126458870415456) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 16845176912) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 85769020735512) (lf 8781560015069509140550) (lf 1140957193)) (node (lf 34638307581975) (lf 9371909854331165917228) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 96764002959368) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 136347495776280) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356162593) (lf 918834384642457654) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727093284) (lf 1130514567077117972) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342661) (lf 675621314945531924) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972919787536) (lf 8412670146501176623132) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 1144034160575987770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 1130534359360454692) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408241) (lf 972859988789952534) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188972293469110281) (lf 105557411708939) (lf 792724800862027814) (lf 1188972293469110281)) (node (lf 97318390243469) (lf 136347495776296) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 17046683754) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 747678904554258440) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 126450682724376) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 116553870164020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 16443179016) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 666609712812425228) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 125356540198966) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1130522263792844822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 6125057704176870785044) (lf 3244369) (lf 3244369))) (node (node (lf 29139809902627) (lf 864785690750451752) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495239061920104460) (lf 119859653066816) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 139654084813030) (lf 1130511270018580522) (lf 139654084813030) (lf 139654084813030)) (node (lf 3187075) (lf 909809595080851478) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 85765799510027) (lf 90166933094432) (lf 286739)) (node (lf 10846928735012546469922) (lf 475176) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6375989323) (lf 126457528238156) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 16845832272) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 14228217940) (lf 1071947978162110502) (lf 112710479093893)) (node (lf 35737416622121) (lf 864785690750566444) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 8486484176279750525014) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 90162369658888) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954848892909928580) (lf 14362001432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532509) (lf 15435874356) (lf 532509) (lf 532509)) (node (lf 53332690018385) (lf 1130494775330652172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863))) (node (node (lf 120956816408716) (lf 864776894657544220) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026937276964839618) (lf 14630469690) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642341) (lf 137999849668640) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277151) (lf 891813891221798932) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 94567328596012) (lf 6980091936) (lf 1597587)) (node (lf 57727112241161) (lf 1080969471201902632) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 126458199326806) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 138001863393348) (lf 2056371) (lf 2056371))) (node (node (lf 9961593105864873607178) (lf 1117012563684425818) (lf 12348883024) (lf 9961593105864873607178)) (node (lf 105564995944592) (lf 125355869110316) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865689) (lf 1035947768177016922) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 1071946878649925640) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 1144030862041055256) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691372703) (lf 1080981565829988404) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 1130485979774369812) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 76972793921548) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 123155772080156) (lf 12819095703) (lf 12819095703)) (node (lf 963883583311200390) (lf 1080980466318344250) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676909) (lf 1130494776941264932) (lf 15906676909) (lf 15906676909)) (node (lf 3309929) (lf 81370840432660) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221601413) (lf 112159514787892) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 11476942986) (lf 1117012562409111592) (lf 11476942986) (lf 11476942986)) (node (lf 8043744303020015894674) (lf 139653010145376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 16845176926) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 3892641816) (lf 1071965570348073030) (lf 2214731785)) (node (lf 101717107957927) (lf 12214255668) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 1144050653250650218) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 130854232637448) (lf 3326221) (lf 3326221))) (node (node (lf 32437539397651) (lf 774704900767809564) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567416) (lf 1035927976698921014) (lf 12953567416) (lf 12953567416)) (node (lf 1099008066820260036) (lf 1130534358286712852) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 7453178241490100633620) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 8043744272225569259548) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 125351439925306) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 138001058676774) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359091) (lf 738672808569372694) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 116553870163979) (lf 909828290939273254) (lf 352267)) (node (lf 792728653582860428) (lf 1144050653250650152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 8855392030659290234956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307046488) (lf 909808493555515400) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161191059) (lf 954863182198259736) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 125351036928052) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 138001997414408) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 6493920523659648335884) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 819740897712701468) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 136351656640566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 137999044313114) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 7969732111551181389844) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 1035922479140667432) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 12885770304) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017630414) (lf 138000118562858) (lf 139654017630414) (lf 139654017630414)) (node (lf 3383707) (lf 82470352175126) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 91266444738592) (lf 1138821)) (node (lf 10847144912193109418018) (lf 123151745237032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449862223) (lf 139651667968076) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 138004682702958) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7526974222789667537028) (lf 17046683659) (lf 909823888060923952) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 981879282807029804) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 1008923971389489238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 108856349032456) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 116558702747780) (lf 15435874328) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564735) (lf 17046683700) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 138001058463756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 891789696731185164) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 981870486714007580) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 868410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044840) (lf 16845832224) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440993) (lf 7305766418486741418004) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 1026915279751708683) (lf 7453232293481722200100) (lf 872488965)) (node (lf 57727649128457) (lf 15033172008) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107619411) (lf 139652339056726) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 138001997611078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 1144039658134208523) (lf 130854232637544) (lf 1695889)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 1144034160576118874) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 972868784883023880) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 1144031961552699416) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550622) (lf 1144034160575987764) (lf 105565935550622) (lf 105565935550622)) (node (lf 1035953273856082082) (lf 1130494775867523092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 675621310113693716) (lf 3211583) (lf 3211583))) (node (node (lf 35736342732825) (lf 136349911810076) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466157489704943750) (lf 1035945568885194810) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 138001058660388) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441003) (lf 7010456384819777716246) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 125351036878859) (lf 972867685774458916) (lf 1237127)) (node (lf 26941055131661) (lf 1080989262411497512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 136354743648356) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130775) (lf 693631310173929480) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 139646432772120) (lf 1071967769371410506) (lf 5436088337)) (node (lf 101717107859607) (lf 1008906378532012084) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 137998775795720) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260687) (lf 111056983244808) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 918820090991149084) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 105565330604086) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 1130494776001740822) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 792714901499150356) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 1035913683316555804) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300426) (lf 1080990361923141690) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 110621361578709332567834702) (lf 1130514568285077542) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3506547) (lf 747680008495218710) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 123151745237003) (lf 101166210678822) (lf 1400971)) (node (lf 1062946280693858444) (lf 11543150636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 8486484170782192386124) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521802424) (lf 81370839941128) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 119852807700504) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 136347495383092) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701915) (lf 16845094920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 7305577262904345001996) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 918820090991247388) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412128261) (lf 9371927874227233570870) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720846534) (lf 1130500273828397082) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 6494001592850987663380) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 105557411659816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472097464516) (lf 9371900858127027437632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856716849) (lf 1130507971886301232) (lf 62129856716849) (lf 62129856716849)) (node (lf 3506559) (lf 909811792090497050) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 3489988619) (lf 118759604551712) (lf 1138823)) (node (lf 1035927981061849222) (lf 131948912001064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130855776895174) (lf 125358553464916) (lf 130855776895174) (lf 130855776895174)) (node (lf 2007251) (lf 138001460625470) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 1080976068271767563) (lf 104465953521726) (lf 253969)) (node (lf 91882494582086001678942224) (lf 94565114003500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 9371981935014948159574) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 6979584008) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923090) (lf 17046683672) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 69823350956087) (lf 1144026463994478644) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843420) (lf 1130512367516958732) (lf 1843420) (lf 1843420)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 1080949679992553500) (lf 2080595991) (lf 2080595991)) (node (lf 1468220762757849154) (lf 954875276826345530) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1630363545429098570) (lf 138001997414432) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391845) (lf 882786896194338836) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 100059182432267) (lf 747687705076613156) (lf 1409392645)) (node (lf 58827831894059) (lf 16107044904) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 14630600794) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 138002266046538) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 819740897712504856) (lf 107759119499332) (lf 1695879)) (node (lf 100067571941522) (lf 8265096202707324796972) (lf 100067571941522) (lf 100067571941522)) (node (lf 1117015867454570708) (lf 8855473108646722584676) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 792726996127137800) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 1144034160575987736) (lf 48930482233367) (lf 48930482233367)) (node (lf 139650796011678) (lf 1117019159478976564) (lf 139650796011678) (lf 139650796011678)) (node (lf 57731139018789) (lf 1130507970007253012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 918820093004709916) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979623499) (lf 1008926169741606970) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 134701180911652) (lf 69826572574823) (lf 69826572574823)) (node (lf 3285391) (lf 792716001010778134) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 139646432870411) (lf 828755801064947750) (lf 22541666230281)) (node (lf 97318390292645) (lf 1080990361923141672) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 136354877866086) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 675621309442588680) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 954857684640038936) (lf 118754235891800) (lf 1204243)) (node (lf 105015642742935) (lf 1080963973643681844) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 137999715434504) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 6980091912) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 1035913683047612444) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 116560447045686) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1130507970141470742) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 909808493555613716) (lf 3391821) (lf 3391821))) (node (node (lf 12013887651) (lf 1144000075715657756) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1144046255204073530) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 1130534359494672422) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424633) (lf 101165136936982) (lf 3424633) (lf 3424633)))) (node (node (node (lf 80999653353768227677749252) (lf 126450682773515) (lf 7453376409769309945894) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 981879282806980652) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 9150548947436481200212) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056429) (lf 792716001010696200) (lf 2056429) (lf 2056429))) (node (node (lf 29139004497941) (lf 136347495383064) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 1080969471201902644) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1130484879725854732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 666609716973174796) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565911115702276) (lf 954868679756480570) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108016365720617126) (lf 1130512368456482842) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424599) (lf 7453232284685629177876) (lf 3424599) (lf 3424599))) (node (node (lf 1026915284114751620) (lf 7113965608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 8855473088855513284672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792259289136) (lf 138000521216048) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3892510731) (lf 972878684917268506) (lf 3892510731) (lf 3892510731)))))))
set_option maxRecDepth 524288 in
private def p38697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83a8e3c7e70e0d466e8e1824104ce380c1318df30cf60cec1a9919b19f5470e8e180b92391470e6968dad019201ac34091c31be6471c8e480bd035e06b47288d6d1b12063c0bb91cb027a33ea8e5c0e522ca45fc33d919d015e0a046ef821b058a047c37086e30d3e1a8c37c86ef038605740ad84f7047e277a8e4c241238219ec8e451c78482470433d91c72393462c19d51c79a5a09046d6802d233236240bb91c31be619fc13a81d11bbe0a0401880c922fe01ac33e80c1035e0f6c7288d6d1c86459407291b3899246ca8e2c7e90ddd470e6968241238236b4064917f00d6094433e867b04be093c6e3802d006201048cc8d8902ee01fc362869f0dda470c19d80c1035e0f6c7288d6d1c860394264815ca38709048c591c18cfe09cc13b91bd80ee46f28dfc277237b074c12751bb87ba19f488d83ef1c7638c47248357236e39428dcc7e70e9146de20381a3015e1b4436a869f0d4e1d8c3a6842509e60e7a8dac6ef0fd21b4a8d9c15d0dde1a8c8d8c6d3015d09061208e168eb71bcc3df875aa35f1be40e1519d81ca46728d5c0d5235546b633d833b01860d0420191ab838202bc8b886f8a35319f48d3c07502d945a68b4817700e634b28d2c67b067d468e317862300ae01641739160848319ec1208e0306920cec8c7c0b5055d09068c38df30482094c6e382571a5a013403982790cfa36b48bf8cfb233605cc04a80b522b605b416282d505a636246b68ddf01ca073c8c7519b81aa45fc13c806f233606bc0d68e511ada36248b291a1827a467e07280af233b1b4436986d50d3e1a8c35386f90dde1b940e1815d09e604828cdc67b067e0cec16a82d3068235b46ef813d232946660d6914ea32f03a40965195845603548bf81c10dfa464e35386bd00cd464610787070d3e1ae4068917f231e04f40018060a31f04f4115811f041e4626373916d8f7e1c32560c11f00c2207637086738fce1ae2120cac11c2e0d24701881d048219cc33d81f91b8e08946ef82d3067d2b0640e867b06752076560881d23112b0633e88350402461c6f9862d0c4602d40d781ad1ca235b46c480e522da390c88d8e3b09361204560518d8fde1f3a8c4c67d0cf618b431181af035a39446b68d890992390c88d91891c75462e1a48e16a313126c2408ac6a30f01dc12551838d561c3a40ec6810cfa18b431181af035a39446c484ff09ee1324721911b0936147c56142418cfa19ec316862313e627b4120881d035a39446c484ff099227ac721916fa236126a40ec67b103a0cea8a4c7f10f6b1fac3da481d9c2e0d044f889e5103a092c6f9823f103608041a48e03103345bc724424193e2279440e824b1be608fc1208819103619f44f682010d0206bc8bb8d8902a6253c6d6818f031a03a48a4918306a6461616a812ca30706bc33d80db067e030c16282df0806377c724820f01ae460638780af0d561b628a4c67b22920ce28bbc67d22ed08068bf8dac83f307e400d8200a2ff065433e8197033236246b6917d80ea45da8bdc0a922f3073c107515fa29235b2339c67322c2457a8bbc0f102e145d614e9173815e1c6c8b8c7e70da145be33e80d9053a1c6c34f86d1015e10142039162a2db36246d6916922ca01b433e84c915922a5c11f815d0dde1a8c36980af22d7035c724516982e605d40bb8d4f1a5a459e0258094a2cb19f4209840f22c738ec88d8e42a2c319ec05e833ea2bf19cc33d8339067e06bc6b68dad19f604f44658e170692380c11582311bbe45768ab8dc6a2b719ec05a833ea2b301648abc1d1043545566ef8ac5845633ea339ccfb158a19cc33f862b0c46186c2a8854f1ca619d402a82d505a635b46ef81f7045e00b446581391a9e119c08947cb8fea17f4359c6b30f95448e1a9833aa1d7190434890eb0cd12b1633f8ab7158a180c55a4ac5a246394a339c6230c362b143398ab6a2a7016c1ae914ca2a3007401881f6958b4524562514f8cfa393603a8170958b452c726862d0c56188c6b68e530af2125456284791ca12b16562858d13d543be32090eea29b18b431184950765452e1698e16a2930b5470b47ed8c7a12d433b41db83b6077431b46b588ae1ddc33686b50fc91ade35b87eca28f1f74393c7eb0e4d1ade35b87db0cd9451632c863905d619da8a1c6390ce54506320866ca27f075c019513d8ee6115a89dc64d0d251cbe3f7872e8f2b1dc43f58794a27310c422b513789c21a2289ac11b05951f4e3e986168ee71f843b9513381ee18da3c0c7ef0f011ac6358873305951dee3f7877aa2630ab4061512f805a00bc29b512d8ca2129c895c11b090544a6312861d097219ca893c5150f2f1f7c3f08796a24b18ec2a7868708d5448e2ca89e8a24310bc22a511f803200bc1c8511d81da043224cc3650931446e03c841906ca0f6a88cc10d005a07f288bc29f222b1c1c3f3871aa22719ec34451118e9e443e3df86e6a21b02ec05f803283af07540eb8636a217016c20c83aea21303bc22751078c4a18c424a5105880a10a23c5c7e70f1519e631c8678a2071094880c74921ff1f9c3b1449980f210641e944938932189c24950fd99e2132467b50fb80b60d741d850f98c5a187c87bc4ef0d1143d6335854321e71f743cfc7eb0f3d43c61df84d0a1df19ac876c69121d71f6c874c7ef0fd9439e22084430065439627984370995) (ReplayFast.packedGroup 6 0x4944162833922b60d044b5919f1a1e094412980731b5e013404a8ce102e6494e09e81c0a4a301bc0cc924b015e1b5435386e5023e493e09e8ce0a49b375c88d8dd4a497102c6ec5249815e47bc092524781a23382921c0df01ca490a922c4811bb5490e8cc8d72a48319f45ffd11b1c692ff633d8bfd17fe16fc6014ac98e262b2414f523f8072018291ecdd70ac638ca91dc7e90d8d48e68b9829ea46f0b148bc52358cfa35cc6c08563223635fa919d0e90f39463630b918d0f3948c62df85b7196d48be0268094a45b1fa438951eda3da1c2a915c5b9196548a66eb8cf1241a034488b5227832e05dc0578081244b1b443f386c4a447013c04c4bd58cf62f6c2dc8bd493b319f46588bd702a62762910c411082a38ca90fc7530d5f02bc35786da8d571c1c387869f0d561ae43a891caa43b1a9c90dc6d5015d48668ec827f0cfa34d46ba8de91bda338c20a85f719622f5c0ab9217815e1b4436a869f0d4e1ae43a691cba396019290ac0af07421b54909c7d90e994846131824aa41f0724127520d839e0842905c67b0c5e188c1738353067148261ad8481074d481e2b183a0a40b453c901c02d049d480610791790392093c6f051ff8cfa104420a91fd9bf6446c6fc51fb8b360d6c26483caa2ef01d48bb496b80de095c065919e8eb7446c71b46a38eb647048c382410d4625ac6f151f98dca047a8eac0df01ca46646ba496b84821d6c351867b00de25ac1a9833906760b1416f8195035a47528fbcd7f223636028faca65047a287a8f5c0610006047a8f1d1e3015d47962058cf2a39f01fc14e86c715931fa438e496b84821d6c6fa86a3a382461c02c86810cfa19ec1698339067e086c1a080b9018206540d68031039207440c783db0d46364c6bb8d131b6637846ff8dfb02ee132412c896a8d4746cc56486a304a6095c6854ac99b7a2b248e751b38d02063c33e8d111b6235d46c88deb1bde096c0bb84c912d51d6e02c875b03a246cc120867b23ca06540d781ad06a60ce416291eaa3e747bc05751e9a3d202ba8f8c7d90dc92ffe33d8c05180217245ff51eb80e647348f58df4946312046ae4a2f8cf628b451885b9145d47be37291ed8fb21b528f5cd3523ab3574674827f01a2365c6bc91d5027a03948f4c6d723cf443c08f51e58cf6448a8f1c6d905421c8e3558722a3c3474c6c281a71aa1474e0cf81a31ad1472e00383a0a33f09fc8ba4d3580da01bc6ba475b8cf61d6c19d833f05a60d4a40cc7e70dc11d6e3ad867f00e647341388059048202d40ca81af035a206403782851a6a472c10d82d323a534d66d98d551ae236346e180d5082e34d48cf813d19bd34d6039817302ea02540258d34a397090403991cd0eb62064142806f035e06548e58d931ab637fc20b8ce523bf00ec067813d23bb01848edc0af22e345c435c51cb848201cc8e6875b1032065402c82532366472c8ecc0d501b236928ebc4810249472e142806f23961c6c34f86d123ab384c20b80aea3970a1414f85f71c1d470e02c91b385a6086a40cc05904360b4c6f1475b8cfe01cc8e68271048219f400d802d006246648e191d5016a03040ca8099012a0f6c1ee81730eb606bc8d9475b805a46640e4867f239a09c40378285239620645648d771bfe37ec07284170992166c1e4875b02b91bce3df86f2959308c41298cf10d470a14037867d0822166c56482450e261a8c36980af01aa35bc2648da8903336cc6b88d8d1b8636f407280d51031475633d833f05a636dc8e9cdf5046233a28e5c67f239a09c433d91cb067e0b4c16f8d5ca39700b48cc80310cfa03040d783db1ab635546a88d631ad2094c2cd84c9159146ce8d98d58a38719fc03991cd04e209048e182d3043227bc8e58a1b1bc5474633d80b52245472e33f867b14ba29a42df860514c9286e33d823d1446172450d49ef8cf627c44f985c913dd470e01691990062006c33f8073239a09c433e867b0672456c19f8341012a03040ca81af02e60f6c8e18d5b1ab2354c6b48d5504fe01bc8e551c38cfe09c48d991c3239f0a140378dfb1b7a368471f91cb84a6035420b9174a387166c4f88307143946ce6c88de11aea37bc6f580d504fe01b40728819882e46ca120c67f0482470c03988190402472c13891cd83b2093a8e5c2012316385a8c8c3410381462e33d834922bf0b4c19c42019032371c6ef8201044e33ea100c20122bd45fe1628341239145ae88a829ca2bf377c8af8e0322d609048e182611be60a04037867b1ca2459405786d50d4e1c2c8bc82c522fd45ae8b58daca2ff462c19c515f9032371c6ef81cb238601cc12082510cfe0a34138824f005a46646c4806d22962b1406a8daca29745947284ac584f619ec05791750daa0d0435383390e160b141074819a3860904128867b04c6099c6f98e0300de09e440c81951ca236b48b280d5015e1b54353870b2296377c562917522f245561a082c5067120668e1824104ce380c1318df304f201bc128867b232205cc8d48d8922aa457c19f833b05be0d046b6819f1031457e6d691c30482099c7018cfb04c637cc6ef915504f201bc128867b22fe457c19c8341103119ce3398706a2ab470c12082671c0645548a5c05903a2452c10d519b833e047a8c8d19b1b59457e8e1824104ce380c11582631be6073c13c82c52322457a8e4c29d222a)) (q (ReplayFast.packedGroup 6 0x272c6a88d6f027a23a24e5c9ff139624ec16b8d788d9b1c5c3c886cca4f300dc01d8d0324ef35c4917c0db04ce0aba4cec30513392c9e03980db04ce48ba357c6af0ed9272e6b98929845e361a474c8fb060a23a2463c8c711d22c9c0808980918f231c07f81031395231e4948105118d45c687e867b018217ac6d3cd690d1a35b26b3c0af22e2018a56ecadd1aa6052466b4add828204fc66e49499ace369c09e8cf492772e5c56e8b97127619ec1908948a4eb1a0428f46b5886212bc35a526f8d0202d493782aea4e719ec1a4833895bb0c1456e51a58c8219aa49dc93b1c0a46940d68d78927719ec939833f24e606b40d78d6f1aa23614177893b027a3362939d2651b320bbc08c8e21127604f46755271851a0d42937c267032549b60348dcaa4d71fc43c1c7eb0f0549a625b851c968319ec8bb4949860a2d0249dc67d0c4619ec3168949127613dc27f8943126a12dc24a47978a2e1e5c33647df8fc21f7a933c6d9015d49966bd90fd1abd49866a88ac51a5d493687e8d788ee31fac3b849ff943a0c144ff524787b638728f3c24f1bc92d6e5ad8b8296f70d246bc4b5b8cf62d6c18c832118052d6e33d8b7b06362d6a8f2c5f10bcd475e32584f90d2547569208e1ca36701d41255177835a0cfa891c1c9049943f60d59176954f01d433e8aa6955301d433e80370072346469f8aa781d606140b749ef827a04e469946dd8dba1fa435d416382c627ba14ccd750b3636020b1c28d05321a8c0b18dcf045633a2552d0fd19b127b621183bf1c790a6614c867b02c60a34891450182ae14046c249eb8c1217aa14cc163230e0a3433e86230cf618b40608195035a06bc2f78d3506a6482c2b9833909360b145528e091c260a644f989ed09fe27aa14cc413051e0a646ae8d79090203949244aa58cfa19ec5548aa7154a13fc709518584f209ec6e451679bde37a48ea9161834e475a4b5c35b0029058e0b189ef12d60b4c67082371bb925ae0b1828d00d227bc8b3919f23c2461c69a867d0cf6458419c833f068203042f585f112d637249238ddb04f2478c8b5c413081e49324b5c21b003607444b58cf9046237128b3c67b035a466419f802d00320b4c67081f7222f08c46d74ac581d646624f7c9e5060a278a4b5c233046e338466f81d103ed235e18289648ffb02d405c916687830f043fe8cff02ea340a3fec17f02ee34c21e0cd331ade05ec683416392d6235c8c3868123b2058c00c91991a6a29744f783c10456494466e8cd7009a01440c78cd319aa05fc09b88bc82c7058c3fe8a5d80ae06bc8c247fda30e058c8cc8d3511ae47644b589ef0ffa0f024f8c67b0bce17bc2f8840323c527be6718d911ab208ac09e88ca878309ec33d81cf158a100c2f785eb0ab217c488b920c82c7235c8ec896b04f6080c8c3867d0cf600b4013802f14ba02d406085ef0bd60f6c2ac85f102c606b404a8d3503ee49448d9867d13da27c491c83c12451058e013802f0cfa03041ed802d04f6080c0b18d3503ee49444f689f124720f044f74a5d805e009c01688d723b225ac13d8203230e19f433d833b068207dc92889ed13e2206c8ba8403078217bc2f583db0ab217c44f7d2291bd525ae13d91870cf6065404f89ef067e0cec16282d5068247848a7802d003207dc928916b22f5235e46b89f10ffb08ac3fe48d78d3e0654120827b0406461c33e862b0c4619ec4f7859b12d647848a7802d003207dc92888d692d71a7c0ca867b12d527be0ca8d91032e06646ba91771ab1235e4f789f30ab216042dc911b24511a7e146869e8ba7479c36b870d015e174c10b48d5860a2a1a353d11b1c791a7e52e824100d2467c34f91e5048201a48cf8a5d0d3e03543538ce300de286c3fec22d19f11a9e03b824b049e09448e08263005a07249289199158a01b466c469f81aa08ac34f8077049e00b401891990d4e498c03687fd027a3542353c67d0806102c20883db1c791a7e115867b0d4e1a7c2058411082a49046b1813d11ae173c46a4a638cfa37ac88d8de88d4f01bc3fe813d1ab11a7e11580d504fe19ec05786d10daa1a7c35386b90e16286c6ac813d00c2235c46a80050b92084250dc27f015e1b54353870b0da21a7c38d867b039e48348bc8ac50ab20b1450d833914d20d042df82a294bb01a4120827f0d4619f433d862b0c46476466e822b24c2368488d85811b3e10542b1882514ba298c93185b91b22286c91c526184fe01c420880af0da21b5434f86a70e361c2c9308d9124c701dc125824f04a20724562526184fe19ec2cd9179241a29a416285bf06720d04151525f839e158c10b525d815e496e8f69178a4b31f6438552579ab234e467192558272047a928c2250456337a8cfc67b233d493e37e92438fb21af291fc67d19e2446c6775205845648fa034c67b00d2467e0d7896b85aa0cfa034c6a300d2491c6ab896b0332363a034c06900da01bc6b98dc9035a48124b5c96b0d46355c120924b04fe02bc36886d50d3e1a9c37c86e5233e37246c7924f248619f433d811f02420b1419c8341038e376c24084f309f2375465b911b0b36375a8cfc077049e074c6d7823119c125ae3518d570482492c13f896b1b9201dc127802d03a6363c8cc8daf033235cc03691df19c125ae3518d5724860904925827f0cf601bc6c780d5033202bc368869f0df2) (q (ReplayFast.packedGroup 6 0x29c6ab80bd22ae35541dec2351ad5029e0a584f5035a43f40ca80c1017219f431786230cf6080c17480a71412354c6af8d69019e0a1c9608863258a46440578d010da21b4c36a80370fce1fa43ec86c50d421c2c8b882271aaa470c6ac81cf077a085c0b7855902e617bc03f8d6d047a1a345aa5171817245e4107920f1ab1218e87e81ad1412357c1438d53019e029c317862304060ba40a584f506a2356c115834710c645c2504ca0925024b5e06791d91b254a0650480a721fa06b4317862304060ba40a584f5032a0304940822b044e37dc6ff8d931b66452c3df86e70dfe4b6496e92c2a503029c87e819525ae0a1c5608907027a34cc6d48aa71a0e01ac96f92810e1d4b7e05c9179041e4b269078d90958347ac3c8870f041e003c0028ac09413029c0ca80b925924b5c14392df141236a409e91eb0f221c3c8bc820f25c3483c6f751eb8d821ba48f552dfa5924b5c14380a7032a033c0638d07154e4ab46998d91027203848bc9189023d282e20b916494134b2405390fd035a18bc311820305d219ec50492df141547b68f68214a5bf029c87e81ad0c5e188c10182e90d0213dc28f8b6494134b2405390fd035a18bc311820305d219f450452d7814e43f40d6862f0c46080c1748195017219f433d8aa91b323884067813d00c21ae435e86bf0fce1f643df86e10dfa4b6408f812316ee037c27c92d6a59306b41178e232592089c11792cf014e43f40d6862f0c46080c174814b09ea065406092d522961efc96e8dab25b2393a96ec67d0cf62ddc18d8b4aa5b7368488d8d9ea5b31bfc3738195017219f409e811f0246037c27992d782de05cc0e152c9844e08bc96792c925ab37148e18df0a5a71b5c3df873aa5a336448e18d8ca59f033c966c0d31b494b26053814b09ea0654060914b0f7e1b9c37f8dab2587065405c867d027a047c0e080df2585029e0d692c9058e029c965c22f1c454b260a584f5035a43f433d8d531abe033c14392c906a249bc115834722e2219c1908888a2e343f46a981ad1abe0d1c6b492c1032a19ec05791750da209443f391b30e363564151823d0be245c45c352c9a1fa35a496081ad1abe0a1c6a980cf032a030405c867d258a02bc36887e70d8a464468080372592241c69780eb02de05cc04083dd07ae358c1f08d64a59343f48c88d01006e35a496081ad1abe0a1c6a980cf032a4b1405786d30fd21a8436887e70df21ae4362814b09ea02d405c867d00c208141de816f02e6070403f92c78682094415743bda1fa354c06080b90cfa00bc06f80eb07b600546978d63077a05fc0405191a1fa35a496081ad1abe0a1c6a980cf032a4b1405786d10fce1be435c8aa71a5e00e40a18061044e35548c88b26a58b01bc0358d59255a3402960c67d081e104c6b1911b1ac1029e0d680b90cfa0b1c5548d99019e04f403086b90d761f9c3f486d10dc21b1c96080a704f60a046fb8de523664ab412782511a3200b403f92c382e605ba960c1ad1b3204f40678e21032a19f49608d3f01c204842408e1b22363874038840f015d4b060d68d99019e38840ca8aa71a3201ac05792bf881e102420991d4a4df37dc1638d5aa32305cc87e81951aaa354c8c8926ea57b065405a867f04ea36348c882aea2970a040e7806f0cf61b5c38680af042e15642e585ef22951c5e3c887169b6736cc8de8de0a5770b5493952b7a56e36228e1c1d323854ae61ed8dbca56f0bfc6f952b587b637ea3a2c7d90e894ace0fe92b183a609ca957c0e914b91d4e39f8752a55b01cc130824aa5570c144c852a9a44a02ba953c04d04c64a960e981f6a36b0bfc05791b502b543fe057842b21fe1b4236ec039019e05d403186dd020d4a8e0678d8ea543038c0708d7321fa355a94fcde105fe37da8afc67b22bd4a7603b91cca53705cc0bb8b271a2d470e03b825f0499241e09c890695bb07448e1494995ba252294cc30517a14a5e0748057035e04b2949c0c725254a5606780c71b2636345938d06a52701fc0319291a4861b22947c0e5023d4a3617f8242a5172c5c1828b9ca51313cc65d52878cf64a160d6833aa50710c422a527f80de090a93ac30b15c549861818bee82db01d4340867d055e02d406d816d13ff453c075819291f701d4340867d00320144026819302dd23a61828bdc8e030c1454f44f5939643f403a893b058a27fc33e862f0c4619ec47d834124c20bac93f8195035a0ba48e688e900be49d465b88bb2506050c09e8d2f24ca35a46ac80eb050605bc19581730e7a1e4436c8701015e13d40e252839b3236a46c8828306561cf4940c7910db202bc204840f082649046d05275a1fa2b744a481ad0182188c33d862d250236646d4868d24ea36b2940d0fd15ba25240d680c10c4619ec316813d24ca35a43468d6d24eb49d42f785730936130a93fc9cb13de23a239ac7eb0e6949f606781990382047c8f886fc93df453c07590fd13dd49864e590fd127618bc31182e5158a23a44f7c9ef1a5e241e0a18d5291f7272c49d89ff24c223ec1818906a4c343f403a861b0cfa18bc31586230cfe2b744a4927b24fe050c09e8d2f24c249f46ad527fa1fa2b744a480750c3619f4317862b0c4619fc6c98d53027234cc562927d954e03ac1748171016a4734157827503a201440fe811308ce153a93dc2371b5604f46b549cb99b2) (ReplayFast.packedGroup 6 0x12046c243bd827a033c35f83bd00c51b1e93b8d76877b1c3436b8681014e063c0678195018202e433e803d077a446c1eb83ef0126389c715824b080e379c14080ae877b00ec0028dbd0d8e08ac1de46c7827a033c0ca80c10cf62b0410982870512156470e85ef04010ef69178dfa87471a04053818f02e604f40678195018202e433e8d7300da039494786e10dca1f9c3ec86b90de2057408e8dd707ae0fbc9718dd2823b13246ed40a7832a030405c867d0c5e188c87e81ad014e0ef408e83a305d24a8c6e88ddb1b1e4b9c9758dc92366093c128802d006205bc1ed81731bae01c4363834725ba372c96c92ad0f7e343c365807e8d8f04f497392a3038249f437f92a10f7e34dc3658aa700fe343a1d1c3bd21fa030433d929d0746218c8c886c690c71a0433e86230c5a01bc0388d911bd6298c88d84810936147c6f6851111451b1e1d1929d023a0ef40d690fd032a1b1c6f28d91019e04f447d80af0daa218c3ec800323f123ee94e8d9101821a04311867b0c5a0a2c6f985ef0ae6147c6f6849b1bd214442408c9906462ed2431c3bd253a364409e80cf035a37941d1811d032a02d405c867d0da21b543f387d90d8a1be4372811f2586037c1a0834702de37840b982af25de094403f46c7877a06b487e8195017219f496786c7120e04f46cc92bd1a660a0c01b80eb015e05bc36881730fce1b1403f825104b2218c6c646c7a59e04741de81ad032a1b1c0018aa9023e0a0c8f946c7a59e0e8c08e83bd035a065406080bd017219f4363816f005a00bc06f83db023e1b9c3df86d70e9e02bc1418285043a387471285590ae6482470d46c791f64b5c0d688fb25ee05cc1d1811d077a052c27a8195015e1b4436a86d725de1f9c3ec87bf0d8e1be4372873b04ae08f40918d931bee070c27c832ca5ef0a0c13c8df691f705cc1d183bd029613d40d690fd032a030434086230cf618b447d92cf25de02bc1418285047e366471285ef0ae6147c70f849b1c364bd6288848117694bbe08e83bd032a19f433d86d10daa1b5c3f387d90f7e1be4372811f0246038495e92d92586070c27c8303178d4af66838aa71a6523ee0b9929d029613d40ca807b018e1b1c128823b04b202bc36887e70df24af4431c1d111f607da363c0c7074604741de81ad032a030405e807f0d921b1c3ec87e90dca1b4c09180af08ea120414182851c3638942b983b487474a7408e83bd035a065405a80b90cfa38846d48def019e04f40378283074602bc36886d50fce1f6436286f90dca4b0c08f8341068e037c00180e11bfe05bc6a682af02e62a9c128807f1a510e8e33e92f31c7e446c71b8223880e391208ec3bd014e06b40ca80c1017a02e433e82c510c6376c7108da9253a033c09e8def00de0a0c71c8dc30076073497791df00c21ae43f387490d3a4bcc71f911b07b638dc0188355044600542ac811d07454bce060867b081a104471b8e5125e315cc2f752ef90c60b140538ddb1c72370c11a8e4ea5db166c71f4863877a029c0d68195018202e433e8863254637446c7813d22d64b9c9758dc92366093c128802d0062074c0b783db1b5e05cc6eb807125da1fa4363807f1a1e4ab46e5834704fa08c48ba52ed8da61bec057831d03814bae05392e722d60ef46c7813d035a3744951819500de0a0c6b352e7806e00e46878aa71a6d4b8e01e8062a2d719f48b54863818219ec4319191882e102420991650bde15cc71a4863877a06b443187490fce1ae4971803b23223664067813d00c208d47115191a5c600ec43187490fce1ae494e83bd25ce3644067813d23220182974c28b1be54b9e431874d0fb21b540ca806f05064b9696780aea5c7218c3a687d90daa0b140d681951c724a046dc8d8d00de0a0c06780aea41f0d1c1514863858a0ef405e8863241e455c962c0c1017219f46de911b07b636ec1aa8481073d4a0694e8e391b61483e431929d058a0ef40d68195018202f405c867d043600c41ed8da11c3a37ac037828323be08d47204863a53a0b141de814b09ea06b40ca807110c6166c6f28d91051638e46d891df232308d46f84e39817a455a431c2c5077a02f44318e3923221564904915d0ae6455c6dd515d858a02f48ae5191818202f433d82230bde07446e34e3980e24a741de81ad032a030433d91910bde01c494e8559241215cc70d8d9f1c7237a28c8ce251b5a37cc71cc28323bd218e05e821b044207442ac920910c6371c11a8e5290c715cc6dd82351c710ef6053814b09ea06b487e81951aae354c6af8d69253a033c9608d5900de0a0c05786d10daa1f9c3ec86b90e9a0ef4162920f1ac6166c6b688632321483e06080bd017219f488d83db1ac200c41aa82230ab20e821ded0fd1ad24b040d68d5f014e355c94e8d590506354c067819500de02bc36c87910f821b5c3df873b0daa1f643a686d10fce1ae40a584f5018202f405c867d077a46446b6868d0b360cac6b1834707b6356c0188b552397156410e5191818219ec2f785730ab2472c6b043bda1fa0ef46ad82371ad50ef687e8d69258206b46af80a71aae4a746ac82831aa6033c0ca806f015e1b643c887c10dae1efc39d86d10fce1d8c06080bd0cf60ef46aa81d1043a15645aa8d6d0bd617c46b291718a2210aa5aac195016a1a342ee832b0be228261a082b4877b43f41de4863a1fa)))) (q (q (ReplayFast.packedGroup 6 0x29c6a8806d032a030405c867d22360f6c6b083550ac60e843a687d90daa1bc605780cf1aa517061178d6a874702e40e481cf049e356202ec05d062e0e8a1d3c03b00c901a696980ae80bb01740348d9886730a2406880af0da21b543f387d90e361c2c15182110be216dc2ac8bfc80bb01a46d483390b82029c060867b1ade0e9c02e86f104f60a041448d931b2236b48c382a90bd51bc60538d6f00da065406080b90cf6365c1a48d9301a21bc46d685ef0bd615642f882a30e3e1f643858211241a4b2237ac24f1b211bc66c9841724c6286c6c8433980d2029c6b785c100d20ce41d3c22f1b550ce608c80690de236a41a085c1018202e4340867d0c5e188c33f805d05d20ce41d3827b050249bc6f2824f255a00c468c83db1c3e0ff470e83e10992290a1d3c8fb01ca1f44108870f0f221d441d38e1d09921bd21d3c0c1017219f488d83db1c360d542408413074d1f46060867b0ab217bc712855f1c451bd603681950dea0c3c0ae46a98fd61f4430b433991f6039403681950cfa0ce4107870f0f221b6437481250902386c88d8e1d081e02bc0698e1e8673030405c86810cfa19fc13d82811bee379412792ad006234641ed8e1f07fa38741f08a0680bb03942e080690d0219f433d867f06720b146c68da10992017413d82811b2636449568d071b4a0ff41f08a4280bb03946c68da10992103c0368195018202f496f870f0f221b6435486e90dea02bc947812502ba476402e8475090205cc6cf929503960ebc1aa80149b1b065406080b90cfa446c1ed8d9f0062120412781251b221b9c140916d22f11bc62e081190c5e188c18b82e90de134c61178e4e9703073c17f8b7184a2090a5acc76308491bc616386f091470c6c5a246f18cf61b865a2831b16e117060348d8e851f19f433d92dd06320c7c5e342058cfa19ec5ac8bfb06422e02034c28f0746081403485c1058a49cc6e745c1851e0e8c1028ddb014e35cc09e80cf032a4a3c37087e70df2071c2888dd880d30e8c14782050232030433d867f1b96482c4f58068840b04f406780a7032a030405c867d0de2228c6f38d310dfa1bfc3ec87bf0d4a1af4372870b0dae1c842e080610456081c1028d771bfe01b407280af002a103c1aa92b48b8304f406781950002000c09085c10456081c6ff80af0902102420792411bf5170623a813d018202f42e08db31bfe0a0490684810ab20ed46fc45c1806e00140008035019e0654060867b04f6452c15180af042205cc2f885c10bd64652698c8a3027a033c0ca81c7038205cc69886e10dce1f9c3df86b90e361b5c3868db700c200d40008005006e36348a5c195018202d405c867b04f60a7415180af042209442f885c1012a17ac6964db7845636366ff85111bf934c60ca80cf027a071c33d88a3014e19f4698822b1aee37fc072812109e613e449f4d31832a033c09e81c102e6071c6f388a3014e34c46db91930e3d34c66b88d851b1a048406f80e11a6201440864de7914604f406780a7032a02e41138e2b0d721af43f387d90dc21bf438f81c7038236dc6bb827b053a0944129824b1ae936de0b9819501ca05d40bb81211b1a37fc6948d4d04f60a7412887fc9b1b19f433d84f309f22942451c6f1058a04f406780a7032a030405e92731af2384c03680e5114636dc01d81cb1c561ae43f3869d0dc20054090835508ea12041d78e089147029c6bc806d027a033c0ca91c32536378c8ce8281015e102420784132482382a378c0a7032a36343788d771af20d2445146f1832a363409e80cf00da0394947927d0dc21b9c0b981770fce1efc45186b90dae1c3471586f10692379a715c227007601826f3cd17164e36da6e9c2ff064d0e8e08c80a703610a3e1a083a3051d34ce8ed806691f702e40e481cf23cd0e8e053867b058a0ce408c81b0851f0d0409e80cf014e06541d188a31ae601b494786e10dce1f9c3df86c50d721b5c47d80af051e36bc01d8061046a3772147c0cf016a02e41478061006a00dc6878b27012a372c1319184851f029c6b9806d0682033c05a828f1b962c9c1578d0f04a224a601b8d3291f745ac6ed48a3827a033c05381951b1a228c6bb88fb1ae2470c6ba828112522b0247dc13d019e029c0ca80c10cf6089c0e58ac123d60a243c88d890e1e374a451c1951b1a228c09e80cf00da4a3c37086e70fce1efc35c86d70e1a23ec68986f1006e089c0304d8d827a033c115827b158123ee09e8195251e1b9c3df870d0dc21f9c35c80cf018219ec47d8d8d1582018414480050076241c6e9c2130ab217ba6c6c227045e4b52699c17700fd241e6f991c31b8d23ee09e8195251e1b9c3df871500da033c06080b5039e0a04157825122960912451c13d019e0654451806d251e1b8437387e70f7e1ae436b870d11f608ac113822f0de248bc6e246f1832a030433d8db3039e0a04057821723fe15641dec5ef1c050e8e1a080a70d02063c1d188a300da1a04053818f027a0654451928f0dc21f9c35c86e70f7e1c3447d822704561b943ec86f101ca05cc1de815d099237fc9178dc291f704f40678195018219ec560806104f60a041448005007636cc10992ad0ab217bc6f948a3827a033c053819511462b0413d82811aee4ab46ba48a3814e08ac11386c6877b04f405381950cfa0ef43df86e7251e048c6c0911b1afe) (ReplayFast.packedGroup 6 0x3892600c295052e283414a8297018219ec2f580a700ba4a7451792b685270174060867b1a6217ac3518351253a37741498c05170a300411e8df31bca38e63468dee9bcf04f493e4293a53a0d1c14991f51bc9377602e929d018219ec69885eb0d460ce41a880a7032a377469a867b23c630145c28c010b9e4adc7124ddd868e38946ee840b082210548ea4ddd868e029c6bd805d253a34d40ca9239015e0e9e11886d51b720e9c3ec8e391abe1b941628db7827a4a3a6c6d2211c7610347214d318cfe1822444c6d1015d1bd61a382ff151d0e9e6dc8e0505ae38e219cd2f704fa379202ec05d1b1e033c0538d7300da0e9c0ca8ddb22d602bc36887e70ec6030433d83390bd617c48b88dd880bb0e9c060867b067217bc2ac80a700ba36146d4806d019e222437a80c10cf617bc33e862b0c4615f4722911b080a38fa444c05d1a611bd60ca80af0daa1f6438580b90de24834970405d874e030433d83390bde15640538195017219f4444805d1ade033c37a8d07049e00c40e483db0de201c46c04d079a6a35d4521c1cf0de11bd633e840f082647da02ec889074e030433d83390bde15640ca867d00da017437a92cd0de2103c20992da8deb02e40e481cf0de90176036888900ba0e9c060867b067217bc2ac8195017219f43158623019e15f41cd911b148607240078005039e093c531840f099202bc36886d30daa1b5c3f387e90fb21efc35c86ef0e161e3c030816102ba085419081b90a0d290e378840911f7103c71e488980ba08ac113822f014e361c6d583391c02030433d85ef0d0219f431586230afa371428f8e472236470c2888e411be213242e0c2ff177d01761d380c10cf60ce42f785590b8206bc02e819524ca366447d8e2100da033c95f92cb0de10e9e2e081af00ba029c3408889050e09ec14092651b3238846f28df7255a388c0c78d190a3e387c11783a6911317040d780a70d0235cc6c78dd11bb60a0c13e8dc91b964ab48e18ddd031e343c6d7851f1bb208d41d3c1770a22256a19cc5c1035e0ce41a2c34505120a2c6e843459bbe0a1c7124339a59e17040d780a7032a02e419c8ddf1b1236b47128e5122ca01b405786d10fce1ae41a28df3049e074c6e38227074d0d160538d8900da06548b280af0da61fa438986ef018202d405c867d05fe073c121825122d2056c0af80110992390c88d83d71c760f748db8e4886734b3c2e081af014e19f419c8ddb1c4236141a28def05fe22242088929882a1d6e3ad8e3e91130d146f781cf014e36140368195018202e433e80af0da61b543f487d90e261d34124859b1c7e446c1ed8e3706aa481a1a2c0a71b0a01b40ca80c1017a02e433e824f006207240e983db1b8638fc11384110de215642b183b11c6d0ce696785c1035e065433e867b082e24a41a88345111201b405786d50fb21d3452183391b1e37446eb8dcb17f71a345fd43399a0e0ce411582271b65341e0d78351017219f433d81c9039623ec1278db30d1a36446f58bfb868e13245fd4339882e065403680af0dae1efc3c786d50fb21c2c36887e70e3606bc1a886f1041e158c1628d8d0d1a341c19c8da109920a3a6c6c559082e065406080bd0172387470d8de51bee1324127824b006209441db829f08ea16fc2854d078d1a0ce41a38d07051d0ce603684170cfa19ec5fd83391a0f13246fd48898b8206bc1a88417014e065405c867b1ae635ec6b78d771aea1a341158347049e22240e48338868b17040d7892906a2105c053819500de0d146b98d7b1ade35dc0e7822b068e0ce2494c417259e029c0ca80c1017219f449484f51ae6341c69a8d75053202bc2cd911b07b61b5491a8d7f06aa1f643a683a09a0f029c0ca80c1017a02e412792ad238600c40e48d031ae201ac11386f10ab2158c1d88d7e9253105c96785c1035e065405e80b900da02bc36a86d70fb21efc3a6870b0f1e0d1452189291b1e36646d08d9125a21a34264824f044e142c01692df08ea0b140984929882e4b3c0ca806d015e1b543ec874d068a290c36b87bf0f1e1b443f386b90d8a17040d780a70172341c6db868d1b1a13246f5824b255a09444948d209b6f01b405c8de504964ab412889291a31363696781950a0e14446f680a70d0219f433d92ad2386063c4e981b902ee38ac6854d078d0219f433d8dd11bae372434684c9255a063c687817713a52ff617b8bc69487030405c867d07720f6c0188355049e37249038a62868b105c967819500da02bc36b87bf0e7617040d7867d0c56188c1a2911b0b0202e4060867d0b8206bc20b819500da02bc36b87bf0e760d141ed835522361b543ec874d1486363c9038d9e94871704340851f017219f406081af082e065403680af0dae1efc39d834507ae0f7436887e70ec619ec521868d05fe2f6c5e685112482158c6ec4a439c3e14442124345832a19f43e88345148638721a2c68d05fe0d1419447d18cfa1f446cc4a478b362f0a3e8cda105fe166c2648bc28b8301740538d511ad202e4060867d0b823564127803107b6358c2648d5703a6355411386811aa6359428f8511148d1bc68c082108b8301746b492c11aae0e8c0538d5100da0654060867b05021f446b685ef0ab21704108870f0f221b6437847d180ba355c1408d692582029c6a8867d0fa2358c521c4c9140f166c17d8bc28fa3)) (q (ReplayFast.packedGroup 6 0xa1405780c1017a02e433e8d1c829f054c0a78739052e09040d7839b00ba4a7433e86230cf618b424d91f524170a146ac8def090232442e88c92a3eb0a5c0d7829300ba462c60180a7253a34d40ca80af0daa1f643728d971aba36742408e12852f05cc1e08c030e720a4c053805d253a34d40ca8de51c4a3664142817502ee02bc69f8d190da62c9c3fe87e91b7209443508713052d0f066018739014e017494e8d35032a45ac05783c11b61369e69a867d0cf647d45e3816101ca369a8fad2b705fe35646f7868d0902142a8b2c0a700ba4a7469a8243048e07346e38dc30b364b126d8cc030e72017406080bd017219f48ca8d1da2ca0f6a1e0c0a700ba4a7469a8c03032a1ce48b580af0dae1efc3c783c11be637b46c88d1d1bde1a34288850687830f04053805d253a34d460181950e7245ac05786d30fd21c4c37782ff1b62056a6a1c46709893476053805d253a34d460181950e7245ac05786d10fce1d8c06080b90cfa37b46c88def099214446f584251a230f741eb43c1814e017494e8d351806065439c916b015e1b4c3f487130dde0a4c05a80bd017205cc68e8d11078247dc17f91f502c2003c07182431a8609440278094a3ef36440ba8d389a233474053805d253a34d460181950e7245ac05786d30fd21c4c3778d1105fe05846d8c011001e090c12891f69a2305cc053805d253a34d460181950e7245ac05786d10fce1d8c35c8293016a02e46f68d9102ee3444593804b012e36c41ee803b084a06e40314d1d8d02147c68e52078272018a8ffc3dd084947e609c812096e307345b84d9d827a048268ec739014e054c0b98317036236740ba81771a3a19ec6a58d4f1a9a14443468bcc9a3b03a4086805d253a1ce48b58c030526029c69a8195016a02f4029804b1a2247d468e4d9d80ba4a7439c916b062e300c14980a71a6a065406080b5017a02e433e8dad1b2236a48fa87d11b3a0d7c1ed51f7814e017494e8d351806065439c916b015e1b5c3df873b0daa1f643a68293016a02f41d08559064f088415782c506820c9a8fac0af0dae1efc39d86d50fb21d3436987e90e260d5c1d08559043a08840e482c504864b1c19351e786820aba8edc01b0439475631686230736126c33e867b178e2ef4264919d8902358a8cac05d253a029c8c9c4f523230a646c4516d8b360f2a4e9c67d0cf61a3426489d2a2d70a0c97451658daa1f643a683550062472c1d0515d858a086a601c739082a101c72447398e72088e20982228e73030433d85eb0be217bc2ac805d014e4a7469a8195017219f460187391be2391c14180af1c2e1b5421387d907ba1d341eb83a106b6390239ccc03018219ec2f78559014e017494e80b90cfa1ce48ae83a106aa0d6c1ed8da0a2bb34d40ca874d0fb21b5405790ff8506364239cc0c1032a017494e80a71a6a19ec2f78559180643fc39c874d0fb21b54057914b850637ba39cc3a106b61ce287fc0b90182065402e929d014e34d433d85ef0ab2300c70b83170bd617c405e81b122e237b41419217046a370470782d722ad385e33e87670eda1f6439f874d0db60e84057835506b60a0c700c3db1bd5377669a8d751b060a0c6c9c51121fd300e149805d014e300c6bd918b1af1300e6018d99052601748c58d9698070a4c02e8c031c4230168c58e129807030433d85eb0be217bc2ac8195180a06bc60180e50779301606080b90cfa387c288842b0ece1f643a683a106aa0d6c9234c038526017405381b11803462c6ae4b87a4861d9a1dec13d170d0a4e02e80a7032a030433d82931aee0ef46fb81af0d46364c6ad8dff0bde2e0c09e80e50ab237e42098b878902048488883a4877b0a4c060867b0cfe0ef48ff89eb1c050ef602e929d0526378414180a71aee0bfc69a8195018219f405786d30fd21bbc38983bd1bf2446c6fd8b831c06166c1248247001e0c540ad4b838cf64bc25adc28305fe00440098161078609221dec0a700ba4a7469a82931bc20a0c0ca80af0daa1f643a680c1017219f470083bd07420d541ad92b4877b030433d85590aba0ef2494c4810d1a2ef2149c0c10cf619fc4f582928deb08dc90b4293852601743518d9916b6017494e86a306720a4c0538d35032a19ec60086f5015e1b546b78d9106a21f6417f8b8717061d342cd89288deb104437a4c01814e017494e8d35032a37cc95b8e5122ca02bc36886d70fce1efc38d873b064e4574118825305392d6e02e82930d460d0c6cc49298dea1a342e48739818202e433e8e3f22360f6c71b835507411bd633e84171251171688d8e3e874f1204924429780ba4a746f280a71a6a030405c867d0076073400a824506aa166c923429380ba030433d8d310bd61a8c1498297068e38942fa8e22852f34c402e80c10cf617ac351835105260a5c94e8339014e19fc1d385c51b1237cc37a827103a2017494e80a7256e36240ca80bd0436385c16282d7064e35b439c813d01ca28be3ec91f88b8b029c02e929d1a6a065406080bd017219f42e29175046228bc10d928116b600c40e8859b257128be053805d253a34d40ca85c5015e1b5c3df873b0da21f9c37c867d058a0cac19385b913962fe417f81531bc6070416b927a874f029c02e929d1a6a06546bd8e250b8a02bc1d391748b8b19ec2dd85c518050a5e060867b0bd60a5c14a8c01145e) (q (ReplayFast.packedGroup 6 0x19ec2f580c323f7036c3044e0184a6058a1decd9114c6356420983bc803f007c26489b302b2054c02e867b22ca387419f833b058a0d046f38da0803f132433e82ff23f6008c00f8025017e093c70049b382b2055c4d9896b1c4247468cf8e12a36f39140368405236e37bc140925ca36f391420283b900da052c340867f24c637fc9568d2907fa063c1f0895692d701b417f8def00ee4734910824f1bb638fc0e481d3050e370c113803b1c8a19ec06984050de202bc2ac86d30bde1fa420e86a112d638da4d9c05723f626cc1e0805d0cf60cec8cf84c9241601e420d80c30bd60ab48e849b38992015c8fd92470cfe132490580790cfa106c1eb868107b60d7c200835507ba015c02e80c301b602244d98e1f233e47424d9c153236e08fc4d9524780ae0174340867d0cfe482c03c841b07ae48841ed8de506be467c20080c32483036c8e8520b9c3a467c70551fb8992055c03682ff23f60a5c03b91cd049e07240e9920b244301dc12780310cfa106c1ed520b8cf638cc71e8dd71b7a10740698409050e089c2f785590de147ee17f815723eb104c264806d00ba1a0433e867f232a01e420d83d707b60f74018835506be10048fa91b7049e37b28dbc06d01a646da8fac27d0186093c06d8de0a32b36846f580cf00ee47341278dd703a60a1c6de9169815e089c01d8db18daa490c03249298d1a31123fec67d0cf631123e8c0d31c891ce65c18e34852739442408d6c829f18b4311839b093619f433d8de51ab237bc6f984810d1a324a053c67b12510176967805d014e030433e814f052635fc88d8b8323290a4e02e929d0fa21ce4060814f22aa090414282932316378a3e8c73900ba0a4c0a78db10fa2029c94e8d35032a02bc3fe918b035e0904053805d253a34d40ca80af0da61fa43ab87d10cfa45a48fa911b23f60044072916d1ac547ee8fa91691b2e19f488d80a700ba4a7469a8195015e1b543ec86e50da61fa43ab87d11aba367423a91fb22da382a8fdc0c1017a0d541d751f5829e38228b4c05d22c74a746f147fd8dae1efc3c786d30fd21d5c38986ef1a6a065433e87fd02be0574008916305fe386c712911b22da38728b1c6d70f7e1e3c6f28d911bde37cc34685070a2237b23fec195016a02e433e817322c645a43fe8e1b1b32446c0ba81771c3a34fc68c859b00960f241ee80968ffb19f433d82ff0ffa2f1c5e1911b23cf1a3497651699b5a38948b482ff04a205840078242a2c719f433d8de51b2237bc6f9868d0a0e06e449f473980ba053c6d880a7253a34d40ca80c10e72458c3b681af0e7e455436dc6db015d468617f859b062a091a8b2cd690992358a8aad15505060a1470d8b831c49455694e8de51bd22e0c8b54c03880a39225b8d16b24811ff60b98d9f02ea05dc6a28d1f164e1ff45b88dba8fa3053c053805d253a34d40ca867b052e36c43e881b122c6090414280af0da21b543f387d90df21b9460191651ad245546d451659806017494e814f052e029c3e881b122c609041428db11a6a065433e84c922ca446c6d091a11ac545960a780a700ba4a7469a81951b3e46846b04c03814e017494e8d35029e36c40ca82970fa206c48b18241050a02bc36987e90e2619f40b9815322ca300c71b516582a605cc053805d253a34d4149814f1b62065414b87d10362458c1208285015e1b543ec86e50e9a1b4c3f487130cfa13248f3911b1b42358c0ba81771a8e348459387fd04a245928f3c15102a60654340867b1b3e35846ce84f309fe147c5e651638526017405381b12316053c0608b831c111f4602e814f1b624a7414b80a71a6a065433e81af07820bfc14180af0fa21b4436987e70fd21d8c37787130e72056c0078243049209448b18e371ca2446c9765163814e017494e8d35032a02bc36b87bf0e76053c14980b50992300434691e7065136c6060867d1b62282c71b92f30b8936c65c18e37081238d23e8c17300ba4a740a78297035e0f0414182ff014e34d40ca867d015e1b4436986d70fce1fa43df87630e261cec39c87d11c6e3944601cda9223605d40bb8e3f1a9a34a42cd87fd04a2091a3e8c3c105060bfc33e84c918021a341948c031b3e446c3e84c038cf606dc4804c018cfa458a39cc14f00ba030433d85eb170617c471b8d9f22e238d21e0c67d1c36388488d84c91c390a5e53184c91bdd053e053805d253a34d40ca87391806053c6c48d751b620a14057414f8cfa053c5c7829718061ce4053805d253a34d40ca81b104820f040578285244203946ac43c1a3f60a5c601873902a248848fa414f829e0a5c6018739014e017494e8d35032a491c1e080af073619f4311867b0c5a126c0d8920b04810f0614b83c10526029c02e929d1a6a065436987e90dde05740728c011abd491e0a7829718061ce4053805d253a34d40ca815923f6488405752419bca0a14712522180ba4a740538195018202e433e81b104820a146c88d591bde12042648d9d1bd61b9c1ed87bf06aa1d3c1cf51fb8daa1f6437286d10fce1be414b829300ba029c0ca867b0362462c6cb91fb22ab04f40e09155251d47ee14b8c0300ba030405e80b90cfa35a42648d1d1ac50a5e1e08c030e72029c02e929d1a6a06540d78e211bca389414280af0da61fa43ab829723f6387214bc0a700ba4a7469a8c03032a0f0439c8e251bca) (ReplayFast.packedGroup 6 0x18b40428e2513ae4a7414b8de5067e0cec4f082c505be0d046ac849b1b2203942408de72492054c5dc85d11779275e8ea801f010a389403e805d0cf627844eb834504fe0a2419d8dcb0692373a4ebc67d00f2093c01883d907ba074c12582510c46446c31585811416068c036867f015e1b443f386c50ec6277c68583ef255a024c30289db09ee275c4ec842923eb37642b18e3493af16e42df8bd502a6275a712c2411c494756042867d00fa446c00f8a0b034601b46f98dc91bca0a244f0921d0dca017433d833f058a459c6ac919f1bc5276e340867b0cfe1004302809313b6054c5ee8bdb0b6e2f7a4edc67b13b547466ef8e031c6208ac01e8064810b007c4f0808522d34a746f9868d05ee445633d8b9c93c3034406380d31bda37f49568d24810b007c18b83450c4619f403e911b0c56160403c8a0b034601b433d867f015e1b443f386c5222a1a348b4824b049e094401881d307b20f74042815317ba2f6c2db8bdf0c0a4ab468589df806e020a042c3dd04a202bc36887e70d8a188c31585810cf619fc0428d0b255a024c30289db93c2277c2db89da9a17343c68f8d0b2377158c1139216a2d31a3400f86230cfa01f488d862b0b0219ec14b8dc90ac60bdc5ed511580f201b433e8df30496093c128803103a60f646e383dd237600ec0418d2c9b7b08ac50d407d899238f4069801f1c86282c0d1806d00ba19ec03e81551bd60a1405786d30daa1b5c3f487d90f7e1c4c372870b0e7636f488a8e1d067e0b1416f91651b6e368288ace4305fe1a3471e86810cf6147c6d091018a222f326dec28500ba19ec6eb8dbd1c3a0cfc19d82c50de936f66eb81cf050a068c03682ff0d1a090c186832882ab01dc8e6824f1bae008c01881c903a60a246de82270de215641d8923c80fb132471e80d3003e390c50581a300da017433d80b7083e0e6c03e8deb050a02bc36a86d70fb21efc385873b02aa0f0419f833b058a1bd46eb82d31c151bd68bc822b1c160d246fd41558992390c1428e3d034619fc17f868d06520d04301867b17be17dc15a8dfa80fb02fc05d801f0992390c50581a300da017433d91cd049e375c01681c903a60a246de80af044e1b543ec870b041e0b14096833f22ca0b1c70e401f8cfa01f400f80792236106c1eb83db1c6e0f741aa8e45080e034c33d85eb0bde17c42ac842722020e820a6c0d1081a1bd200fc07d1c7e39142028155003e37bc0a68e2f832e36a234ec22b054644548bc414d8cf617bc2ac807d1c7e1014069806d00ba0534710833f0d3a254c71b8b831bb6393c14081cf1a4308bc3784953880a0d6c1d0414d8cf617bc2ac840501a601b414180af0da61b543f487d90dde1c4c3a6870b16b60e8471b8b831bb63484727401f8cf617ac2f8807d1c8a034c00f806d00ba19fc03b91cd0496093c6ed82510046074c0618dc30556089c6ff827704f648e4043814d12a5055603e8e3f1c8a02ec05b841d1c6e0d6c8b48e2102aa37bc71791cba3a2474a383d1790e0e1aac8dbc7e70ab21c6c92385e69c5f017433d833b067e01f471f835b080a034c00f806d0d3a0e842ac85e70be238bc13c8dff23470d247094e2f880a02bc36886d30fce1fa43b187131c5d1a761628e3f080a034c036874d0e9e1f643df86d50dce02bc1408ddb05be36a46db916482ab017433d833f058a3914069806d239a093c6ed81c903a6370c113803b00ca1ae43f3869d002a05540a891b6a2d301f420e8e3706b602dc05d840501a6007c036867b03422ed46f78283015e1b4436986d50fce1fa43ec87630e261d341d085590bce17c4717c42707ba0efc1ef83e1048e38bc6948db184a2488a5dad1cd049e376c0e9828722d2370a12ac255048525ae6d880ae90f302bc36887e702af1d8c213409b84561bc203ec05d0d0219f433d867f02ae17ac03e807907ae026c1ed407d8cf6055c2f5801f00fa132402e86811c3a38f419d8d3102b2147c6d0851110f1056689883492345055e00f807d09921a04311862d083a106c719920b093645948ea848109ee147c5da407d80ba1a0433e867b0cfe01f403c841b07ae0f6c2f5809b804a0d7c8e580c280fb055c141896b0992068c00f806d0cf6459471e80e501a6102405786d10da61b543f387e90fb21d8c37787130e9a1c2c0ad807d0bd617bc2f88559136638cc5c18dd7058e073c10b407d9c7a102406980bb017e02dc20e8e33013601f412141578992068c036867d02ae056403c841b004a0f6a4b5c057003e0174340867d0cf619fc0ac828312d601e420d83d707b6030c2f5835f239747ec200496b8992068c036867b1c7a034c20480af0da21b543f387d90ec61d34385896b0bd617bc2f88559136638cc5c18dd71c823486117920c93671024069842b09e60e924b5c06d099238f406981a3081202bc36a87d90e9a1b4c3f487130dde1b443f3876300ae017405d80b7083a38cc04d824300fa056c06f8011073e11d4097409b8392004c0e783a12396375a03ec1730d0219fc128807d012a026c02783f680fb38f420486810cf619fc1fe8d2100fa2e9427b842482b313240d1806d02ae48848fa8a6282af38f42049194803f055c0a981591366007c6b4805d0cf625ac710833f06760b141a08de71b51491e2f882a2803f19fc00f80790cfa106c1eb868107b60d7c200802500ba))))) (q (q (q (ReplayFast.packedGroup 6 0x465636986d50fd21f64377874d24320e7a63ac41b0342101c00f806d0d0219f433f851f248e02bc1418287232a376c6e48d8f255a14441fe8d0f07c231d2923c41b017e101c00f805d0da61b543f487d90dde1d3490c839f074211d490e8d6b9ad615846ed84811aad35ae72784811ad5488e05f921d825e47de0d080bb00da00b406f80e9049e05840ae82ff23ed48660d0801f00da00441ad816105fe46528fac05d0cf619fc5c185eb1c360cec8fa860894cb19fc302862b0c4619ec6ea8df90b0208ac2fb8a64a42f02bc8f78120a423052c33d819723c23664905c2df067d47fe94e8deca3f719f48e5c07907b5299652f8a650b9229b28d1c33b0692383a8d0cbd517ad27868ab806d13c237ec6eb822b0bee48e28abc27f0512372a880cde11b9208ac2b192189b8f01640614dc39a4a4ab46f64a698c56188c33d8a6893d719ec33f840b13d630026dec067249e071a690c67b0e7217ac2f8842a97bb19ec2f785591a42391a5dcc315048529a62be85ee943707c4185829c93c301b405789d71b9601dc36887e70d72093c0e98daf007608c403249d780ee02bc36a87d90e9a158c4a9824f1bfa072404d49078ac6089c378487d845601dc0328037007634b49088dc68fa31b543ec870b1be601dc8e68ddf062e0d1402e8907044e072c127820f004600b416282c7025a35b2280c2c715810f061e08e33080a38d21e0c40d080e38f21ddc27d050e372a158c67b0cfe27aa0a8cdd51bd237e403b824f04560724108408586b60e7a03ec2c72491007e33e801f00fa021488d8e3702a21f441588e2123960d0e7288343050a105403681cf02b6158c1dd86f085631f4403681a105fe19f488d8e511c6e105414280af0da21f9c36a87d90e9a1c2c15880590dae1efc39d86d30fd21c4c3b18e4507820e842ac821d0442072416282490b920cb21e0c28500f219f41aa801307b209241ee91150b72109a158ce51050a38dc20a805d0c56188c6ed8581039e158c10b887d074a0b141638475026635a20a8c01f00fa394433e8085223638dc20a806d1bde27840a88e2103420ac21ddc22b1bfd0ac603c8bb4810b01f43e8801f00fa394471f8411010a38840a88def0b360ac41a1cddb180a1a8a158c01f00fa39440a88def00da052c33d815b1bfe08ac5348a1b0a0228720adc05d0cf6468c19d415180da017433d8077239a376c127833f051207240e982c51b86089c107870f0f221b6471780ae810b007c03e8e51082201b40d0828b015e1b4c3f486ef0e26021494e8def0b360bfc8d08249001e056a042c01f00fa3944208806d03420a2c05786d30fd21c4c6ed80851bde166c17f81cf0491021603e8ddb003e3944208806d03420a2c05780851bfe08ac0a885f71c89054614580af0da21f9c38d83430545021603b86d30fd21a8436887e70d8a01f403692ad0496093c6948251039200dc4ef807f0776054400a407da59e021400f807d13ae0ac471282851416068c03680af0da21b5436c87e70fb21e443b1874d0f822ee43518df70782387c2e8c5d10bee0ca42ed4bb9803e282c03681a3010a01f44eb82b11c4a0a1405786d50fb21d3436887e70ec60bec5dc867d22361a0433d91fb17ba4404194c0790cfa2f6c2db832897b701e433e8bda9773387c4ecd18b1c1d0ca6215842709e60f741cf835507b10ac60d1806d05fe0ac40698e490d1a19ec511805f12010ac61418239141602bc36886d50dae1f9c3ec87bf0ec61d3439d82b117721a341948dbd0cf619fc30289d91bf936f633d8bdd0cfa446c03c8a0b0cfe18145ef85b70bee37e45edc3a1074a0d5427991ff07b12ee65058283015e1b5c3df873b0daa1f643a686d10fce1d8c33e911b0cf619fc71d8e031c921744302832913b32f7c14d8a228563282c05786d90f221f0436b87bf0e7601644ec868d065a0ca416283411772016433f85dd0be20ad406d915704ea0ac24ecca0b015e1b5c3df873b0daa1f643a686d10fce1d8c02c867d223638ec72485d1065a0ca4162834113b22ee62ac822093b302bc36a87d90e9a1b443f3876300f219f41d089b306aa17c41ed80b70569275e9678085003e275c71282850c4619f403e911b0c56160450581a300da02bc36886d50fce1f643b18bb91b7a2764712867b2416158c17d8bdaa41737448ead26d1b9d2766385874d0ba227626dece251c3637546de8df89773007c505806d034602144eb8e25050a02bc36a87d90e161d3436887e70ec6188c33e807d223618ac2c086810cf647548fd82fb17b62f742db8bb92203367c28f9100a3f719f488d805d0cf6174470d833b23eb0d2470451d59c6a2766142805d0cf6376470f81cf0ac60cfc162821693af007c311867d00fa446c3158581010a068c036867b05fe0a0c4ec868d17b6275c06991f493af1a3450580af0da21b5c3f387bf0ec61cec4eb832c9a170d7c06d840093af1a3433d86230cfa446c315858117b6282c4eb85631a1637624ebc67b13ae3752685c67b17ba16dc5dcc56322e2363a4ecc9d913b7034c72449d99bbe0a0c311867d223618ac2c08a0b015e1b4436a86d70fce1f643df87630e9a1cec33e911b1c76282c4ec85d11c91276633d8bdb065a275e1058a228ba301e433e84ff09ee0e7c212835507ba0f62042c67d00fa446c00f8a0b034601b402e86230cf6) (ReplayFast.packedGroup 6 0x22a41ce815500ba19ec19d801f0d0219f428f815b1b1e376c2888cab194e229c0ac85eb195216e4120415b8e06017433d833b06920c5c00f861b0cfa188c0ad8e250bd6056433a88b3104622bc11790ee873b0e74454c15500ba19ec8d1439d8e0605541ce824100ba19ec19d83491b9e056e45886810a3e22a40ad48b180ba19ec19d83491b2d22a60368289015e1b443f38763003e19f433d85111956329c2dc9170873b017433d815506760d241ce8e0e8fa347b4057439d82aa1c0c20e805d0cf60cec1a4839d1c111c0e0d18e2e873b055402e867b06760d246e7815500ba19ec19d8349073a384a2e2c28122f10e760aa841b0176017433d833b069201b41ce82810e06382c1ad85c512a51c0e33d85590ac2179c154824b1be1171602e867b06760d2400f806d0e961fa43ab83c507c2378c9568d16873b017433d833f058a02bc36886d50fce1f643b1874d0e160e741d08013042d0e7633d85590ac2179c6d585f122e105561ce8e1f073a007c02e8155080619f40f88a0b1ca2105420885c5116107c6201867d14d2446c47d8e4482ab0e746ec81a100da0e740f88703068a02bc00f867d0cf61f4488d8e4902aa0bfc5e191e7178d055633e911b073606840368e451152055453148a980b6007c02e867d0cf61a3445980c302961a0406d8dc31b4a063c0bb89d28fa30d1400f805d0cfa18ac311867b0b0222c43e88563115232bc5e08cb305fe1a342dc8def246232c23e8c6d30fd21c4c37781a1003e01b43e8470380ba19ec53485eb00b648c46ec8ded050e073c5ee41f183420e7400f806d0cfa19ec05d921d068a02bc36887e70d8a1ae43818e451bb239243468bc705fe37b46e191c3049e092c01b8dc1003600b40e48251044e38ac0f8807f01fe05cc0868d4a8fa31f4417f81cf24bb2ee40af521d83420e74036841b083a38f46ec8e3506b60a1c05786d50fb21d341d08e318ac2391a6ddc74b17031fa43ab492980ee030a483c07907ad0e7600f806d0cfa0e744838d1f125238846e88e1b0346016c88d8e1d1c620d1471280af0da21b4c3f387e90d721d5c5c08dba9c63017433d85eb0bde17c491885591bca0a047274d1f8cfa1024202875a92530684483839d003e01b402e925d068a02bc36b87bf0f1e22c44948ddb1bbe1a3428385111b1d24a603681a1015e19f488d86d30fd21d5c00f806d0cf6347c49482ff178e17048b6921c925319f488d86d30fd21d5c00f806d0cf61f444948e309a3f1b4c3f486ef0da21f9c3b186b90342347a458c67d0c56188c33d8e371c7616043468cb3178e32dc45885b705fe32e49188de8a4bb007c02e867d0cf629a42f585ef00b617c42ac923124ba388c6e4525d834201b41438e4f815e1b443f38763248e08bc72791711b55491e05786d10fce1ae403280050de148c603b824b1c4f0aac0614907873a007c036867d0806241c7108e1b0346446c20e8e1d068a389405786d30fd21bbc3ab8dbb00220584184815c9b7745b41e28de507c24ab468c4b81800e4b2c032490788060e7400f806d0342241c1a280af170236ec713521d8d1a38fa718ce3f1bde0f1495683e11a512d6e36987e90e261bbc0d0806d18021f445ad8e309c4f19f433d8ddb1bbe2ff63468bfc9b7719f488d86d30fd21d5c00f867b1b7638c449481a1080602ec00f806d1c4d38c636987e90eae1bbc0d08403016e02ec00f806d18021f441e282ff07ba0f7c1f0815f1c6234b40b9804f012d389e5da8e3f22da37ba6ddc6d30fd21bbc36887e70ec61ae40d084031a3f007c03680070022018c032816102ba089c17f87d10d0219f433d851f25a206e46558ca70b7210aa5c0c01f0cfa19ec71b8dd51c761a345e382ff1bd2470c6dd822714a1241e0d08403017601b420d841d1c66375414380af0da21b4c3f387e90d8a1bbc3898757120e0f140038b5b1bd24ab41258d1f04a2020a483c287016e02ec03683dd07be0f847138d1f255a013c6f48b8101310e7600f806d0cfa18ac311867b0736101c4838a69068a16041ce8e211ba238940d18563015e32cc65786d10daa16e43f387d90ec61d3421584f918e90e761cd890714d20d14203806d03420e740574e2385fe2e3a6d3c68d19650e76203839b14d21b543ec874d18ea1b4c3f487570dde1b443f387630d720684311862b0b02007c33e867b0b820e7403c83d707b60f741aa842724620e821cec6810a3e101c1cd801f00da0e741d0923d0ac60f2c6ed8d8f0b6e45c22e0c6810a3e007c33e8e511b5a1f4428885c0873b007c036867d000e00441ad839d00c605746d081b9194931d61cd839f074a0d541ad91fb247a390a483c4070736007c036867d0c56188c33d89071c4237440d18c751c4a0d142c08563015e32cc65786d10daa16e43f387d90ec61d3421584f9074931d6203801f00da106c70e835b18ea254c2b08e2298eb1d2c3a687e90fb21d5c36a83c5015e0f841408d19255a3792483c407073601b40d08c75068a107c05786d30fd21bbc9238475120e02fc00f805d2439241e03681a1015e1b5c3df878f0da61fa437780bb003e052c6d38293176a470c12784811aaa07244838d56a48f1b543ec874d0da61fa437786d10fce1d8c35c81a10176101c00f806d0cfa0e7c1d28355000e00441ec806302c205741ee82ff084a1f440dc85631b1d)) (q (ReplayFast.packedGroup 6 0x68c4578ddb1bfe0cec19f822b06820b1415287071bdd0a9605d824f0496072412891c884470554036805d0cf6088c19f82c5054a376c6ff822b04f602bc92d88a6854b055415282390d7a1bd68c282811b951af6152805d0cf6088c19f82c506760d0420d815500da02bc36a87d90e9a1c2c35e83cb0dea375a1e5c06d015e1b543ec874d0da61fa43ab86d10fce1d8c00f867b06b6254c1e5839f0ab211d42f389f10be208f4215850d17b91af66fd835b073e37d4240919f1ab50a9602e867b04460cec1a0841b017605540368835049e092c01681d304a2229c455827b1bae36bc01d823100ca1ae435e87e70fb21d2438f8953054a22ce2ac91e4915702fc0aa805d1b9637ec6d9835b0076089c03286b90fce1d241cf8475090204bc6ad48a78176017433d833b068220d41258251083602bc36a87d90e9a1c2c45389f122ea156411589531bad229e02e867b067e0b1405d8dcb1b66089c90048358cf637846e4827b045602bc92391b70da1088e05d8155003e01b433e82231bb637fc710822b176a37bc193c2ff1429088e20d80bb02aa01b41938223049e074c41a8dd11bee36e413d822b007625aa41ac155003e01b433e867b07761ce605786d103e246543f385590ec6179c2f8842b068713e46224327883602dc05d815500da19ec97b80af0da207c43f385590ec6179c2f8842b084e22a41ee8dd11c3a37dc1f083df045648e468c8db11c31088e20d8155003e01b402e8de11bca09f405786d3232a1fa423a84810dde488c6ac415582aa0c9c201815b04461ce41ce432782aa01741a18326904719f433d82ff0d1a2f1a30dce490b83107471a4327864e05544ec832702aa4a7400f806d1c3e22cc6f6432782aa0174193834383424842193c32702aa4a7402e867b06860c5c19f82c505be170441191f5048201b46f7861b050a47ca411c5c10686055402e867b067e0b7c162833b23160c5c193929d003e1a0433e89d30a3e38945c185eb1b3e056428888a68b830d0c0aa8c05068628c41cd815500ba19ec19f82df058a0cec8c58317064e4a7400f86810cfa188c31689d30a3e126c7128bdd0bd6056415488ab047a20d21a1c32702aa0d0c2e088231c424a7400f8a078cfa38dc6f78e5122360bfc5238e3e90472e0c71b45c180da0c9c0aa834322aa02bc36887e70ec64a7400f867d104617045034823864e05545c18d210a22367a1a1c34302aa4a74710801f0cfa388c6f74343864e055494e8059003e01b433e834316e202bc36987e90eae17046f28e2517fa387403c8d1c8b831b5c3df878f02aa4a7400f867d0cf617043468bc70a0e0bfc2888d9086870c9c0aa929d003e01b433d85eb0be20d0c4118d9899170f8444c48239046364a1a1c155064e19ec2f785590bd617c494e801f00da1a0433e851f0686388c6c843438cfa14448b888a71c2d0c9e0aa929d00ba19ec1938317067e462c90882c505be0d0c38189d30481186e30d8da893a701b46f18285015e1b543ec86e51aba4a3c09e8d968e0710747044343864e055402e867b067e0b7c18b921123164a744e982410e060d0a5fec35b22d92ee61cf801106b604946b14a3182aa462c8b14343868637ba381c39b003e01b4311862d0e06126c14280af0daa1f643a68a310cfa19ec5dc49d3864e05548c58e130c5a0c9c0aa805d0cf60cfc16f86230736126c340851f062e484494e801f00da19f438189d3015e2f7411f8cb7194e13e46484bdd8cfa19ec5e38bbf09f22eca4e9c41b064e055402e867b067e0b7c18b92110daa1f6437289d31b42358c09e80e516b7120409049d38daa1f643a686d30fd21d5c193815500ba19ec19f82df067602dc05d8059003e01b41ad8953073e0f142ac848107ba0f842f391db1a020aa404c47038c5a188c1cd849b0d02147c33e8d911ab214442408c8a864f22bc1938155253a1c0c00f867d13a6281e6f28e1b1c4a446c5038e1c93a7055494e870316e201b40578327003e19f433d867f16b623ec6f782ff17862f1c2dc8603178923ee33e867b17f90c9e4578155253a1c0c5b888fb1c42055494e870316e201b405786d70f7e1cec36a87d90e9a1b4c3f487130dde23ec05b8059003e274c17f81610022003c1d082430ab2094419349d3a53a37ba47dc70302aa007c036805d015e1b543ec874d13a638945ee88fb1c092f761cd867d0c4619ec316849b1abe12045dccc91074a172464949d3803e19f4711916902a923ee02c82d7043608840168559026a11d41d2470382aa4a7400f806d083a22bc3818e1b1bd222ce17f8283015e1b4c3f486ef0e26057c0b0800f177122be0d081a31c411c0e03688af015e1c0c45982831c0922ce0aa929d0e06378a411c6810a22147c41148af8e06106c0aa929d0cf61b440f887e70ab21d8c2f385f10856384c20d8de31c0a22a600f867d0cf6465417f84f9178d1c0e20d8155253a01b438188a9015e43fc6cc48a98e06055402c81f10ab2088416b8d991b52354c24091948e07055494e801f00da1a0428f8703015e208c288914b1c41208e33e867b177e32ac653823f06463792381c15500b219ec36886d50fce1f643b186e503e215642f382210be20b1416b91710c3736dc6b441f18daa1f643a686d30fd21bbc4a983a1243238720aac15502b607c41ceca0b1c89056e2038d1e82ab) (q (ReplayFast.packedGroup 6 0x446c2c042a584560a922e0c201064e05440aa805d0cf60cfc1e582790e720b140368dd905be0ac46b285c11c8a03940cf83a68e730c9c1e5827900ba19ec100833f058a0544036822b22f21c3c3c886d9015e068c72243cb84020c9c0a8805d0cf60cfc162833b068237b403b91cd230e093c6ec8251039208ac13d91c88403054470f8201079605440aa801f05fe19ec33e8bc7178619fc30287391c910806100929d02a237b21e5c151079601b4193815504024a7419c80af0da61fa438986ef23fe387c0a88155003e01b433e82ff10ea05840af800f01c605cc121825104ae094c6a58d251b820ac402880b701291ff603b80af0da21f9c38d87d10de20b140e4828f049a094414e4703849a094491c43cb8342387a100c3cb064e054400f867d1bb2080470f43cb864e05446ec8ded1c3e0a1c03b824f049606840e4825107950c9e0a881551bf905460aa81510806101c205840505623002111c2ff058e2d2a100c22b064d07c633e91fc82a3055400f867d0cfe054430282230d4608040f885f7149a095611591d483e307c40aa815104461a8c1008a650e0e01b46e58255015e068c6ff425580ba19ec36a87d90e1609546f08077049e0cfc6d981c9058a089c10742558cfa446c6fd801f0b3630fa111c1550cfe054430281f1003e095438188af02a20d1412a81550cfe18140f8801f00da088c7128dd10ffa17dc4e9822b00ee156491c86f104a2448a111c151068a01b405786d10fce1c6c12a81550cfe181400f867d0cf6088c2fb834319722f1418d82a30456376a111c22300ee05441a2806d015e1b443f386b903e209546008ddf0456019403680af0da61fa43ab86ef003e00d40038003000a00dc1e2815d079634b41ee817304a20272111c22304a91c0e94e8b710ffa068438147fd8cfa389470d8de50bee446c43e470380da02bc36987e90e261bbc36887e70d724a740aa867f02a218140f8801f0296281c47d8df3256e20d21e5c06d015e1b543ec870b003e08ac8ba820f058a0a3a111c1550cfe054430281f1003e052c5038343256e088a1a1c67d0cf617dc3468cb884ab05540a88df71c0637fc00f868d0ff905460f8815500ba19ec0a8833f04aa0ac4169870284ab05541a182b100ba19ec19f82c500da10746ea8e37045609ec0d19263015e496c6f4415183e2055400f806d0796054494e82b1067210744578e1b1bd202bc17f86d30fd21bbc3898161001e09520a8c1550cfe18240a847498d521ea20a8c67b03e20f2c2f58155003e01b433d80bb083a22bc6ea8e1b050e08ac05786d10daa1f9c3ec871b0e1605442ac85e70be248e41518251051e092c16291791bd105466ea920d02a10f2e0aa83439bf2107415841f182aa007c33e862b0c4619ec33f839b079618140f886a3040216044e987491b96158c9158cae83e322bc1e588a9253a2dc400f81550cfe181441181f100da19f405786d10da61f9c3f487630eae0d0c7128de50bee2ff445684271a2238721a1c3cb11524a745b8806d015e1b4c3f487130dde1b443f386b9003e055433f860510460d0c17f8834868719f433d83429153055433f83cb0c0a07c41cd801f00da18ac31183450b0222a405781a11c4a274c6fb48a98736188c3158581068a19fc30286d10daa1f9c3ec86b90e9a1c2c63a88a913a60a4c02b88aa93a717dc3a448ab88ea01746ef829304560194002820f058a04ca454c39b0c4618ac2c0867d0cf637dc6e58e031bfe229e346856319650f2e0aa81f10561088e00f867d171d07c60aa822303e21a8c45783ca90fb38742cd8cb48797007c0aa8223253a07c4351867f0c0a208c5b8806d015e1b4436987e70fd21ae4377871307960bec41ac01f00da19f40b08bc50006003c03282950485208e33e867b253e380c5e18bc70e7316e45e243cb8cfe181433e867b1bca37841a1cdf30bee38e465c41f18446017433d81f1115e482c8e941f18836088c94e839b02aa007c02e867d0c4619ec31681f106760cfc1a082c505a60b7c24d8343079609e435e8c91047e2eca1e5c15500da02bc36a87d90e9a1b945dc86bd1c260f2c8ce46bd9bfe12046ad4343873637bc6f58d5906b6459c24086eb0ea60e7a0f8c41b044602dc05f80bb02aa007c036867b0d7a4bdc05786d10da607c43f387e90ab21d8c37785e723b617c4215842707ba0d0c71f8e2107c20bfc694815f02e6025a1a1c6d50fb21d3400f867d0cf622a470e835b06860e7a35ec41b04464a740aa801f00da19f433d8de51bde378413e873884470e6c0aa801f0c56188c33f82230c0a160435e81a1034638943a485f71bfd1d2633e867b197232d42e48cb08d7b0554111870700da017433d80af0d7a1b543ec870b0e920cfc10082c524be47523a4c15504461c1c35e8239003e1d2441188351bb5208e1cd86230c56160433e8dcb253e380c2b18bc08e9308e40aa8707003e1d2441a8dd11046377a41ac06d015e1b4c3f486ef0da21f9c35c801f029608ac92380650ac6000c71292b702c11d266fb88231c051c1e1a2915704011af633f81550176052c11187070496093c0e9827704a200c403680af0da21f9c35c87630d7a1d244f0887d1bbd1d2633e83d907ba0fbc21385f723a11c1e1cd86230c56160433f8605220237ca35ecdcb1b6646ec701422382aa017433d82230152) (ReplayFast.packedGroup 6 0x55c05d867d00ba08140b8802d049e45ac07580df21fa034c20183bd00de02bc36886d50fce1f643b1874d0dca2f6c6b492551a990ef605d867d00ba08140b8802d049e45ac0698403003e055c02f90fd01be0ef46f745d3834a35b46b183298b3635620adc2c724a901f687e862f0c460ba41cd862b0b0202ec33e805d02e200b4127916b01d6037c01780d30806007c27a862d02ae107c24d83d907ba056c03e814f00de02bc36887e70ec6109c2128511065216dc6d643298cfa19ec65984f9191d056e00f81570736188c315858122d619ec7288def1bb635a46a6806f0ac6073c16381390ba62de203ed16b01a6007c27a815b074e01bc05786d10daa1f9c3ec87630e9a109419484f31ada01f46ef43a79be6158c6e4415b8736188c315858122d6034c191806f02b50c8e33d8df31b92356434682c716f1081600f8d89040a4a746ba8d850d1a0bd488a4205803e36241cd867d0c56188c33d85811ae6158c6c28da7003e36246b985630736188c31585810516034c201867b02ae107c6c2868d1172056e05786d10daa1f9c3ec87630e9a2f6a0a8c01f00ba1a0433e92cf02a235ec03a91a902e200840758205003e49946bd867d00ea01740b880eb1a7e04e455484030836107470e8e211c360d6c43a4151803e0174340867d02a222ac0a8815b003e0e9c19186c71a3e1a9a363c67b0bd6007c02e80591706371c8988d7f055605b2353c67b02a217ac2f7855902b64b3c00f805d0c5e188c534805b246244c40ab815505d243f46b98d87050e08bc68343238cf617ac1cd8407064629a21d3c6810cfa19fc03a807300f2340c1fe8c8b1b010c8e00f8157253a01642f892cf00ba371c89882ab02da36146ee8d6e82a3056c967801f00ba19f4311867b0c5a02ec201841b083a055c35381511b06391471e90fd02e201c46b2849b01be12046498bb306460e9a353c01f02ae107420180bf01764b3c02e867d0d4e35fc037828321fa05c40578d6101be03ac36a8d450fb204e4372811f0eb60b1c6ea4151803e055c20e841b080602ec0ad92cf00ba19f4311867b0c5a05441e58d811c7e01bc14190fd02e2358c24d80df0902324c5d983a7864249220a8c3a7253a007c0ab8403017e02ec967805d0cfa054487e8171005a037c075821d0ab2254c02f874f05061efc6f78d591a721b9c1e1c48123f1054603883a7253a007c0ab8403016e02ec967828d0cf635d4141815100be02bc1ee83df07c215643688d7d1a06179c3f3804f01321ae41548d8724f21b1c11a8064874f007c0ab841b080602ec967805d0cfa0f0c6eb83cb1b0238fc143806f074d0f0e00f8157080602ec02e867d078643f40b8802d049e21f414188ad850e372243ec35b00e24b3c02f80af0daa1f643a68d6b073d0f0e00f815708064b3c6b9828700be15846c3415ba59e007c02e86810cfa056c6bd8075235205c401080eb040a007c9328d7b0cfa01d402e817101d634fc09c8aa909ea100c20d841d1c3a388443e8e1a82b74b3c00f805d0d0219f41e1815b1157360c39cc075235205c401080eb040b22ac061415ba59e0f0c00f805d0d0219f4102815b170635fc03a91a902e2371c07588aa82b719f496783c314d2446c102867b0bd617c42f7855902b60a0c037801f02ae347c05786d10fce1d8c39c8e4f1bad1ce62f892cf003e13d41df8426840b19ec96783c30bd617c42f7855902b60a0c037801f0cfa101c0ab80af040a1b4436a87e70fb21d8c3a689b3084e361471f83dd00ea0f5a1e1c01f02ae107420d8403017e02ec0ad828300de017433e80af0daa1f6437283c30eb61ce46c18e4521fa05c46b280df01d622a624091f91a951d6e00f805d0cfa35fc87e81711ac200b406f80eb1a8a04e48ae811e8e73007c02e867d040a360471f90fd02e2358c06f80eb090247e46a343c382b601bc141801f02ae100c05786d30fd21a8420e841b01760f0c2e08dd90e7238f21e1c06f003e13d402e867d1afe37547198171039e0f0c06f80eb002a00e46a245c1803e055c20d84030176017433e82051b0238fc6eb83a7a1fa05c46b180df058e0e9a0adc01f00ba1a0433e875b0b824a746f68d7502b601d48d4817101d622a46e388ab81b6064a454c01f1aea43f46ac867d00ea01740b880eb1a7204e401c84f5083610741e58def0d4e21f61e18875890220d6031839f104746e435c439d803e017433e8d7b1bca01d41ce45c18eb6007c02e867b0b8229a42f785eb00b60e6c2ac85f12462298c6f68dc900e2101414381571c9d17063ad801f0176106c20e85c10d4e0f2c0ab82870e711d6e06380d31b851ce60388403003e02bc36a87d90e9a08146c18e451c6243f49048d648d4f007c02e867d1afe0e746f445c1803e017433e8d73073a37221e5c01f00ba19f46c08deb073b480c0b84205803e13d41df815082af06940d48d6921fa36120a8c0710cf6017c05785590da2179c3f385f102ad017e038921f12a5007e0a880d101a637f400f8151019e22c200fc15101a6031c068801f0cfa37f470f8dc305fe28540a8801f0cfa017c47b4155851e08120a8c15502a1080633e875a82a308040a8839c864f1a9c71a41558402055412ac403056108060aa801f064e08042e082410d461c1c1e582550cfa18ac311867b142a294452585c9047a166c2dc8a492452)))) (q (q (ReplayFast.packedGroup 6 0x8ac14f91750b6e0a3c3788215077e00140e582c7010635541318d0082b7356c69d815b1b950a6633e807500ba05c407580df005e008487e88ab0dcd0a4e00f8d89064635dc6c08d7f1ae601c420881570456034403b801f09ea02bc36886d50fce1f6435c871b0e160a4c6a882c70fa2083c2db81c90e050a4e11580d100ee007c149802d049a094414f85f71b050a4e02e805b025a0b14107800500c9026e0a6814f003e13d404d929d064643f496b85d322d60c8c33e807500ba05c407580df21fa0e6c6c6801f09ea0a6403880af0daa1f6437283250652166c14991f91a9d0ca669c83c31bdd0c961948d6c853337ac6b18d471c7e01bc09c8481242d05466fd8de10b36380a04dc01f02ae05341a2814f064a01d487e92d70cfa01740b880df01d60e6c6c685c1015e1b543ec86e5077a05340a78345064a43f42e0867d00ea01740b880df0c5e188c17492d70736363404d81512366094414c45c18c5a188c1cd849b0c5616040388e431ac638fc91e848111490a66115839b0c4618ac2c0873922ea48e42b18bd506321f420a8cdfb24de356c35e80712491026e19290fd25ae0e6c6c6815105321d6c6fd806f039e48f404d43d7849e1a9a192c39b0c4618ac2c08d8d003e19ec33f8d89064635dc6c08d730ac60f5c3028d83234217dc1928cc887af01c400f8d7701a2275a1d3cd61074e35121e5cdd71ac6351c11583a7858e04e4560415186b6103403883bb0cfa01d402e817101d6037c87e80af0da21b4c36a87e70fd21f6435c86a10dca1c2c0a883a7077b355c69b924523f10e9e33e807500ba05c407580df21fa073c00a80391a7634bc11582c722f1054633e807500ba05c407590fd1bc234e46ac83d71b9105360a6814f056105360a7801f00ba19f405d80bf08061074967815702a243f40b8802d01be03ac1278339029a37e47198d611a8a01c409c80af0da21b543f387d90d721b94902811f22ba37520a6c14f017619f402e815102e200b4127833901d643f400f8157017e0e9c10e855902990ce697b83391bc105361de8e471bda38f46fe806f02990e9e05d867d00ba053c0a88171005a093c07580df21fa007c0ab92cf08060eec1e5806f015e1b443f386b9074e4b3c6ec8d651a9637f41ebc13924090e9e0a783bb003e055c96780bb0cfa01740a88171005a093c87e80df01d60f2c037862f0c460ba42e0835102a9054600f8157259e1074201867b1aee36046c18d851afe09f4038805f015e156436885e70fce17c43b191711add053e00f84f500ba19f40a8814f1af64994712807502e22aa401780eb1a7e04e41d3806f050a166c70e83db08064b3c71081a71acd0e9e1ce814f82a20174340867d0cfe053c1d3929d064e0c8c03c83d707b6342c6e343a7829e007c02e867d074e186c03c911b07b635fc01781708c370e9c0a88345029e0174193861a8dcf35b46f98ddf1c76069416381cf083e1b9c3df870d042e15641d848ab8cfa01d402e817101d6037c87e801f09ea01c4208859b1b9234e46ac8139058e047c37387bf0dae02bc0678d908eb7007c0ab867d00ea01740b880eb01be43f46f98e51083e01bc50586e70f7e1b5c4ed80ae8c37007c27a805d0cf635fc6c48d731b020c8c02d80710822470c95692311ae2340c0ab8d850396089c063868d0de216dc53643a78c460544315839b0b020d140a7801f00ba19f433d8157074e0ee403c83db005e0d548a78d891b0a48d420a868d074222e43a687d90daa4b921d3c14f00ba186c19383a68e7319f403a805d02e2037c87e801f02ae35b41498ddf058e276c924461b82a2007c0ab8345029e017419380d30736363400f8d891ae636042b1805e864f1a0433e87388647007c8c9414f82a2007c27a867d029e055c191929d22d61d6c30d8ded0b360c9a3adc0bf253a0e9c87e867d017601740b8802d01be100c10d82c5259e39146b28ded090201bc92446c79ab2379c6c843a7803e360a191c01f029e055c05d815100ba19f41a283231b0643f40b8802d01be03ac1278bff259e1a9a191c62302a218ac1cd8581029e007c33d862d1c92360c6ec8e450ac643f43468d650936120464f42998c4618ac1cd85811bde0e9c191414f880602fc05d8151003e017433e80d3029e055c363929d22d60a6487e8171005a037c075821d0eb60ee488d8a631ac23514037813910fb02bc43ac21b0daa0b14517475b8ab24a748b5801f02ae034c20184f50eb601bc05786d10db21f9c3c886b90f8221d42cd82011c821a342f985dc90eb034c6b68d4f0072481a3adc67f0c0619ec6f98def1be21a342f98c6a8d8f007c0a7815702a20d1406984030176017433e829921fa05c401680df01d6093c35383b92236298c6ea8d611a8a01bc163813923d11a9e201801f09ea0f2c03780af0daa1f64372841f0b36375c6b1815b1a8d107e6b68d4f02b6377a1e5c40301760f2c6e48d5900e20b1c05791ef24ad0a6606984030176007c27a867d1afe362488d82991b02470c956824b00e235c46818251015e00ec1f0922501050ef606984030176017c1e58d631a8e081603780390272359a0a7c151040a43f403e80bf0cfa02ec02e8171005a087410d82c50ab2093c8b580d30806007c0ab83bd029e01bc05786d10daa1f9c3ec86b90e9a0e8400389ef00c50ef61cd841f003e) (q (ReplayFast.packedGroup 6 0x1324288850508ea488a00fc15100fa080403e805d0cf6053c0a680790136029c04f80a900fa007c02e867d0cf635cc6bb81591aea0cec19f824f06820b1401882a507b5056604d801f1aee35cc115867d029a446c6bf83b9014e02ac04f80a900fa056412092350d5648320acc0a7013e02a403e805d0cf6106c19d833f0bd60d0416285f10d3905360a6815180fa017433d814f86760cfc1a082c50cfa01d402e817101be46a40b990fd014e053c6f381a71b51053e6a9819d1ad1053604d80a7013e02a403e801f00ba19ec6b98d770456053403b9187049e094419d833f039245fa0a6c22b003e3604053809f015201f402e867b064635d419d833f06820b1434e917b0be21c3c2f585e70f2210742ac87511b06254c6bf40a780fa029c967814d029e056c351414f80fa029c967814d00ba19ec19f82df058a0cec1a0929d00f219f40a791a902e20854193817301be106c36382850481053e02e807d259e05440a6c0a700f2017433e809b029a05c401783db0806106c383814e829b029c04d867d223601f400f862b0c4635cc6bf8d77045609ec0a682410b0210542b18d07104a498a053d2cf00fa029c02e867b067e0b7c169833b253a08141a9867d02b201d402e817101be46a40b9807d158a19ec19f82c506760d0400f84f50d0227bc3638193047e08ec47b88db01260aa428f88f311fa27b447c415980fa017433d833b003e13d41918d7504f208fc11d8d77051e17ac0ac82a9105d0a3e6c18d6f1aa21a04311862d083a361424d851f25ea35fa102c07d014e017433d833f05a60cec1028353042b19f403a805d02e2037c01691a902e601f433d833f05be0b1419d8341253a016419389ef0d8e02dc201806f235a02bc43a8d52840b01f4053820180ba054633d833f05a6007c6bc40a780fa18bc31180a702a243f496b81f1a50e2d041a482e682a3033c00f8d6e814f01f402e867d0c5e188c33d80a706760cfc1a082c502a201d487e91a902e20b9c0b9802d01be0d2412786f50d8d054603e805d0cf60cec00f8d7304f62dec6bb40a780ba19f4053807502e200b412781f1013601f400f84f50cf608041208151082a104492585cb0b76173c531822b144608f4914420183e2100c04d82b083e3029c0a7c67d00ea01740b880df005a46a40b990fd00fa19ec19d833f049e0d0416289ef0d8e01bc05786d10daa1f9c3ec86f90dca070408f8d52814f026c00f8d771b0235cc05384051b05029e115801f1b0201c403e805d0cf602bc93186d51aea1f643859237067d026e03e801f00ba18bc311867b06760cfc1a4924d05cd01f600f805d0cfa053c03e8d7b1bee499403a90fd02e24b5c016802f01be03ac04d8e1d22360f6c1ec8e1b0806106c1ee839d049e2dc47128e2100de069c14980ae8137007c03e92651af619f403a805d02e203ac69f813901be0084016814f25ae13d4038809b1ba24a746f283390b3638940f880a710f907c6201840d1706386a04dc01f00fa499404d80a78332366204dc14f00fa37dc00f92651af619f403a805d02e203ac69f813925ae481435c87e70da209ec03880af081e388203ec14f003e026c03e929d0672056c0ab867d223601e41dc801f00ba188c33d867f0c5a029c60081f11afe298c06890fd02e201bc01783db07b2100c1ee80af1c6a1814100849b0da217dc1a1868d0fce32843b184f30851029e33e911b00f20174311862d051e08548d4817125ae00bc06f80eb07b60f6420183dd0936029c1028293015e0a660378d5910c637ba149c6d10daa1f9c3ec87630dca0a4c6b288a91c890a4e2fb8426840b37cc6b682051a9d029e0b9801f09ea19ec6ff8d5b0d7a34ec6f08e030d1a029c01c813900de08f49498ac70126344a10ac01f04290a3e00f90fd042b35dc69a8d8901a2105405786d10daa1b643f387d90f221d8c3a687c1003e362420a8d7701a219fc6c186051b0a17441a1415b88360ac203ec01f02ae053c1dd867d0136446c03c83b9003e017403e81f11afe375406890fd02e208ac07583a680fb053c04d83bb029a19f488d807900ba18bc311867b0c5a056c87e817105d200bc1ed807d1aca37647248e4509360b1c346848116e5056e1dd814d0772007c6c48d771ae648d420a80d10456491c355800b0421053633e911b003e017420d922123f600bc1af914f1afa35dc6bf8d731a6a00f4068822b00ca1ae43f386d1015e101c6c1409b803e13d40a6815b253a0c8c87e85d3029a056c94e83230cfa01d402e817101d6037c016814f25ae43f48b5809b042a358c6a38deb027201bc14780af080627ac71e428f80b221d210ac14d02b64a74191867d00ea01740b880eb01be00b40a792d721fa007c27a815122d601c41478215015d0a3e00f84f5253a0c9402c86d50fb21b94147859b22ba495a147c6d10fce1ae46a780390272018411b8e5282b7007c0ab814f029a026c1a282930cfa01d402e817101d64b5c87e815b079607c20adc14d068a053c04d829300ea43f496b867d00ba05c401680df01d60f5c317862305d20a640ad82158822300a0add1b304a201c433e807500ba05c407580df235205cc96b90fd015e1b4436a87e70fb21b1435c86e5083e056c10a92e71aae34dc03f81391a1e01841319116842b01c405786d50fb21c2c36887e70e361b14128801f09ea) (ReplayFast.packedGroup 6 0x4c602b8130825f015c097446f8c76153a235c63b0aad107e31d855287b718ec2aa43d78c7a11ca1e5c63d08dd0f0e31e846a877b18f423843bb8c7219d21dbc6390ced05ae03a816a82d301d40b4416f80ea05ba1dac67d09b50ece02d83b2875f016c1da43a780b60eba053c3b9014d093e03b824e8747007c91f439d8caa450a1a2c36522150d0e00f8cf68673007c67a4329803e33ca192c01f19dd0c8e00f8cec85eb007c67042b1803e337a152c01f19ad0a5e00f8cd48527007c669428f803e33e212ac6fd038108ee02b91968447144c6de42158b5a1a220f8c1f102ee05d477c41f19e3205ec7af417184fa03541a3829c82db16c41fb406989fe13f4034832c82b3016c1db4155a3d6053e3c8873c814f003c3178623014e43f40f840a7801e029c939824a815f1cfc3ae40a784960b140078071257647840578155058a053c007867b06920cec05a92bb23c201c400f8ce119ee338c2078281039e0abc1288245014e1c4a0a7c0af001e4aec8f08071029e05568e192ad230e094400f8cd919ba2a9466f8cd301ca01040bb80c900fe057436287e70dd9053e007867b06920cec95d91e10172007c6708ce30502166c10a8cfa815f003c33d83490676030495d91e10cfa355c6a88d53074635a48b2840f029e02bc5fc83031785053e00792bb069235448b28d530d0219f4956818f1a0205dc4d28303132d02be038867b1ab20c9414085ef1aca156406b9181042d003e125801f19d6007c678814f02b24a7419c8351001e01c487e801f19ca476466b8cdd034a0d1c0b68cd501c204dc67b840f015e1b4436a87e70fb21be437281c7023e048416284f302a905b600f8ce319ca19fc5538cd304e6095c17a8a8e82b3003c87e862f0c460ba40a7835105d9053e011800f0296056449d823b253a003c00f8cf119c6053c2cd8cfa82b308ec007801f19e2053c67d801f253a338c2cd8411050633740cd807119e6027c05786d30fd21c4c3ab815902da09441228013039a0f1c66f83e1245e334a0acc6d70f7e1cec141801f19ba066c162834104460caa0a7c01f19ba066c038929d00b201d433e867b02b2053c2ac85ef043a030401681708497007c674423b8476008a121c181038508ee00790fd0c5e188c174823a847f07b487a423b829624ec87e8075003e19f433d8ce119e2337466b828700e2066c163821519f610442cd8ce32366470c956825119be334c0648041023a0efc5bb82238d1a33da10ac071003e33cc04f8405015e1b543ec870b042a085c0e481cf049e338a10ac01f0cf615642f7841d19f21584677400f801e0532102c01f1549056e94e809a814f1fa436980a6829f007c671809f19e633bc141840506b64852007c01f19d6003c94e814e82b310745c1400f829a008c0078159003e053c67081bd02ae056c00f8aa519ee1a3433e867b14a24a9c9284201803e33720dec01f19f5056e03b867f237e092a0acc00f029e0eec0d0806d04aa055c03b824f03a6092c128801f0cf6338455291d924a21ff4459923882af007c67241518dae02ba0a7c01f02ae338a007c14d003e33ac00f800f19e101f603e870e814f027c057400f814e06c400740a7814e470c956806d003e33846698cf719e6337404f8cdf050e103c1f0814e814f029c1cd815102ae1a0428f867d0cf637b46c882971bde14445ba8cab06422efa0abc2ff0d02147c00f867d154a33dc6798cdd0a222efa0a8c00f0d02147c095801f154a33dc67182ff17b9029e011800f018229a4053414f8082489a007c00f029b007c66c400f801e008e00f8cea801f01b4011800f00ee092c12892ad2386068400f8cf1003e33ec208814c814f188c3158581003e19f433d8ce119f633bc55288a719ed008e00f8cd9001e008c20e801f014e33aa011c077049e008c33d92310bd5029e03680a7001e01dc1258251255a470c1e0801f19e2053600f8ce119e6337c669828700820f84066811da552020a007c00f014f22bc0ab8d7a80fb1e443748124801f007c66c800f013618bc31182e9003e19f46708cd719d62a94111400f8136003c03e9191139501f600f867d19d633c467d82ff0b362a945e1405d803e33c2007c01f19b2026c00f800f14d233dc00f8aa50d02147c00f805d05fe33aa02ec01f0cfa2efc5ee848b19ea143c679400f813601f469a8403083a0174053811d001e36a406b8e44823b38f406b8da0801f0bfc340851f0cfa19ec264800f178e2efc3f484f90e9623dc0de80851b3d029e70f80d71b31003e38986ef09920bfc007925c813f007c66e80d719e5026e00f8ce280fb01f414182811ba101f64568de480bb100c05b8d35015e1b4436986d50dae1f9c3f487d90f7e1d8c377870b0e76017404f807d058a026c4e58d7b1b02360c6b78d8502aa14441df84290be20ad204dc403015e1b4c3f487130dde1b443f38763016e0ad415785f104a2029c17f8e1f1b3245c4710407d8806107405786d50fb21c2c03e8403015e1b543ec870b0da61fa438986ef083a02dc1578251014e0bfc04d40a78486003e00781cf02c204746eb409f803e027c1628cd9003e33ac02b801f025a2a948fb409f8682107404f8dd300fb35cc03e8d7e813f107404dcdd11c3601f600f81cf042e158467c405d8dae1efc3c786d30fd21bbc2018de51bd635d46f68def1b22))) (q (ReplayFast.packedGroup 6 0xb2a457c8af04e9343e2d58272916710344594d0b802e00a40fe46b18d621fca683c3051015340e27b84cc9a0301e403a844508e533ee01b806325221c1a1dbc657076d33e638187f299ef0c4c4214cf5a43e0e7a679c1d9043933c611a853f147133be9718ced903a047a675c04f013133a60ef81e10c6d3396037827924cd338e0e8821c99c3158c1d24cdf87aa472c66ec4e116e53366038840f0dcd335e11b907699ab012c6644cd38a1e1422664c0db04c2026265bc1ad02d132ce3248690995f10741d74cab9e5200fc7ca4ca18b1e151c64fd0f30cd5324e1f083df1de932462fe8c8b8d661f8a63acefd02823b8a123c6cd048d301617683b69047107426c4569880e208c1d2436986d213642b483b08edb166c3b64c0389920f12600c05102252ffe07080e51dc92ff602a803297f314cc3318636848b09e40e6825304892f762fb82a297b706ac0788134958f10645634bd5833247cc0914bc7835a0cda369c6d30fee1e1c35e85b90b3e182c3474bc384d62f0606d8098977f13bc049819295f32be41888aa097732bb41888a98976b149c2a14b838daa1fda5bdc7730fe52de6272868896ef13941e14b758cb20eea5b9c44509a9045e07581688223045c00c811096e316e43484b558c72450c5a0c6230d112b2621f83c2958f0d941d84aa98a822a9637787b68733169c304438f871e00741cc4a8f8c561a22536c04f07de29a61af839094cb450c31284fc8a2f13dc28b4a6389be10fc2364a518ee21e7c2a0861108a9293631d8688949310fc1de4a478cca126a518c43d079528be3b9845486c318c427e846f00aa0d841c84a15887a11b2505c38707b5168e2dc85a2940f14c401949f189ee133a4f7c06d00e213444f6c431227a1e124f5c5d30ec927863ee866c93bf042c1de49db8a6214bc01949d9895611541b8840093af10fc23849d380e201bc2d1487f85520d4242cc859060a21fa4e5c2a90c0926ce0e9824c934b01c403589a491fb01c403788fc8fbf1f7c3db49a588460f9a4cbc7df0cd923f629485a486030ae4190830089a310c426848fb803207da47cc35d074d1d263a4856691ef013c04b432d85fe0cb2479c05103f9236e479819f11b523ce4798fb7034e400a479c1a5034206a47dc48db834606847f148b9a4761d2a459c35b11630e84411c82300c91b7624086dd22220492457c63b03f922b627481928faf00f41d0882300c5011602287d6915722ac74c80c71e3122ae06780c91cb922a62228470914f06ac0788168914b16c41ff4889816e17aa3e0c7c105651ece03f87b3038521f60d5812c90eb0694163811e8107033402183e501051db612981cd0ed915be2b4856f0c6d218e29b8636904b13ac31e86888ffb01cc0c847ef89da1a221b3c36906ce18da3f6c06f050646d2339c67304211fae1b183908fd310f41e147e78bc613623f0c4f303851f660e58e2b0ce6083a3ebc1e9020d1f5620486e68fa7197426b47d1806e0f94031929101011f3e1a483368f9b20648d747c3835e0d2416a83368f270a040e7806f243649643c947c18b521a223dfc5ab04e91ef61ab839e8f7315641d847b3a4761bea3d8d24f03851ebe1f280808f5b13ac23647ab872600c40fe47a786ba0e423d1c03107251e8637386db0d721d4c0328007073d1e6e31c86888f331b9c8d74793841e0b1419b479184da1a223c7c4eb0d1107fe0eb81fe8f13107487d477f86ae0e823bbc41d01851db613c8ac904891b2e07281970d921b2c8f88617023e07041628341066d1d861ae839486c70d8c1b086368ebf013413683f501311d760d186e68aa7018440e85528eb7197426c47578daa14523a0c27b044a1d023aac11309da063a3a0c0cb0082096c3a0474d827a154a3a3c66505c51d0e20b8b548e8301ac8e7411d80d6047202fc40d00bd1cfe0cc91de8e7b01bc946473b81a6109239cc40922e11cce13e920e8dbb103c90440e381c61b72396c06b25251c6602d914c8e27014488c470f83323672385c40707411c1e03589de8e0b01440fb408380d6020a122c06f04890576036815c82c301b40b0407f80d601fa1e3c071078d057e036815e878b01c41e243c980e20f22040c06b010109260378248848f01bc12347038fc21f4a37fc7e10f551be63f0877e8deb1f8439946ef8fc21e82376c7eb0ebd1ba63f587188aaf1f642ab46df8fb21b7a373c7e711111b963f387bc8db31f9c3aa46d78e821cb236ac79b0f311b4e3cd87888da31e6c3bb46c78f361d8235ec7cd0f711ab63e687ac8d4f1f343d145c18fde1702352c7ef0f651a863f787a68d3b1cfc3e1469b8e7e1ec234cc73f0f251a5e39f876c8d2b1cfc3a346778f221f0233ac7910f5d186e3df878e8c2f1efc37f45558fd215522e9c7e90e8517463f487048b9f1f5c30b45cb8faa185a2e0c7cf0c2d005635680148aaf1a9400a45558d4200522a9c0e52335154632b87ec8a9f014488e43d380f20f4a04ec07301390266039809889fb18ec2a8421b80b2086a1eac07907a90f6603c83d8843f016410f421d80b20872110c0590441093603b824c89eb19ec34d44db8cf61a5a26cc67b0d29135e33d869888db18f423644d58cfa1352269c67d09ad11ce33e84d888e319f426943b180b60ec2096c057025904ce02b8132826b015c09a409780e6025a04ac0730129) (q (ReplayFast.packedGroup 6 0xf126bac0db1c6d00fe01f8e1c9ae713bc6f648b5835e482a44fc0f11b2122762c18bb490fb03c443e4707818e1c1a44ac06d0cfa01c46c0911b1afe01bc6ba929d1ae648846c4862b0c46225244dc67d02de00bc8d380c1239606b4007402580b60c9401283429063158c355481b903620c442448958ac6160442c4831862220c42d5889490ef108c28a483b86160c14433481b9092206c419c3051101208641c85af1169206e1828311103616bc416481b860a206c038806f104216943dd86c7134a21dc343851e904314a443d481b903616bc2d688329037206c44d85b1062220da40dc81b104222742d48311107522764108833862220ca410c5ab0b62227a40dc311103616c444e88fd0a521edc3778d071041206e41c88fd0a521edc377881b1a0f07b46834ec58c4e450a6bec3311af93afe016801903f93a9e0e8821e9d1b1b9c006839e84271f7c33640138026084a743c6330af939c60cc813d0a0139862ff8c8b0cdd207640e80629caf106c2f446ab80261aaa5ddc1cf1775394e32e84450921394602881149c9f13942364e499c8e31842db8c669c8f16fc2dc8c5a9c8b198c29685769c87390c2c485951475390e520858b18bd390662b8595147138fe0e58287041d38f621f84d492db14d401943c586b20f7c1e2495d81e229724a7c94f12ba258c0f6896c92bb07a40f5897c929f253c4ae81ef12a138062748e009c7706bc19e4e398b7e1a443f986f50dfe0b2430985669c6f0984027809493d70f9402180cd080e0d5c4f587bd0e96484c2e9876706f612b421249eb87ca010c06684a3094e0dec4f58424990f128c25384a9190d35b632185271ada19aa6fbcdf70cd538d627781929c6713ac1de4e318692182235bc6b70d1d38be0fb83da9c4b49fc38b8ce49c470b145e34e21889e18da5adc1a716b50a7e186829e9c3b05fc70e4e1f80de073c2aa4e1d8192020270dc46f0c620ef270cc4c509862286275843d077902fe13d8e18804b02fc05e805b00ae0094010862d0c4619f415291fb229e126c2408205114138661408ebe9c2f04f43d880609c27169c707c52d08dd382e3f1866e9beb0fcc6fa46af8d5e10a2704c24b0d11381614786889c070a0490647d9844e1f62700c5ab0d1137fe92c82109bfb380404d4dfb814e01726fcc7b11c5537de2e087da9b6314b427e457f9b623aea280c2870a0115ee2bf86250af537d61fa86889be737cc7fa817b1e2d37ce0bf81751e1d37c640c811e9bdf19043474bd5858e0a1c5ea4ded8b62024c2004deb86b60f126f4c4df0d1122c64588e631caa05dc73048b1916239640bd8e8c916305fc0ba8e568027004c00288b09bcb0f741cb4de38b4e11ba6f0c5270a81377e154835290d30c144344ddd8b5e444a6edc65905d60eea6ecc5af0d11375e081845a9b970adc6e547d786ae1f5a6eac225044e3b126e9cfcd1d5204f48064dd19faa04f480a4dcb8a4e2ed4327918c9b93195c8a14dc38ca6450a6e0cecb027e3a026dec1371d0136e66dc813d02863cf26dccf5902723f0203ec07d042d36de74381371ce136ce23286888fef1fdc84590810aba42323fbc7f7219a157c86747f78ac2158c87147578eae1fda6d8c2251d8d36be09e81431e8136b6748822d1d2536ae1178237202136a627186889b4f3e34734822f1eed369681c822f1d4d368632983ba9b3f08ac11390429b3b089c76c4d998a5a15f23c7c5a90f1d365e35f874f073e001c03146ab8d5608420f1c6310c6a078a6c8c1ab091604ba6c7c4e303253636089810d0eb313b41e14745880a0f7c1e2837b0e8a1d626c3c41d0761361680c822b202d360e1af83d29afb197c26d4d7b83b6086a6bcc4c902c135de0cf80e5024935c61b6863697770a0410b48a980a60e4a08bc185022d0f3627083cd11512cbe1c6805107b5239632388e5165e2e141858af4965f357c5a948e58c8e23943e9830316da0cc45f848ad831e22b40758e4c9647106c1b683d4938f12cc28d48e58c8a23923c3c6bd0f0d23965dd8305165d230e4728b231186040c4e34b2381fe041449248e591ca25f40808b229adf015c0978027018535b63ee879f0a8135ae2ef8d698cb613626b3c43d1acb199431b4d638a5215026b0c4e90a3d357e32f8d5d8662135a6adc44508e22b1c24d460f8b1e183c35385430c16184c33591470585183e39487e30586183c33546d389ee1b4c308860d1ab3167c8a4868e848319ec2f382408da713dc3698d4e9aaf19043344d558d0e354e0c7818d009602626a8c5b9155314a4554859e9a9f13dc2654d4d8b6e14ac2cf4d4b8b62024c1394843a0be41bc2cd9078905f1bbc3e446738ce60192415c82b108620ba689c1011a25351e07e845689a701e403a84e309a5351632a83ba9a7f0afc31b482b860e20aa69dd0e90d21173e2e78d398da2115269bc5a70d1134d627783fc90570c144154d0f80e601dc1548d0e90870c444214d2f89ca12cc50a4d2d8bba19dc9334d299ea605dc7744d2583d6348629485429a3f165433548118eaa204268ec5af03f934661df859e9a0f16442a14cf7895a44e2239c07900ea137c239481199ee341c4084cf7861233da68bc6512269344e21784a308ad1de6294823d077e169236bc6d70ef11d560398027002e01d43aa818a88e710fc2394d11802e00a40fb42cb8232) (ReplayFast.packedGroup 6 0x1dc46a3527f89da11b23c3d13106a5133e2cf8787099d49f6330863712db14cc4b6527b8952251293cc3810779382e7058542932f475c4cb87f2957b12942558abca4d70adc32687029a0713dc681926b2275278621889e08db3177c30146c58db21b12705c6a71c1543ce879866e9c4b09e471249e18c8e2782879d0f31a411be6328811b0df134ee1ba8c0c8df31be426647c59a761f1293bc1510c361412937c14b031948ce25a8a14940748cc69049f393e60c4450149f393e62a1a936c4ef2369474627691d0a4cb13dc27c8930a4c714a42d0525f83d6233292ec5911449496e295864f0b6e495e10585668df31be424152558f0e167a3bbc05b0eed4936018844ea4972c341858bea861b0c348d68afa861b0c2c1864c058ca63012922c375232d48fe0c6818f247b012c089523788de01540fb52359832129c4865231985a128c48950eda1da19b2915c0f50261439637c90e4a4530a542fe5227888e18da730c4230b2a0a5473052258b72474a1fbc3b906e20fda911c3bb0cf2195c25e521f897a370a90ec423184944b621b84f3225948662cf92158b6a459a908c5b509b133de0818cf6a41f14b420f520d8b4e36c2905c5a708d5449e893866ca1e310c487852098846481e2dc85faa40b006c01883909a0710c468152039842163451951fda3fa2472900c4ab095e244a8ffd11b092147f62568c4c9c730a548e94d858c9a38e2643c2b70c8e0b2263fcb0b1b0a2c12496d0d9205a144486f449fa3fa127c8f3892d190e31fa8fecc1d189a128461651f98962238a8fbc423160547d648391f38836459a598c52b0b6e1682595cb2b166e13cc5984b2b89f213dc59551ef89860f0a8f6cb130b2a27e28f3c4b1094a243a8f2c913095230b23fec0750ff9477e88d890721d6126a490c935077e248269bc63b1a6d1b4e1df86d2a3b7108c62051d58846318a3abc4f9094a1d5c6f7445d8c4e11748a151d3992246928e8c43d096a0f0a8e7c57d0af2473620e83a68d1f13fc34751c983ae07da8dfc5ad21ed46ee1af83d8a02310f480846f98df21e128dbc04b012946d62d4879a991b13dc6465011896a40428d9c6630a6a18da8d7c661098546b61888aa2992b13fc64a4a0383d6280a8d4d0f30cd1468e3308636a343137c21f919d80aa01441de4e2f8b4e180a4e5c5a7120e0f6420d89cb1c5d466e2d589ca993f327c6b151979ac634e669c87a493cf07bc0f689e6a22f445c33451958206115a8c9c055072946462e486490d1d278615b86a913c1462e1ba8a50a30b040447651818836180a8bfc4e70a3545ee2408efea2f304b424d5155a2aa1e924f9c1ed13e545c635087daa2db12746e14a0788d613f41c58a06a2d7198c173516982062302186c30d14ed459e32984d8a2c713642da859ea297190c8a54979a2c625e26b8c5b50c090dae1b58d709c5f00c400e8e2ea2cb14ac2e4859ea2c70c444b44e2f86da0d7c717515d87220f6a8abc28d04e14556368845aa29b0db429b514b8b0a19aa8a4c65f09ad451e1ba9120a27b19842bb513586ca10641ea5123886237da88ed11d06260c14407511d90120c2442048158626205288cc10513dd445e3ee878321c935b66b6911586264aaa885c30912e9440603c90e7078611b41af81090065269e2c78b12930b269c4c2433d81820cf2646c4f9191943ee87d8d9093bf13ac1c489de932f19044cb50ff8cfa1e6a87dc30b060a2df287ac305172d43ae060812c970b0c145c250cf805a093a6a6c0c11a99276625589d90cdd24261858908a19b0adc161508d888e00ca35ac1030d692fde1858bf6a1030bcc6da504389de1e6a81cc64d063e1a4280cc6470cd54056017801d0225276627787dd0ee227626fbc52b0c8637da808c6570921400e36887a49feb106c6a64fe386da0d7c23741e183c2074c27e4d4d849e00c48e542138c86084c6a64fd58956312a0b5c1ab01e205aa580c61508ad269e189830b134d26164c2830f1601353e3ee866e93db27b46a74fb98f6a1f1c2fd4fb78c9216fc3474fad8a52341a44ec89d0bfa08942b34f8d8b72172462e48c9820a040c4644ded895a37b26a7c4311a9d3d7e22486369e8329443ee4f198a5208fe2c9823e9e1f00740fe4b7f8836181257ec2a704ed26764ce830506162dfa4cecae706062bf24c0c99d1301391e7238c629d8f16e48754e378e061eda659c5bf196538763ee8668931f263c4b947df8fbe168a4c1caf50612260a70bc65309ad127e255849f186937b624f890e945f10bc51787b69b5736ac4ccc313060a26626d5caed061225ea6cbcd97132b0c1418989949b2f25e41848ae695e73d8c7d685111f612676189899c931f0c2c1898305131d25f6577830912f925ce4b98ae1861e0c0c4b8498195e60c244c0497392e60c245704d9195f636261818ae29b0b12ac25688ea9adb25d41848ae2915b033c70b47b389d222b21b4c48906d1032606487b28fdb06843f6422381a6088a66fc41b19bd22be2c28d6c8d071a0c4574d8181a6365a3a2c3590e8935fe6d58d8497bb03645ee4cd38812334a2b4c0d30ad11b760d386dc865b0a0c196405f81a6017a369c5b90da535e60d18d789acf18f46b34ce1882a33823d7c0cd0f5d1f4606687d08e7b0a0c39e473981ae1ce2399c0d50e65038e0a180e28e5b00dc39643c5880a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf297ac04f00a6062a979c0c10bd50ffe039807907fd4b3e96492cea5e314bc1c2846ea5874b0c2354e7f86362b8a449c143026e39fa400c89309622002950c4e325414bbe2b88636a5db198c2be52eb87b2003a965c53103e613f20f0c1e1049d4af60c9818f01d63002950cd01253e00ca94dcb8f24830c145844e898a623a221b7c44706dd48de6de8c7ea44f1994913520b849e09d26dec30522a536e62c68bec852736e474a8dbd1cd5058e0ab816305252e961828ba4813f027c87d4f5f8cc23d7a744c5a71d112ee603c8bb89acb19f49648d64855f02c4157416782ce4a6a6b2c4451ac927fe34489ff031d47f618b90eea3c706ac097519f80aa11ba8aed2030956311c2c68a369bfb4af415748ff8b4e13f235bc0b7055d027e04f85a70c761adc2749293031e064c6fe8ac510fd1ade04f85a70d6e457415488ff0c0945762d384ed1bf9058e8c3816304ae026a3d7c0430f5d37f631d86890c5600948ae83da8d6f027c2d3863b1bfa1adc344915d055247028aec18f03264ba43824a6d8c66075491b46b79bfa027c2d386b7055223fe0f9824f04e51ade53686b691d706b472646b79bfa23ec6008dfd11f613bc271809f0316393406081ab098a272c47586b7123d23ae47f830511d51ade2d3860322ba16d449986b6a2bb169c1b086030bde384c330805507220d7424d48fb805a23ea6fec09f0b4e18ec3028dfd0d12131419c8293056247f412c918701350096012818f032601d497480eb158a014c0078bb986be00ca37dc6fb1771454e5c884ab17153d8e1ec852f06be0f6a7a1c3112595235618388d49bfb027c6fe8e2e9d3b2adc1888b149bfb169c6d884ef09c613f4235852f223e0e446fe85ee9d13006c018915c9bfb030402992a093970f047b18e73027a3d0a43cc0090dcd1c6607081208c0b0aa413b43c185423a240a18fc6854304dc09c8e9c813f43ec2d3863b054213b4344862b0cfa027c1ed8a0b009e272c00783c10c0a0ac4276834902ae37f470f92e9031a119c29143c1a1f618ec2d382a109da1a2433e862b013e282c4e590fb0c76169c2768689001e18ac1ed804f14160f04302cddf248202621e0d0fb0c76169c276868900ba01c4007862b07b60e141588db1068217c41a4815723b237f412882711c3e33cc974919f05ea18148f0871904f60f048f1409fa1f618ec2d382a109da1a24125809f06920e62302c2010c4618b4276814d031a065c23392af09861a7c70985ef083a126a04fc63b0b4e13b434492a7013601bc33e85f10046003c14183b913960e8c19483dd080e0d0c0d4809f10f10a8687d85a705421814277920b009e4b0a70fc2a9049e09c2536cc7f062247f237dc305060e2a02302c5a71b620d040b9863b0d1218ac12582b107b629b4007834902ae08048ec8605031a05349578197054a039470f850d038a1bec8e2820502b937f68c38dfc9c3f188c3168d430672127c8a984968c0b29b4007919925d2447c049824d1bf90a8687d83410b4e17c431d804d254e181427492931c3e0804125809b1c260a840378185029a065c600802d03ee0944154815706a209e48ec869f23c638c620185ee8c0b013487d85a70c0a387c277839100621c740fb4e1f94da169c31d8689049638c400746058b4e18ec709860503121a243168623098a300419c802f01d2127c38c84968c0b384c87d85a7054213bc302871d85521822302c5a70c090a86953804d0682169c2f8863b0d1219f4191824b01360a5c02392eb03ee094404982a91396055c007805d04f22b741ac82f5031a47648cc82a101be387c38e52eb831a4ba6018802d0cfa39348cc80c123f747ec0074605809a1812973c057035e03d48468134a5cb0b9c17181af025d4b8621e84c2a5bf18b4344490392060c2c47152dd8c7636a2302c09901b618126d4c67d1b514a7e22684e3253e13541ea816722194b6e0b284d4a5b335c48774b7f96fe241a96bc4811859479e33192c90c6d479601c80629d870c2c5fa4d9f9d863a946cf90349753479c8f24b2196420c145d452d585ce4b4e07a8636a5a302d419d4605a57a1812967c6651ebd4b2615d92c8a59b12342438636a5970c1454c52bd816e17ba948c445253d47f694891fc9d874af476152c9857a00ca963ce8b09023b52962d1fd2403480448684b1183943b632090ec96572cac58546b78c821ada704c2f31c114b0e1c8852f09f947f68fe8c26a58306bc19d52bf860a2c5a95ec231044a3aca95dcecd212a08ac83b52b989da439c019810908d9288e1828a22a56f2e6c95ac305162924e649c830b18fd499631a82e2a46b12ac5a4493997e62f8c2558be89267499449c84ff126537b66f69234927f24fc27989369d87418c6cf8ec2a55b0afc1b152ab80a6044a69ac0931a694aa60958a468deb1bd43f952a389d21e6a5c2c0ed01de18da506cb850b2a283294ad29520c608bc76148a589de2292950ce4d03154a7e2718470a537113426a4a0d860a283294ac22d046e3aca484d1db181523b648488eca52713a4344490597c612845f184af12094a4655584af11b946b618591aca51f08e494746af8bee1aba947c3b90b494a361ae83b2a50f14a42cf52818b26163c51f4d4789fe351a895c5b91922355a6a3c43722551df61ba8c148df310bc328811b0df2120c0a5877d031a) (ReplayFast.packedGroup 6 0xe5e31c82a91c0e18ec02a81fd03a218f412f8683072e0f7467882a904a217c47fb8d0d1ca233ec67e80392011343612881730e5a343469387672486019c1178d2a9a4f17c4693411580a60452684cd091eef0aa41338d498c724202684c2a91eee00f467885f11a92348c6848ff72013018c36186971a4f1ce46934d4999e20aa41288639210200f431e8ff700c61cb435d817302fe48ec72880831a913fde31e8143180234f27bbc6391c0f0bcc6ca4db58d1a305a3f0c289045e491a0aec19f221e1bcc30b81210fc20572678cce7055218e4179863b1d7e36d401780190c7a0e547038cf11c2934f631c82f31a793d3e20b873e99cf0aa431c8ce68d0700c400e86829e2b18f408882f31b2a050c69e4eb19d62412c83b82271d993ac6758822f04523a92758d035046a3aca4e4c8c51392040c4bf4dada52a4aea6bfcd7f1b5a3a7a464c8c9230a261a757c229045e3aba751cda71d4340241178e8e9b4f08d41148e9096f7369c5bd8e7704563e0a5bdcf77045a399a2bfc57f1d423c545bd857f1d423c5475148a3863e228a515c9f713ce28aa750c57f046608d41148eb096f708b4750485b97da0c0c5ca485596f64a0a427c43d234509ce058807300ee0ad413948138846146222bc42f0942115a405c5ad24a907c64098027002e043442a880b109e216c1df807900e601d40f88f4f1fee05fc7884f4f80f201cc03a81f11e9d204e3aa831310254956275838707fd40ce27491128f7f01cc03b87be89970efc92a84ca9eef08bc11b8f769fe316c487b4f538c5218cc2bb4f49806e166465f869b8d361b0a694cd291e913c4e7898ff102f63d4a78ac22f046e08d48194df382f63c5252ccdf314b13a1e3148e86a693484c1cf4a078b5a281a71cc5b91c714d1e56383fca68b00c401782bea68716b423753418b561e6a99fc4ed261146a68d48d629aa310041fe837107723542526c5af14994cf613a933b81b6025a477c63b2675238647088ef020a22fa687cd0f10554cee13381f899b74cec0a3814519b5339e1798ce6a6774cec31c891ca677127431e92010d0a146a8c6d18d0a81251613d8210927f034c9714933926624fc4a2517381b245ca267c3bf099d495e6c3849a9407280c5b851578c9e495a11cc23922ad4ce604382768fdf18f43f75337866a04ba8b1ca511c391a9629483bf1ac61e7435291628f47006c3d1533585a635ea967c5af09f9499627583870785419e9678032a08f177c717457fa08e15fc7565047a0ce08ac1139046a0cf40fc1189066a1af121c6bd4de98c7a19f46f44def89ee37ba54dca9b14e607b44f250c7a3f60d7c00750858c82327a841cd2f09ca12cc50dc053078516862dc85a08e13191c68f45d18e1249642e8871f143541fe2d6846a9e9703ac07784d49e1b13b41de4cc382fe05d47864cc18c4e4992418c415106132fe06380649917135c2f34ad9a5fa135a535c4b9228529865309083218a158c86b4a6194c241fc2ae908494c315842af90c694b3296477b4a5f94ae3baa52ccf5d02ee3d3252bcf4b02ee3d522c4c58919822964535858314c1295664585fe8b1332fc52f8a570b122952546ccc315b207a45464cc383da07ac5384a5f8b0a163c52f4cbf8b1a164c2ca8cbe99834cd4661858b19814cd62c38591198d3cee01d8f3a8e4300ec03141c5838a185c3904dc19b82052409e8fdaa49f23ec0864e7b9cf605249274e7b9d5204fc73d53338442087416c81daa66300b4086532f80560e4a996c03700fd4cae072812091e7075c479532981ca0572993cce904994ab60cc813d03813ed67da84811f453dd614382831ee93cee11880609cd300dc03148939e76224c734517384fe45cc5ee46cf806200bc95646958d2a1b3a992c5af08dd478e0ec821a996703c48f147cb8b7e32cc2c5829b0f954c8e20b840b0a294c862d58270a63f03a4098531d835e04ca98dc4df16e54c6632b84b52285498e296920d1c26454402a91cf244308640fb4997894a265a67cc533075615f2349ccf90d2547f633e84e30f35474e2fd882f0a8144ee2dc8c9f250e0f7c2fd45038a0605423fac6ad0fe9150e29486a70d7a498c2a151378b7247f41a8828d23a53ee67dc859e9feb1e7c3b8854705821162358c64d0d6244ea30fd2211fea44dc30f868509a944de300841b1fea093c018913707a94c5e0ed821e8e33069c23c8718810b10340424f3b828604f479d4e3d89be38f298ac33105dd493e09e8fcc81a3034403251d78c961ac48eb443981c210e42414869898611b20e0c0cf0382493c031484790d2211a3cbc4ab0f2d322e645866aa62704e409b8e9ea62318cc31282e6a61f1e7c3da8bb524c7498c0f2823904e1227629387f10fe61fd43cf86ff0d66227271cc5951c714c36674824ea61715cc10e4d81880e36025eec27f17b90cb60d0832c906b04dc41a53038cae4c0a452c09311494c2633d8d36941716b45054ae186162b820b3c4e302cd4b2e2d792ca9593137c56449c789ca271a6fcd11b001d1d0e145874287f7033c6fc43f987f61a1c1fc483583321c62386c70d0d7e018400282108e1f04f46c0910f0e1e00440018834a60f0a9c061530589ba147a981c4b722854c0628e84e509d2044297fc05307214bf619980c2a5f717bc30152f99f263b2c09c8fdaa5ef13dc89d4afd810e)) (q (ReplayFast.packedGroup 6 0x28477581951e0208bc9238eff050e3bcc0d781ad029e3b8c7728bff00ce1afc0bc815c84131a5c21241dd81a6395205ece550ab2077477b80a11dd6065406080bd07622b1c1ae8ef91dea01c401e8ced12d502f60508eeb050e08341048ef3029e1d0c05e41dd81423bac0ee8ee3035e3bcc1438efb1dce035c72a84070e1e1aac676c22f1e011c3e0508d951dd507768bd81dc8ce704f472a41dd9df63b9c20380d70e1e39520a7c1af024f3b9c09e8ee282470a0467640bd835e06b4773814f1dc5028672a812319fe33f405081dd0ce63c0c77882d704423e7c2b890d6814302f40918ee7019e3bfc0d78ef3014206540309243024e478c7768d8b08123bea093cd1b024502f609180bd017233fc67e803b007a3ba477a81d1043a086c33182dd024e2ff2677cd151de51d0e88786bf00cd06c639f8e5482473b9c0918ee282ab104c2fa41239caa0284067813d03623c0c09181d11dd200ec03086b9103205540ca81ad1f822ffc09041b19caa04f406780a1032a1c940d887430002000c01d91e91dd209fc1428ced9dde21e68e18eec8e8704f405081b1019e06543a18061001233b23a1c1dd0142065406781b10aa64774772828b035a3bca050ce5501423b8c7788f370e85028672a873f01411d3610d81d10e863952050cf011caa08d47748ef122b20b5c1698ee301423b9a091c21d26163bdc10d82c50ab2065477f84131a363b8c24085f52222048a3a1cee9046a3c02339cefd02923b9a0eecf011dce05247788efd0e4a16d43398eeb0e7e3b8c16b821b04423e7c0ee848b227919ce1178289032a3b9c06786728e7f04f477345f589020e9227ac5f71df506c6162821b23c607447768ee900de0a147a78e5482ab3c04050ce5501423c0c0d8823502aa3ba20d8c0a11e0639540678ef3032a06c416291591dd200ec11091e300c215cc77692431dee2f746c541b181423c0c72a80cf032a06c4774803b00c21ae440c8eff0d9211d424086831ded06c60508f031caa05568408ef720123bfa0a7c74d1dc9028672a80cf1de606540508eff0d1a053c77785f5046e055439982c50e3e45649218f3b1dd1053e72a80cf03623b9477f84170142065405e80b919fe33f40a782351dd23bc40e891592012338c16282d9059e3bdc2b6863701f22ff477a92e319de21e435c414f9dfe105c0a782c522b23ba4195c73f23c601bc776414f9de63bfc34684170b6a033c0ca91eb029e19dc3a1855909ea338c413873f1dd105560678347046e055419550818ae6338a804c0cf0902104c3878efa836304640a581b0814339540508285051609fc7768ef31dde07640d781ad1dce3b8c772813d23863ba401d82350aa63fde162821a8dcb0a2411784030832177477f8efb1df2034c37284fb08553d3e7738f4f1dfd3f067fb85731f813fde23a803102b23f068bd8ef682b310740ac4e07826a381a009c22f0ac2004a7d2d1e31dd93e7e10d802d02613dde69382351dd23bc479bc2d722b13c5620e85e89d2b0ec41ae8ef480fb0024005807c9c2b085c8c48d769c233b8c2b4c2df1de504d672a8f01018a00ec11a80650d723bec09a840708163bdc2b98f02826b3b9c77d80c5016a00ec2ac806f19fe33f47088ef70ad211d470a8283050a3bcc781856b0ae204d48bd8ee2826b0b7c09a8e2981e64b4a70ac73f0dce3b8c0cb819b1dca3bcc16f8bda9c233b9c062806f0ae63c0c14286e7033a3bfa706cd551df5381e77d8d551caa3bec7738e071dd6384477b8e0d043938467738e551df603148bd870e9c1b00c405b83b09c0f01bc14082271aaa1cfa6f2c13d1b7f04b47714d2b88ea12046954da3833a3b9a6c9c4091b25366e7788add1dd136562b08f0082d305cc0b44d8b80de0a0c90d4d5588123bfa6a4cef105ae3baa5fec36317f9350677882d71dc534f601d8d269a5704d47714d2781a60192691c0d90bf210aa68dc2d71de134561698ef0948701bc5214bc7978e3b925eec4071df51f8606c8efa8e4b102c77d46f184f61bc491c81c9039e09441268eec8ce7157c3f08001001619ca372c071080a491a14fccf31dd907160e2829f0dca2f7214fc29f0dcb08dc72a429f838a09fc2fb80d9053d07162ae827f0bee0364203871f0e361c9490986e50d2e0e942ee842b09f23bfa0b8c171068e066c0e24d0d810e064a684c5a91aa9341621e9256990712bc2588c8299f71224242863699e3407c74a81411f81339e0a0814702923cda66dc0cf24a525a61828a92925f232449748df8cca125245ec8bd11be25a4081896291bf03fc0808a7a917b237c45e810511b1324e27192da899710dc265472d99263e7a365c6cb1f4a0f8c77d46cb87ca0f7c77c46c9827a048a342c1770d951a0e20e930b0ae600c40ac439799ce18e415482f3072e1a1428f4397872e33c431c863d055248f469e8cdb098a38421cbc2a919f60e5c15482510e5a05cc31c863d05e634121cbc68301a60e5c01d8639055209441798cfb1a1201fc364924300ca08d470a4d098c7205cc78a4d05822234f40bf8d9499f718e41798d148d070aa431c82f31c190e5e1548397019e031c6c5922f1a090e5e6848cf10c7618f41548251072e36fc7148da3245e097c02a8ff71a461a0c6f28cfa872f3424678863d055209447bb8d49072e366c68d8ff70e5a05cc0bf8e511a81) (q (ReplayFast.packedGroup 6 0x80c0e881d91dd23bb413c82531b46053c933921b1c4a17e438b9213048a0e7c1d0859d1a5611fc23e84810e923b8c17e856882c33bbc2fc87e1083a10647818ef9043a07440ec8ee91dda08cc3b64159834e06a47084135827a350207bc2211dce3bec068cef1058a0b5c1698ee302f23bca05ec03b02ba3b9a002c22b04f61f8400580a124864964033800518ea0b1409640ab9a463c02010c19d19b1002e0058ef717ba0082051c0671ca900860108efe80fb01bc03e40218146008477340a3805a01bc16f402185c2008477181a700163bdc240813501be19cc90b407da53a3bb2005c0211dc608340108ee300fa02ac7758ef1058e3bcc16280a100161f3c777400b80423b8c72a80d10ab204d406f802f0fc208ac005841d1dce04f4386910f0179002e09a87e1014603442ac8e5504560084771807d058e3bcc16280f70de2002c0368341178d03de27a8f0280171f8437882a3001637fc38f40ab82b201f2051ce5500423b8c055873f014502ae03e82c5005a086c6768eea814702ac0518066815700bc20180df0156008477186b9103202f605e812081a300bc1d880211dc604d406f840308323bfc77c8efb034e01c40ee80d10362485a068c02f08ea0eca03ec0211dc604d406f802f00fa100c20c8eff1df23bec0d3807103ba492423a83b300fa3bfc0108ee30806069c77d81dd01be04d420c8ef900e2492436d869724ce19dc20e8f030ab23c042f9842b09f2177203ecefb1dfe077401783b10ab20e9c224847500423b8c09a80df19fe33f40d38409249201b403e8ee51dd603dc140400584560344002820e82b300b47fb415199da3952079c03d1d29008677380f31e061c940788ee5032e05840ac8027004202840a880c3018a06547758135005a068a0b0c1611dee054401787b882c303cc7818159004e0084050815101860654775813502c1068e52182de82c303144188e5481e7056401380210142054406180c501e63bcc0ca8eeb01e23b9403680f5026a00bc0168eff034615d477c840f19b2499c38d9183049e3bb452185c50ab20b142f483370be20d0489882a31ddd05460a88159832a3bac0798ef31caa08ac77887c31ddd05468678eed01e23b9407a81511dee106420e8eff076a3be478184c90b36292a0a8c1951dd60b848678eed080603c4772806d026a037c0ac8f0308363bfc77c81a302a21bcc17d8d7882b3100c0788ee5026a158c52181a31dfd03ce0788ee501be00b40fd84110de603cc20d861b1dfd03ce20886f303f60b840788ee5032a3bac07a80f3005a33fc67e81590ab215bc77b8f010d060b7c0d0813501be00bc17f8a4302c2103426391cb1df11a0e1178e5482b300bc0fd82e101e23b94036813503420654775815924ce1c5c06f802d049e3bb40e787ed062a1cf230dcef91af20bfc16f4575a3960f5427084d482b33bfc209840f1dee3be466f8158882307ec17080f11dca068403680f501e604d401781511dfe33fc67e84131dee15bc6c341fb83f60b860ee8efa85bf093c77641fb9e0603c477281a1032a3bac036813503f61c940a8921b0c36484c16f847505c2338477b42e188ea03c477281a109163bfc77e868d19a63bea16fc0f11dca01b409a81a1032a3bac3929267230600bc16f856307663bda16fc1951dd600b4050824f1dda2eec162813283f702840fd86610cc604ca0fdc5591e0603c477281a1062e065477580f501e604d400c802d19fe33f431b852d049e3bb40e782ff05be1cf41288725148607ec77481eb1dfe136c3468bd285bf01b409a80df0e2a48b437991b102c2105420884c71dee446c77c41959a360652140c56d0aea18da0cac02d043504d6140802d04360a0409a8f03051633ba092c2df024904d614080df005a04d420e841b1dee3bfc77c8683043e0b140ca8ee30902458416fd1110109065601682810d06087c67f8cfd01ea0b8416f8ef3261a0652341c1350bca156420d8ef91dfe107477b828101be00b4050824f1dda0a0c779833f116a0b142b5c6dd1dc504d61408021004e00b405080c3049e3bb41418ef3043a04d46cd450b8ad64bba140ceeb0502433c77642f1881202844ae82d51dca04cc23a848b1dee0bc477c84c9010a1d3c30d850b0d160cfa178ca5d005e028416a813312ba1a0c77783491c76337c8b382f08d0709fc66f8f028bb30284097429f833a364a108c55f051208bc10887110d2e1a743724217805a02846df840b03ba1564018820d042e3bac0ec8eed1e0201bc14285f324ce1b9c33b87630bb2166c77c841907aa0f742134217841a07740e48289042e01bc77681d31dd239541138ee7042204f48e386b91c55085e144840b03ba0724050921b24b2085c1638ef10f9e3bca106c1a71dfd06561418eec8013069492181dd1b163bb435c91b90012004437382871dd633cc2ac85730e163bda0bcc1a503ba04f400381950d72490c8dc88190d92047c23a8009002205e478186831dee101c3858d8b0ab20a7a0cac1dd00c5001e0d281dd0002001c001803b023e3ba437591f119c61d4c2ac870b1dee15cc781817988160a2c90d40d1845603420aec0cf0292018a0a7c06f04a648e2050cefb1aaa028472a40bd88ea0e9a050cee71df607740508eeb017a01b400080091dca06ac0d68ee31de604f440e8874817b3b9c77d81dd017a) (ReplayFast.packedGroup 6 0xa2c0038f0300c21ae40048df080b732dc1268e4d09c6343202bcef100b23b8c72a8ee7027a001406280571dd200ec00182871de609ec77783490026002c05082ed058a154c7728cb71b1e393202bc00304f6048a009c01302a23baa009cee71caa3bec068874c8007383402b805b1dd6000c68a874c800701647718e550e7e004c02d8eeb00fa01647718005018a39548ee8003007647a477482c522b1016e02c8ee31caa1cfc0a880591dc600140628e5501563bbc02d834101461afc36086170e463b9c14e8199062a336a051c1510145016e0a8805700b23b8c052820d00b5028e00280c50145016e0a8805b0009029602c8ee3000a031472a806d014a3b947118ac08157054402b80591dc600140628e551dce06645608ef1058a0d24055806d178d02ae02c8ee3000a3b9c0cc805b818a34cc72a405780b23b8c00280c51caa3bcc0d28ee7027a015c0558eea80af01647718e551dce015c8ac8ee90e9a0caa02bc05b1dd63bec02b8e5480b701647718ef3034a00140628e5500b602ae676850080b701640d88ee280b300140628e55001602840ca84751dce01648dc8e0d00b637940a481351de23bf477582d509163bcc77b819b050e3a3202dc05b1dd602cc7068059000a02ac77380c51caa02f41138ee91de20b54779819b050e1b9c0378878817b02f41a0805b1dd601648e380b3058a1714776878b000a02ac7738efb032a11d40628e5523863ba43ec8e3f1c1a02a477992d10d163bfc079c5110a1102f602d8eeb00b2471c05982c50b8a3bb40ca8665000a02ac7738efb1caa33fc67e88d1054e093499381c9090e083c77e80a9044502ce0ca8e55017a3bac07b8661016502f60028ee7032a02f477b8eff033a3bec204848b1dfa144c2908059018a28dc5b28891040e1b9a05ec05923723bec0ca8475080e36541d240b380b246e40ca84751caa33fc67e80f70ab235ec2478ef71c1a0e9202cc1951caa33fc67e80591dd603dc33080b31dfa121c0ed821b00b23522059c195000a395402c8eeb01ee198435c8ee7018a02cc058800b19fe33f40a480bd25c63ba477a915903a20b745fe40598d72395467680051dce3bec0ca8475018a39540798efd09163bdc77f8407033a01641438ef105e23bca079c14900cd02ae06e800480b300140628e5500b23bea02dc00b0142346c09640598f42000469340139b463bfa002c05b0026065402d80050027083477140059df638340798ef700b23bac0098e5509163bf477f850f000a1d9c055405b9c1a03cc77b805b00260164775827b1caa08ac3f080a1024e3bb40a78ef5007a25ac0388ef9083224a20a7c0f31dee0d740938eed00ee03cc77b805b0142030c77d8e0d01e63bdc72a801300b23bac11587e1083a10647818ef90bee01c40a783b30ab21bc20a7ce5500261f8402c8eeb04f603cc77b84191df208ac77f8cd90e363bec20e8f030bee0a8c1a080a1029e3bcc0ac868b0675056623a801300b23bac13d87e11caa38340798ef708323be403886db0d3208ac77d841d1e0617dc91c82511dfe049c7768cff19fa334c77e848509124c9a0a7c01300b23bac13d87e11caa03cc77b84191df208ac77f8cd90e363bec20e8f030bee1ccc77341279df638340798ef700260164775827b1caa08ac3f080a100de073c5218ce52436156438b86772486049477a835d158e361c77c8f030b3617dc8b982490bb60d0418d87931de5049601e8d2681e73bec00980591dd609ec72a822b0fc2101c6ca86aa80b33bec02c8013051a39540508f01102208dc06180f302c23bdc0e28f03029e106c10f8eff1df20b140ac8d41090204940428003046503ce72a8f01002617e411b828d01e63bdc2b98607147d03ce2ac80130bf20714781841b1dfe3be44a992130ece1ce477340139dde004c780405781a23b9a009ce55002615641088013102202842af85611e061ddc77b40139caa004c02c8eeb045e015c7718e550e7e1fea009c8111caa002c0508cff19fa004c079822f046a3bac7748ef11b8e45640e882d915ba100c16782e117fa3bd40938ef70fae04d477341279dea3bcc78184191dfe136c1fc86cb1b6903ce0098f03102202840798eeb024e030a079c0f300263c0c40880a11b8e085c77b8f531df63954408800b19fe33f40ee81fb1dd245640e8866317fa3bd40bc803d04671d4c3618d26842f100c00583a9075a3bec77f8233006a443410c82168467395477d85f303ba349c36086c30cea1a5c2cb842b0cce143428784c31df903ce72a80f3042303dc77541fb9caa00ec201800b0142019435c91b91dfe0e942fa8d411a5503ce0098f031caa0284144812712523bb41708e03238e1ae40798ef7082a1aaa079ce5501e60192093c2891caa100c17086ab1dee3bec2f98211039e3bb48e181cb1dd1004e4088e5501423bec06181dd083a106c77b8ef912a61d448c18013024e22cc01d8ee919c63bac7018878824f395411782351dd6338c774401390223bec72a841b1df2107477b89530ea61b0c3a891831dfe100c0ee80131dd615c40fd8f77024e018a0fdce55001633fc67e8003007a00ec77a8ee922b207445fe82c505ba15aa009ce5500160284117801300ce0b146f28ee6834709fc90d4195801617620bcc4070efd053e781841b1df23bfc1ad807103920774201800b0142)))) (q (q (ReplayFast.packedGroup 6 0x146a366c381071101060208259039a01fc366873c95db03a40974ac39c5204ba3f9d26b0fe51b5e36b90cc95830d5c1bd4abfa422054255ed0571db6089c8444a4b8416162c6c24a4980764ab23eac4af02021f52521c4df1491290653584b90c4e393a51bcea3201e3a7c11390169433101c1cf49d78132062a4e6c5af0fdd272608d8fc6817b024c05e49a7833a070a4cfc4672555260e1188eb692d7149c2c1854092bb290462f858718ad24be31986290c5e18d46bd857c92530c1c55749279712108c5cc49158b5a0e1c2758e1a91cf450c312841e91af13b41eb41d18a62074427e48d1957a2b0c2508abe919334a4789817f02ea3c2a45cc305152922d645a92811c82315245acc691c8216445204395872a0e442d68db091670c1458348ad80d601c478840218a22008220ac41507490cb62c6832c9147439c1de4737a44e419a196cbd7060a2cf20d0c1a1065a0bfc39b91c502bd113633e86370897113422580328817102c2fb842a913b394408a83da87e70fcc47b489188ce044243cd2c71dbd00e603286db0072000a041c6f91172020a3aec06d0eb9008620280d700422d6243acc951975213e27b84f3186d20c61ef859e903b161432191a88ff706740d38fc88fcf0c4446b47e1835e0d3c8c747d98316363c05147d788ea2ea462684a71239106623f84188c3b033c0638f16810b18746dd80848fab0dd48aa81228f9f2ea461a47c988360f523e2d2650c62282a3e1c16f234e05ac07c802f01820ec424d47b9884617fa3d0c8a317391e5e25591388eef1ddc5874017802e4cba3c9c6430b1a19aa3c7c9b10b1a255208ec0cd02391dfe4c880ff11e11dde2c689f88edb04fc72f4751919224bc4e680ff16511d3e512859317d504761f0811c8e9b10f45bb411d880a04723a1c77122711cfe15a826e8e67269c58a47259eca4c4c7e4472385a2125a143c2870506417a38fc9a3037e26ba38dc4452636197436088a70e3344d424d47178c521884317863526191c564c183050626267a388c63d0f1d1046324841082c313b40b0470f8c7a213a30dc02d0c351c361158cd68c3b10346f541958c3a065237cc4070f79034633080d08ae715cc78a46f189d649e20b1d1c102c51b960638e688dbb0aa499046db806e32fa364c66119f104ee09d87188c0b16ac30246c189be275a355c65d0fcd1a7621e90828d2b19ec311862b0bce15f420e85ea8d07128c37c46758b56387a339c2bd25a9186e00c929e8c0f192c6a3460189da4402150c13b054117ee15d91b28beb30ac62284f918710ff61a283fc8be7014489f45dd821a04440298ac88bb7067c995400b84ce002a12bc25726591766027835f07de0e4a2e8c03b046a349a0d4c1a90d1a34b20cac6250c6618ac0ca45c5821604244b641078a4e161425081068b7f0dd425591628b3b3d0433745978d6605422b8c4b505e115be2d587ee8ad70874671853109f9123e2ef8d7c8907046c2af44579abe0bba21cc67b0fdd0b7e2d582a905be181212ac6551b3245646d84107891e4482023c42f0c8a12ac33687970fba1f6c3f287710ef61b5422b9121090610e428a8047033204dc08380d70dbe09522b4c4e12369157e19082b923ad154e2df889d1f6d148e15c8d168a273244335450981fa49ba0b6c34502d91406274852289eb149c8ab448fa0061502244c4e70a3d11fe23f8cc70b92333223fc5b90b7e331220ccccb19a216dc667425ba0463f8409e8ece819708940e5825b019601042e844118a5617242b342e78cbe0b8c99b82e687f31f142fd43a99bda48c460e438989d60f0a1b6c46704210cde29691a2865729dc1828a9085fb162c92d411380a6119c88f811285f7404c7e9813d1d650bc621e8a150786014c1c9835d09210b863e486ff22ad010e021837b0d2a020216fc1f903fa16ac95842d9895e2452151c305143d0a761828a1885132d0c1828bde84bf2e64124c30516250916300868884674bf43e942238cb6085e2f284d88423014c80a8394841f0664456420d961a07ee5818375160907764e481dd0202041447341dd924e03fc59241d98cb6135a0e2d31f255e1f4a0d8c31906422fd20d2c40f18050646028804d032103be077908c834716ac6f4419b8096025a0cac367076505864dc8313162d05662d58d0882a3108c2fd414f86da0f620a3c147211e41741138ee0828f3abc75e8235208104d609a81471d42053c2888da4829f40f41178eaa828f369c11a82291d72144475a4135826a403c82d851120a904d609a8147044e405c288908a828f3a7c2888ede826b367484341278b561c72091c3750a8103de1c48e3281a314cc1d58576817b16c413b40b386621f4a056c02f003a0432055d2f901563cf40a38e808157050409d8e6a814b189c31a82e4814706ac8be40a18b06149c8e9407d9b8233c2030c5af07b5016e27691ee80b318645a04057860e2bb2009c5b11a69002e06d804d013243dc593400987de46ea003c0d50345001606b87d48007000c16280571dd60164771800522b23ba47038fa48007001406e80571dd60164771800500063bcc0038eed1c0e366a003c0031de6015c775801300b23b8c72a8ee7027a0014062800b0142076402d8ee50aa600d401d8ee904be07da001c0051df6015c775801300b23b8c72a8ee7027a000c05680a9018a) (q (ReplayFast.packedGroup 6 0x146c24e84b706062f8c5f08be506ea10bc5f7925d232d092623c8249256913d62d89112849311e412485a509ea11e430c90fb0d42357c1828bfd0c9e191c567464f8b1e19a421d84cd0fba29441b88d728c3312242d2c5a517fa11e22d2c38f0c9e169460a8c690efa313421188b5217d169632784f508f218646098c4b1faa22d42d246198c321a861828c7e8c330c1430c464f89ea005428d849d0c9e304c63488e5116a166a28dc4dd0a35193e00a84f508f20c1458a84dd0e7a1866581858f1869182e1818bf08acf2f5c23c44f5965e11e600a867b0ace11e42b484790ace43ec507801517162e4c5c4860b15c607b427a85871b862e542ef875b097913d61ba8a0f0a8e1e743508d5f09ea2d12306c1ed141d048e308812289eb459c6b585b509ea2e52305c4dd0a3635ac24e84b7172a2e5c5c6842f248a161c50744798ace2e2c5c980150cf62e6423c8b8909c22b8c2e585cf86222a422e5c5b10f3511e623c85cb1722173c25688f08b9f0dd452887c7242a05422e5c4dd24d2146c5c6849d085e283c5cb85912489159e2b385cb15c60c445488397062626422e5c0151726159c87d8b9b17162e242e584dd1ad6357c5a1851a8b972e448a985a50b26283a2d2c3750b7e182c3068d390a81159e5cd8b9317320b642b385a50b96357c5a245cb9716191c571866b06221f74548879f0b620c4c4c8809309122e444ec86111a0e283a2d2c56717360b645c580151712357c5cd8b9318062d143238b250b37462c70e4585895e30d209dc1ed0b0e372a00ac565002a04ec1cb843b002a04ec1b983978cf63fc41cb80bd237a352a2b3d27516f904ee09d8565899a0de22adc30513f1133e1828ace899b0c1c1828a7686f32a441888ae2827704ec31c80150cf63fc41bc843b860a442a1bcc67b0c723fc41b9c99105f30c4c571413b97fe22d409d42d99726163c5cc413ba1f6005416c92b5002a43ec16c830516120c241828307002a19ec218884b14ee25d42d880931fe2186409d89d9161504ee423813a85b32e6c4238b8f086221ac33d8ae306220c4c54889910b62024c7f889d90c322e4409dc7b3016a030456c41078b62024c13a4015978e2ffc00a813b05f247d41c783791abe041c21d8c3f0a52194c51a83750c7219ec5b18373187a0b642c3820b1bc210b43ce93170d4241f48ab859b261a418221dc3750dd610ec6ed8b6a887710c416c8c5b0db216ac1838ab286f330ec5c98c5308620efc6b58d5f18a22d9c295837885f32f7c17c899c86f30ae432787030f6e486217cc01505f2492a1b9c6d90b562ab217cc10717d61bac93042d98a4e0ae4327916d0b9d041e5c786eb172d00565e3813b05f213346b585a5002a306c6218c3d0a4e161432185bf187235844d687d5122100562d28107184e30842c28643002a0c1c8cd8aaa802b211c6118529077e223c44683410b6a178c3c09287120e0dcc1bc87b70f761bbc37f86c7176a15942b381cb0d4a10dc21d8c19002a08cc3a982ad073e286420983e7099e054c3a09096820f10c40838c6518be14a416c85cb0b6a156c6be919b16de2adc15c8e370ef1172e29483bf250e1edc6af8b6f0572193c38142d98a5210c41ba8d6305b21e7431f865f0b820ae45b741078d7a10c41ba81070f02491416c85b50942197c32e85cb185d041e1ba8c5b0a4e190c083918d18620ae40598b6a8d7b164c2c28a3a8b970dd42938643020e463415c875b16c1169661d8c1f18a6169462885df103916961df843118ae14ac32188af0b6a35f45b382b90b961af42d2823d0f4922be1df859f0f6e357c38182b916cd207618387a5a3362aba266c2f917d60be409d84cd17ba35ac1ba830317e62fbc5f6881d0b0a241417b8781877e2aa2266cbd705f304ec5c98b8b171e2e6c5cb82f91ad62e5217cc375020e16145c6865d05b104ee5e3813b05f2133492046a58e060ae46af8b5e899b04ec26686a50dd62ff417c4775a43a3072375c3bf06ea370c24e92830eea1af490a92868d4b04ec17c8699860a2c42266c13b165e0be65cb8b9317162e3c5cc82f908f3164450742f986ea0efc90a8aa882772f1c09d8bfe85b30efc1ba82f882770b64920838f02760b645978305116a0dd432d86a516210be69088aa885b32e5c5c98b8f17322e6c1df83750862163c55492450b6a30aa09dc589099a0b641ba813b1882318c6348c5d077e041c5548c3305ef16d43ad413b86ea04ec62188af187904ee1ba82f9086204ec62d8c5f248a12ac24e8309188e14044d8413b88620dd4345896b05ee401409d80a31fc90be617c830317ce0c0c5f783bf08f10b6661d8c5318ae315462883bf05b2084a266cb9717262e3c5cc8b95077e0dd423cc5b7155104ee3d286d10f3a1e042189283099a116423c81a702761bac34c8cd3217d3116016924c986b462c6a74c2b971612843ad8b8c85ef149c6f082f70f390be61818bec85ef0be417b85c12172190c327833116dd300e5c98b9b168a2e4432385be97ff2e2c5fec30516092a8e183830315452f7e5ef8b8897d70c0c5f34aad860e2ab2494c92917252f7e1818be097bb0c0c5f14bd786062faa5e3cb8917770c145814b5997262cbe1828b0c8faf0e3459783bc8efb309c3be8c568f9f1f5c3e74b43898219745b98b4190fa356a59ec23f141d2c9626e873d893a) (ReplayFast.packedGroup 6 0x181c239809304d90c668d287e50daa1f6c3bd8b990c8e0c645c78607087e2e6478683710c1a328218ccb990632181e07e860d0c1d0c6618c8b911a5e2e3430388f0863313dc28a8bbf124d083e95b8015041e10ec1828b17161a2c4c567873306420c642cdcec716210c6624e850118fd083e2b2801517262e2c5cc8b4515c62e7416c864d062646944c887dd041e1ed42cd8a5117120dc445283b9172e16e4943420f893a14048a941b1863206c45ab403b8076083a0d8c31903622df218cc7a106321b8226cc955062627e2014c3111515005626c84cd0052136400a867b0ade10ea2eecb3d15c513661b98029002a19ec2b78378861f1634628424989b2092418784d88b672b3c26dc3051689136626c867b002a00a42b7830c89b32b844d142f993120c4c567402980520c2417c43f19916136a014c029079b10ec4c840899e961772014c0290112370a136c4ed0325023e73d808f201a05047dd41ff83d207ac586408f9cf63a3a044c01521f600a425a84ed0112063c659808f0eaa19ec13685cb0c7a042c329845f03fe0cac0848e1709b2461c47583cf0066076c435855b0bca0bec1e683f11cb63b0412c8ea487e304f4113900a879b3c1c7e582591fb1022600a90fb005219ec276826d0b9618f404483cd0f820d4a1e6c01521f600a41368089011e19ec27685cb0c7a042c329845f03fe0cac4178653002a18f433d9335069215fc1e6408f84da00a4329867b002a13b431e86890ffa38d40c6808f07ea0fc43b7802d09b102162648084879b0c1c507426d8052370c00a90fb00520f343aa84ed0cf618f4344845f1096063c447835304da0a9c2d9488f802a43ec01484ed1096063c1e6845f0eaa21ae70b826d06920372425c015079a117c014810b21f6194c33d84ed0c7a1a245e18351066235ec479881d8afe156a3ddc305141d1b3e36787bb07c20f7c79047bba1420f9479146cf9e4a42ac1f190a2879b00a487d801509da0f3421f8443031a23ac70b45e591e20fb618288e2879b194c33d84ed0c7a1a247868193009e0e4c5e186ce84db194c31e867b22ce1bfc8f985e509b244bc8994029802a13b4136881d021200a41e68627087e228a1e6c01504da20746b083cd0cbe197432d931f09861f3c02d8589251a432c7f6892d25ae437a1e6c029002a13b487d818f04da20743aa81091ac2042c33d863d09ea07fc1f687d3079a357c26b87bb0dfe00cc0ed80dd06921f521f6c67b002a18f4136881d09da00a40c781091ac21a2402d83ed09b321ac26b4029802a43ec136881d1ac201cc04480290c4e10f422f84d8905f0acc1a844d98f9e357c26c86ff263e17942c4902d125a3b747f6813d122500a633d84ed0c7a1a241fa80890212016c1e1865d1abe135c01483330475085e32e8216903b19ec276863d0d1235840c983f51c32235a136c67b002a13b431e868904da16ca300c81d13f111ce276846d07ae11041c9804f032509b66b0867b21f60054276863d0d120d040b9884b021611cc313865f0cba196c98f84c30f9e016c2c490d91fda1e8c30090d304da3cc41f0890b1812046c5ae426d84da40b476e8a4920b111ce00a884b21f63584447843f08e620bc948875b1abe1eec3e4482f802a223c21f8d61105e43ea447c01510960424276888f1147063c47584d6911f005433d90fb09da18f4344826b111b0d4498a83528fa723ac3e9486991d60d42014c67b0936208c1b48cfb0dfe00a415f482f8cf6130c6af882e9097358400a84ed1096189c32e886890d71b0447546cf86a20cc4367484b9ac20054276884b077a4b8446b484b802a13b40c9867b21f6005431e808d072635743674847860a173a417c4ed0c7a11b41e1810b0d9e0e4a40ec1ef13d11f56758855b8ab6283a3ddc10b021218f433d86cf268a0d9c02d849b0e7a08ec06081af0bd2136a16cc2d917351ece0d6818c8f530c4c4c447a5820a45a23c3c311156908ce35582328f030c4c4d447798ef20c4c3bec31514ed1de63f389748edf211c451444d908e1132225c84708951cde42387368be7211c2f945c5908e1712077c84701dd1d06423896c8e7b211c93e4233908e08ca38cc84723cd1c0e42389da8dff211c56c46ef908e4c1a375c84725411b664238bb88d8f211c6b246a5908e4ae2350c8472591193e42387868c33211c5034601908e180228dc8471c4d030e42380c28067211c01944cf908e439a23cc9b706262c521cbc7a922ad0416082810111c509261898afa802b0054267420d961e0c4c4d840158cf609241068015072e49b46b0851b243d0e5e00a847904920834271867b26822a8a106c4790876083412483970c31083610684cf887611e2106d0fb04920054271820d088a19746b58d5f02ce324c0968d5a841b11e42668015049211e46b0849f0976138c1c785ab222638b4182820c8493133c12480150cf613842e58619899a11e2305c305161516967da8f468acf0b5498e44cf8492159c2678479002a10ec28dc4451c2e0ccc6af865302ce146c94844cf8492133c90f451b825a1c62267c567049211e400a84cf1ac20c244d544cf8a3612745978bbb09ba49a4459865309ae0c5c6af91470ede1cbc26782b9060a345c471456788f2182c2b3824908f200548b385b50b4a0c0c5f18be117d20dd45f7852924ba150441781508b4b))) (q (ReplayFast.packedGroup 6 0x154a002c19d000903ce0ce80f282e303540b848f5820e4a3c45244a191ea12845c648f591ea12a45d3492d8122014c20049258c6e0d8c23092fe8e7b04e47f644458cfa3404222873c921f45bc00748d591aa29ec1838ae691ab0c4445c46f58dea2dc20b2c0b502c921d61338bc0869f4c741a7477d8efa258c18389708eef323443a46ab8c4224ba327c6ab046602d4327473394be330c6f98ff28b1b320c492444d91aa2be2224c73315120c4456641678d7a11140b391788353105c0d4420f841e03d410787770892083c333844d09da16323c7d33f013d112610780f5041e1e3c48787770892480a487c20f0cce13a42c6c90f061d112610786670e9e243c271892b22ba16341078449147a28d429589e092570c145ca444d841e11323c7c20f0f1d243e984809e8ffb107c2f5478f8eee1136189878e889302ac502858d16d1083e87d8449089a02ac333820f0ffa16bc48747fd889235b4276844d0c7a02ac3338811041e223c2d792cb0ffa4bc48898127006647b430d830517222e5c5cc8b89173a1b4c5c7490f8c7a199c27289058d120bbc12548e58b6220923c3c7870f65234e56f830516a5223e29686a28f672a141838af488931ecc447874f0a5a1ecc22691ed259e079405588e50b2a2814323844911a5239629692cf03ca2db432384491235223e612859514650cfe979833e889b1ecc22647bb8cce24e23d9c96b0e9e199c82389a28ef7199c107476f8e8215e2363c3832685043e5c2810e815702ac3b783310d8d1dbe8a480aa8d8f1b1c3b7877b060627d42ca8af48ef727dc2ca8afe8edf0c2c5064757809a01440c946e18a5a36641ae91ce8bc7178c30146c781561d3c82387770156357c055874f208e0c2c4f146a3870e4d0a224c103095e1122336c44b08e117ae541830715e1107e188830515390cb67ea8c85096224aa06fcb1d16220efc59940ab93ca03d43a789e5065a02ac272841f01be16bc226d1ed12da16543c340df8e9e14b4331881125e21ff423791cf0d420e1c10c843f01be24b220fc4e50e9e18ec4088665087a12cc34e80f524ca2ddc29683850d8e1c648dd800f111e0b4c3bd432d93ca03d4196859513ca1d3c20f85af162616544f28c25123631ac55a84af020619040f48448883f2794196859516261d3c29689e5065a1654612891b18d612bc0818641083d112633687dd0ee21c9c58082c2883f19b43ee877108de0dc422d432d93ca1eec8f640ab93ca02ac07a4327883e11ac31886e0854702d415940f98546280207ac6671c860cb451f40ab8e9e14b433188110aca16bc965846f064e02ac9788387239e24b433e80df87b22392055c3270e9e14b42b285af08de198c4f2863b0cce127c25d833901be0e0c80a835d06c639146cc82cf05ba16d4055890f123e242c489891b08461d5a06fc667064e12ec24f874f0aca0ce429692cf03ea4b2c331863b058a204401986a10e32037c5c2844d01ea03e44f482f30682241481590071f623fac76d81751bcd0c9e2b2874f0a5a4b3c0fa85af25962794408876f087a4bc4019812911be18ec29692cf03ea20442d792f1087a1c64363846f070e0f6400792cb006604a434086a10cc6119c22480fb148e1ecc1d683270bd61a8c2bc476f8aca1d3c29692cf03ea16bc23792cb0c76199c40884c5258a250419c83830edd24b6296838d12591ff600c838d13b24bc431d881108de18c431586250ff9286616887ea940f058c00749e9815624cc85849e592d6199c4d1874e93c736e451249db81824bea4ecc81108d613f44d4c38d0e05226e3198a6d09f9112635080330e6e112444d80fa9347027c4c7499d824e07da4a0c66307220d8426283ab09210cd632f833509ad24964a084ab1249137626e8688932f006404c4989887a126a43ac8751945059627181651aa51af62228c92861f1af41878a388f431e844b6c305062227923d0c9f5060e278a3a7c74f0f4225ae0938564887f18f433e843f0c6d058e6fd8162926f21ac019492d8c7a133c38c4905a212272c49948f38c6a0b7424d48e5801e0b4c12548b386ba4732457c0ff036e3d623a7c74f11470c0c93a456d8c6215b424d474d8d3a1d32447c63d10d6092c38c486b943611b2425c64109ee449a417c69d09661d361c9874c8ffb17cc1de47c18f82326425889368f83129493d47a18cce22d23bdc6950af11dd61828bd28ce719cc972432f865e030a3b7c6a10e6d1b8634383c2888f111c39e45dd8eea301a2cdc2ef21650fb610792b6879b16a4304437389661d32107c20f079a0c241b9820fa1f6083c6b0859b0bba182c25888f109620fb2305c60b1721177623991410fb643a437085dd0642182c97b9241034615922eec47317262e5c29486410bb91b865a286e103461cce1838a8a8dc32d948a087db21d22d8c6f783070b6a466c545459b9ac248dc10790fb0b6611cc2cd832121da16d41838305233629da2cdc20f21f635842d9847322821f6c87480151722166c18b899725ee2e345c784e316e6059419f460d893a1402303c2b715c5166e43f837888e7005494543198bea13dc27f8c2c85b3024c277818e841f083c95b426d823613fc358420f9ada16cc00a820f060a2c5c5868b130e6609b424e850123f22c2a136c3210b35083e2b285b3041e00545c98b9915c62e7416c8319093a) (q (ReplayFast.packedGroup 6 0x43ea0dac63b01aa169c6d4920d01be083c0da82b706220c1420f8a9722462a520dac0df03070c4438040df8c8e060c06a90fb036a256c2d78b11041e18ec94984dd20663d8c13b800f0cd60c5c3ed805d21d2037c1df8b71163d06d658881830c8e083c28481b50f662ab42f5865b00ae136468f87e30d662afa0dacb11036a19ac3f18787089a1acc71c9209150114266b080d489b329e41838ae4882f43c4284913884ef2ccc89b8b36837744dc58b41b594f22c7471c8b1e83070354333878f02fb43ec74486750ac9015e02b8a8081ab263c13b80d51d1205f43be89f90552483410f8667124905f64c7827701aa0c4c9068e89043e199c3f382a9124a255206ac17d06260354589417d936a035617c817d062609dc4d5817d0c8e0c14188831301aa259431d85af09ba26b435a88c081ab191c0be80d5062609dc4ac89bb030625e206ac17d041e191c33583130fc61ab406a8957137e0c4417e8967137a06ce2d78db081ab05f410786470cd60c4c3f286d50fc61acc4c783410366201426c84ab02a21ee440988770bfe105c13f80d5036a24e20d9c17d0c8e0c4c3bc8183841e16bc4a68423135d05f610786470cd61f8c359898f06822c443d4817d03662ab40c1897712f625fc0a892090b6a35a44c341839622083c4c783410c8e19ac3d4817d03662ab4107866b04ee0c543338c7f161e14b40c1837100c229da0c1c7e50daa1f743b886ed08b606040c181bb163647dc28c41bb93ae0faa0d9cb110fca1b543f186b3103e254426c89fb062a12ac0a887b9102616ec2de81bb036645d20bec17d12ea0c54184846b0b5e29ca0bec7a90c8e25d41b88b03041e19ac18a87dd06122c443c187710c7629cc2d784dd161210c4878817d08b11ea613b8b048b6f2b5c56f8ad115b62c442db8ad489b31f5c4fe42cb862e0b2a13bc667131e1de413b86dd23c61364154892484ef24f43d4893d0f02083c32387790b5e24f426c827713320c4c4da8423129924f6567827709b2263c3bc86670c8e24f44adc5af041e2c4c4eb894d94aa0a3413891e30afd24f636e82a923c624961778d9e8faf0c4c4ad427789ca18ec3bc85af16f213747b1862d0c56003c3eb806122b629ec47b805d23c6029c13b4923849e29ea431c28f12491cfe61484af123d01de03b807301621cfa249c93d077e248a248c49309211c260eb8862886f083c21b8709129a2ab454e8e611741253654f8e6117451c263848bc882cf19740b3929090eb1f1c55f4709955a2f2a2cbc04d10e9146e2d5851a852b191c38482950fc62a642cb8a9284272d2c5a3894d04262d424e1c9c3175516de29585b693872eb45d78aad169116fe5098a170b7e28422dbc5b7077e108c7dc443796a22d345a3896d169d10be21789c3086e2712556c70922e20bf21cbc5870a524c3c1cb49cfa63a21fa109c3bf042510be218842f139d011e27980469547403c7e8813d1d590a5614a85129287325c254894282cf44d40b34a8b9b5e36da544c0031cb204e47824a858f460d8c29b41ada34e06b426b40ef806603bc074849495074a0c637489391263d5c74981391f7d28ae1b18e20929b48d45a6494ba322172498787f08fd3251c4a585b912991c963928a2b1ced1f3e657860289a712743f487ce8897134c22584d494f74cf4138457589aa0ed434391810ae9137633e84dc94eb19548d74a6da51232b235ed2970935111e2b6844687a31af41e8929091173b34810813d1fbd1b3e03c80730d9e222a533cd3b18391d36259837306ba1d32200c6810cfa19fc00790c70801297e2f38983216d29460cb8199029a43f41524a47916a0a3a39ecfb30e7a3b72522d1350d8128fe8ef802f07b1283650688b0944b28945334a3d82ee010251ccdd3044e3742392c725028604f47a348c599f615f2396c20b1189111e7af844700651b2e365872d1f3928d61d680c284b7260c12d4a3398d230542118c4c94574c4c7454a1ba4a20bd248dc91b1216108c4894a0d9192089c39943d187a2030a267c05507250e261c4880b099d260e50d8a0c8457260c6ea8ea9045641124c1d065130640ea427c053021d17d61a28dfa84b340d478f825920bd0b1e84e8fdd058e41d2200c401120d0c6618c85f5109e313a50dce4914350fe62dc83f8904b16b44124a25948a0efc5274a1b9f1a31aa2a9c4f90aa528367238c6685c30b840a84a058e061a846b343f78f3e1ed46b183f7250d28065fc87410e3127de00a8b1693eb12ec83949e98c221162091c1231fe917fe2118151102621dc2ff932304fe06748d549e780ee01cc13a49638a52327c4b18d2093cb14ac2e4915689274b9c24949e3a52244d472947bf8b5e4b7228dc7bf0a364ce406145578a524632003c557000d27861908ec693b30c4458849d7a3ee2c2a38bc10b02121c0a155c5ab05561c5c13849a3849615ba4b8c9e7145607ac53a496d8b6e05423d2c1050f4a25d24b5c0151851258e0f2837111e925765ed931f031925060998bdb263e02d44eb4939862245d2479c67b0add0da649c83688adb18942b6440b8c5223ca187c30f12b9036606c840a8aa719242a94257818e095a079c40901e51866363861892731974411461b805e186a012c681004924be00a8c588d8f14bc36348ad80da22b2378c4410de1032e13d80ca8ae3195c2b845538b22) (ReplayFast.packedGroup 6 0x84c511826f03c2084c11581230cce07b41388305011a0a2448085290c1e382c07e8d2f09522ef2137c26f0456048c1098ba5060a2ec41ba860d0b3909be091821306260c144d0422b8246084c00387748247048c8d287dd0426001c182822b052a07b41374295943a44dc50f426f8f3e34845cb422b97a244dc5e74123859607842d582a9024615bc0d18b7f001e0c5c96c412384560b2c1098d61234a1f743cf864102460a541604123a34a1f743208123060a16fc78c8bac8457078410982cb000e08ac137829c8457078416582131ac21b7415480070cce163414e929d04550b2e88a821285830c142df4295860a07b46908ba282471e7c0914277860a0c4c4cd426f85521b74137856e8427084c58b42718552377c43f82ef05a615fa137d29d1436055a11cc943094a12c449a4213841e084c58891371625084e0f08213162246943f185ab055235c42a1422b898a08aa109c0071619079e1a4826e83c311340f381e104261e840558311234a1f743cf830503da348454f421383c2079c53b87a1015646943ee879f1a4a2c420f3c00712510786003877a82470dd409141b586ea25aa0d9c27f0d5d061e177834c83071b643364007800e43ea0a8c1391f85037e0258922813f30dc254891e801318c438b8f0c800f002424e81510cce1404003820f0c76480427688011752134c3328a15071a0e1408486a10e06218a03dc38d070a2812004c0071abe0544107800909da060c2d7863b1c090186276818f0326042472640098cce054404f80df051a083c31d81830b5e11ac1b89205223e0024905807b1b520184945408d91d22c42030cd570fba1bb43b8806122560232004c5af0c7613a494984dd004a00240079199247d060e3338151013e037c146820f0f0e1134895817d83062c420a8c0df0ef216bc153846b11ee078413a40df81be159207dc63b151e13f202bc7e30d66015c3c340df8b5e09c4965824e81ab18ec26e400781aa199c00380df0b5e13b431d8904800f001c06a820f0a1205f406f87bf11a606cc2db830504262d3a06fc449000f001c2ad408d962202341828ba2811b17c41f591d51891018619687a907d20fac03083bf121232a2030d1d51979015e02b830506223d0c20f8a9f12da2a4a02bcb1100ae13644b685ea800f191c06a820f01be001c2848061011a05442d78f630cd61f6c39780fa82a30c447a184b111b90236030850901aa001c0da80df0c8e083c33487db0e5e02342d78f6301f71df44e6408d8c8e19a43f186b306221e1c3808f43155a02342de8968811b191c33487e30d6609dc55d89e11525018600380df0cce018424e8e3d05de21f403e830511e1018600380d50cfa14240da80df041e273432386690fc61acc1888787060a2a7c5498a99086e0a5490485b51ad22a82003c0df0c8e035431d84170b5e12ac7b1800700c2347c3ed872f0efa4a4c6de4061836a001c24e80d50a020cb2003c417036a037c07d80610a5a001c18289c2800f083c32386690fba037c15b841701f6018429286a90a5a18ec2d784ab1ec603543ed872f0efa023494984310472001c63c8aad18ed001e21a84330c8e0adc10786690fca1b543f186b30fba1dc437687270cce061c1bb84530586079c40987b902a221dc4d2819d2646001a11ccca7155a32920c3c45b05820bbc82440fb811a12ac06a84170b5e18ec06f8f63041e191c33487db0e5e1df494981b5030e035487d80fb06e2023425584170b5e2bf410786470cd21f743b89121250608e46388c79113219745568c77042e1bfa11cc371041e191c33487dd0ee24a0c07d808d0956035420b85af0c76037c7b187db0e5e1df494987e30d6608e432d8abf187108e606f8371041e191c33484ab01aa43ec20b85af0c763d8c3ed872f0efa4a4c046834102e64b2c10f823881f7023425580d5082e16bc31d80df1ec6083c32386690fb61cbc3be9293036a03ea11cc6470cd21f8c35687dd0ee2375c22d9283047231dc17e8c788473191c33487e50daa1f8c35982c120a640fc038820b0bfe329207dc20f0b5e03ec0c3c5dd129903ee1b8820f0cd21f743da87710b5e1154941861101f631e463e912b0472168207dc371041e19a43ee8771250616bc4a691db1871023606a84170b5e18ec06f84ab1ec6083c32386690fb61cbc3be92930fba1dc40da82b70b76444c28c837100c218c431986250a6214b49058811030e062404680fb05960fc22ddc20f0c8e19a43ee82b70b760dc403085250a5a1e3c35445bb841e191c33487dd0ee216ec3d4478f841e191c33487e30d5a1ecc2188c890f1e31ba3d9ccb9196a279465847a9950631ea2ddc20f0c8e19a43ee87710b761e3c9418c408f1f3214640921d10951df60078317190e092c928927302ad146618285188b7732e49418c888a332f149418bae811b16bc2988703011a482a255c4170f7e035220bc0df041e105c28c830506223d0c54a84ab0b7514660da8786882f146406a80df062213a4107860d0c8e19a43ee87710f061c0445c8969082e1ad61828a968a33037c1888509036a035406f820f0f0e16ec24e88d113c6083c06f81b50c8e1e1c68f85190e0116ee3238701155a19a43f186b30b7625a47a185bd883e196c55f45bb8c8e19a428cc9690fc61acc7a18277a41211320dac0d50cce1e3c74481b50cea))))) (q (q (q (ReplayFast.packedGroup 6 0x17368098037016a17ac372403fa0e2102405a85cd0ece1d94921923b0ba2418c06d8f1f20263acc1f0803f006e1b947bc85eb82ba0bec839848b15d9174613c85d11e3e3acc38686da8ba3417c8388eb320ee174495390348b9b41c4062842507c23c7c06d85df20c5018e83890750812173478f80db20c6177c759901320e21024062876300021d740a482fb1ff6227c83940018ece1d8c92180050002018a2f0c5df20e11416263850508ea23e22e6c5cd2025177e69190768b9b01ac83890750812173423a800520e203143b1842507c217761a2906e8b9b41d40ce806b20e2102406286e724ee1d8c263842507ba0f8424c906e8b7f05fc3e68834845b3acc80986e505f6050c7bc8aed08ea122c116906c8b7b2bb47bc45bba0263acc17d814304763de22bcc0931aa115de31d91be8ac7179c85b45478d1a416a299c44b01fa24540d2451b8d421d1a0b1c62b089616bc36392cf02c62c9c1cc815706520a3c2fc825e82c719f431586230cf6058c88d91cb0836180c2bb89830379058e007816315ba092a100ca510401112e31d840181262efc16c80eb1fe21efc22588eb01821002256cd4d229d11062208bd8865f06e419744618a8a1b444f4444d90aa4bda220c305167d10d632585b90d1d0b2e75f8757059611340fe42cb859607e21f1c78116050416274810509d2265427487a4834b0694082c975020a2c120d2c7a5135603fc486408186b20f8c0d286c501010f462708b4119b90f1e25390e0874b006c998423d8b9a0f1a116c7bd074a42942b1906a840705dc79441b1811a2892011c0310046097c31586230cf6086c34a81bd0af23922011c24b051e00c410d82f50046283c10183d0804700c4147821b05ea19f431586230cf634c4939824f1bf6029c011809b22360e8c0d882ff0afa1584154893b047a2ac2101c62b0c46080c11686c90afa17d40ab43d1968a283c1058b94872b43d4588438d841e1ee21c5c63b0cf646fa197c4ad09610c6e296865522b2473a172c983028d0b26331852d0d8e223c9a1838b239e48841ca425384a62c1a14ec64d0dea0b22129c305171908e61079224813f027c1b9873e83df19ac8d2864318c1037673f8afa81ab169c3018b230836378c06a8d8281a3233c18288cc819724ac58740bba666142c16786aa8173072c0658225128902c62458130814b14e43a782c10cc600aa043c055009e482a015c0870b5600ac2dd84ed0c7a029433787dd0f3e02c41b892df077902c62a38d6303ca2c44046830b03da28b2052c8f30b5613b431e849d24fe235c50a862d06e24a4c3e090850471021e2dd853903f20234186402b8056118416085390b7643ec084810b0c7a094c2f08086805716ec16084ed0a72199c01583c30c5a0294046856f03f1029627683c3088210f43168109021618f4179843504321a9488680b1017235bc00a80a4805716ec16085390cce037412982f301a200ac05d8d6b065d034629c845f0582037433385bb04a60bcc085824b021218f450085fb006614e40fe904b0ede034416e805b1c02222c0f74253853a023206ec63d0582042c084845f0b7614e433385e1010e0bcc2ef85e108be042c276863d0a720cbc018853305fa093c1c680b525a2146c1298aed07560dbc483824b045609140c280dc84a7177c29c82e50c5e0914848904b212a427c1e889f304a60c6c54d438d8bc2042c6b0805b0a6600c41d5838d120e0dba197c45f0d9e0424085863d0b8a1a840198719043247ec960916a810f023468581f9069a0bf416f91fb010e0cba2ddc28f0e2116de21b860085430a843bb8c9a8b43361c30144a5894a445a2cec34309020a922cac20f0cd505e61f2910302f110165c28c0087bf10141ef873a8b2731140eb42a18eee29b20a2c9cb19ce164c15081451cf1164e673876d1cc510ce098922b003200bc219458f8e5a22fa0dac015125e06d460b458da0f63b4411790bc8a873b141e5423791261c945bd8d7f046e08b409b8e7c8a333d8474d81391f8906de38f81b9036e2fa228bcbf3136e24744578b148a2b0e1c83f4509819e28f221ac6270869104e836841320e9138e2d7920a87b716bc29881f307b5134e33e84e10b9512c628b87952271013604a8019009a1862255c66324c5116e0ca928d08dd116628a8b831f6d11564d4800888a711bc27e80550e6d1136974923e889713bc2d689fe87070e0c1c586a087d3198c1f4430992c20c24510443783da07ac53b41ef83de232c0f688d882a7054c59a436b86d60f6221ac6310c6a19ca219c7ad07260f2a20fcc0f06ea308220bca330b12436a1f5cce914f507be0f7925e87d345ac07492e487a314e44b8438d84de1baa1c4c62f0c424a4a19dc0c10bdd029619d80a486ef1d14943434d85fa17ca196cb85247d0bf60188f0e85971e4495e42c18a721dea14fc30513250a768cd81f881bf037c905424984922fd214ac37508b10a26046898e84ef27541898b3884e3190c323898c836b14e40da426f80560f42115c4e30895084e1c3838883c3110436641a9851606a2091c0d7053d002e477800a8113137c0448a62811b0234003801481f309dc4be408d83c20234091858f0b26049c07c4123800e07840468213024e0a742ca9298811b084c003812304561dd451181ed060a02345e685291c1612c4480422b8246) (ReplayFast.packedGroup 6 0x3c7a02fc6e500ce3c7c6d68eb10ebe002a008d01300be0044088405f9d66018c02f906b001a05cc83880650fa23c7a032c1730002373c0c281891ff60194036819704be035c00680011d6600f449f81c10d721afc1a08617038610843738291056a418a032c1590f35018e03180110989018e8398011258a0edc83980110751017e02f80112555017e02f906d001a03a40758fd31ff6018c23a85db221e3acc0068d8120e1018e00880e91fa6017c8368063097a41ca031c47b04a5017e02980111b9a373c3b0835d07220f740318ffb00be045401680ed01d23f4c032852d1ebe2e1432a849f13e901961ae800d158e0ecc1d8878920de11d420190750bb613243718b810792093c42140638022014c3b0835d072216b403a80eb0e06227402fc01100a61d841ae83910b5a37346e790f680230044839907100be0034489405f8a1e41d2008d071001a00441ee805f12350046838846720d6114400689131d6600f449f86b90d7620642e98ac106f60dfc836801106b214e48378015068a247c23a848b20ea13ec0908fd280bf119c835800d00020f9478f804b0132377c4814043924224c201fc3e1010900de685834c801b00348094021881241d2006ceb30286052417d8f7920e603a40068021091602c409783e901820eba010c00d029241cc0a18f7905f603a4067906d006e3fec010803f02221144233906b06ae04340258f1f02ee010c1f29070807f06bc0b99075033a03a4067899f20d6018c09882e7058a33041718c930c7e19642608ffb082641d4232818f08a205cc0d7906920da0674067825308fa017c01f8357007a06bc83480c100da067406781d300d20e8403f86bb00ca367c13087e080ff074c81a81c900620d5c834806d0ba61554560837d01ce0f7429e853f07a633543a4906f20c60d2c5fd40698e96484c2e9921b158209f41ee8cd520c5018e8348ffb082637346e78475090e12349868068804300dc0a49073082641b400681431ef20bec07480cf1b9a373c2dd812f0cca11d424392cd00423c7c039804b0e06267c835803d0f7a1d4c3618065069a3ac2010cffb082641b40bb80e9025e11d40104037829241cc20981431ef20bec07481ab022e3c7c0b4906d196611d40748021933e41ac3de874b24761ebc838400d829241cc83a81431ef20bec07480cf000237346e786350c52008478f803700c60b1416d82bb133e41ac03f906d082600347fd80750146229c659826f08ea093c2f9907104b2020a006d075033a033c0bb814b20d241d4006824f00bf417c143805e80ff122c6598ffb02ee02042ee406380423c7c0a4907320ea06740a18f7905f603a4067929710fa4c7c0588ffb08ea41b42098177001b00347fd9069006e01ac83a800101021ef4837874b242648ec6c5921b00fe417c13e828b04a2418c83c861f056500863198629029241cc83a819d02863de417d80e9019e00046e68dcf009600840d781ab1ff6018c98f80b10116025c2a7810f141640441f6408b882641b423a806d20d2012c039817300d2077c0198355073e484c90d827d20c609841264069a0da417c3f68d8b00224d22031c1ab1ff601b40d79069009601cc83a819d01d20b1415d86a1025604341aa8173045600fc82f828705fe017c5d984c920de0d94836841319e9017e17f806d00d20bfc036815f03421bcc281403fa0d20934128826104c6418c1a58d9f068e05c451484f3144d008602580730c6618a417d8dcd1b9e16ec56182db0576146c23a848b20d20d548368413073e484c6c5824f20bd001683885f920ed00068389075000214448094001a0ea00fc83680011e3e404c759800520e2102406280210ece10941ee83e107ca41bc835835f0f91008601b9071016a484c92186e502ba0bec0a190731ef203a457684750df200364cf906a800b41c420480c520f2404c759800520de0d6c1f0842500421d9c3b2800d170208f2002d0791d66404c83880b5000a017c39c87670ec6490c006878b0dca175407982fb028611d42de405fa026067475990710812031405b85c30b8e05e4835800d0ece1e34212850707ba131c6c1400d816a484c921841502aa1b9423a8fd3028616f2002ceb3006e404c0ce806b20e2102406280b5000a486c35c876324261b940ae8425028641cc1ee8f79045a014c2338a68800300fc836907520e2036c8319013000241bc038800d20f209fc2fb8122801b41d483780712026067406d90631d6641c405b806320be09e402f800d0245018e83780db20e2018c9538eb31b3e34f481a4063a0e2102406280b70d721b0c8dc869712a610ac006c5590be217a2000c0db20c641c420480c500021ae436191b90d2e003421280d906aa0f743e490788003036c8319071081200042ef400da0e2036c83180d920f21024062842b0be21c2c2ac8e568003404c7599071081203143b387632426018c00280010eba003417d8ffb073e11d4659406381b6418c05b827920be018c1ea8031049d018e06d906304f2417c759808b20e100fe83890750812018c01f906f06ca02a478f80db1d66418c13f82790bc241e482f87670f92490c045c08b07de26cc8358d9f024902a683a80631d6602a4062901309323de40a1817f0f621b9224cc03f20de02a48388409018a02dc2e686b90d861e2c34b842507ba0f9424c850520d5)) (q (ReplayFast.packedGroup 6 0x195425c86e106c2017c88f8add059e003c500403981a600ec5208039008a041428e404581a64c0c2d387cf064a00ec01c8489148201141b080350c7619c431b83890349011624480d92376429c80d8ec90083050c021403b81b2122408993008073034c98185a70f9e0c9401a848901b246ec5208fa11cda3d747c78361223e481401c8131019100e67ae80cf0c76196410e86371efa0b44166822f1e7e39c47cb40358912036406993030cce18ec31586330c4a14bc298852d0a9644a40ca87eb07764bfc88f804f006a04bc6598a5d02624bd41278e1705ae0cec01c8a59034a000c7368f6b1e9a3e5c7c3861d008100e601c81a5000639dc7b28f731ea23e6c2848f88807300e42b081dd0006039c73288b101d6257a01cc733136215740d28f84806b00e406c80d32252122431d862b0c6618943f5804f006a14bc97f852d260606542a585310cce143401d80450006036c0738e751cbe1204076856101d103b664e8c8f077e31ca075c22901d3087473340e78a7217c47a48235045e08747b340db9cda3d74064cf3f027a010a022c48901a64c0c29681950072010c02280c91d2e04dc74140c982860542022c50d0a7212240698667260614c429680d90a9644a40ca852f25fe18ec31586330c4a1fac01a804f007200ec02185f1008a050c09c8a891f7608d47a440458072143424480d3260614c429680d90a9644a40ca852f25fe18ec31586330c4a1fac01a804f0076010c0228561019204dc10e8e908193087473e404581a644a42968d6103b9010e4888919077e242a01dc725008621e42d2803b019e031c78d403b807640bc7998fef20b605fc0cc83fb043a422a01dc7fb01b612040708f2b204a41440bf81c30076032437e86df0089036e7848fc91fa205fc1fd821d1fad00e606993030c4a0eec06c9129091218ec31586330fd6013c88f852f25fe14b40ca854b0a6246ec33385390be2143445580e700723ea486a9027218a3cb43928fe70ff6036a073c04f11564c0c0978cb314ba04c497a88ad1c2e0b5c19d8a6103ba3e9c7cc81a91f5500e645585f101ce00e41178235043a40da01cc0390d361662073c8ab1d323b5c7378ed31cba3a140ce813701b712042df40d981a6169c23791290912053c23586091ac2165c08881a50d960f8a069cd6101a611e206bc9dd13a20efc4e040d58926251a069c4890c76001c107828f01a60944700812705e6035c06a909f215a42d4810819d0912169c28f8609215e13948e18597022242447948cab0506047206bc0d30b4e18ec107828f1c02049c17980d7062e147c30184e50b6a044487787511f29035e06990fb08ae377a069c63b0b4e083c14792930ef10316028924e816b467c27e40b1a002080c81040a982c6293204cc3bf1efd025631d8336811746443fa8410810b27cc52d8acb03d22cea041c1e1126d020627785b10af1002635183871016002203fcf470ac23ce2034c10101fe2b4a033cb11041e327a000c20b00010196296846f11f20952031cf711f02089c73a405f9c1e36c412a80550f4d015e43e922b09a9008627384e9051100462d78274801b190c10780570cd5001614f89768003404c006800120ea0674838805f01ae144478f802120d600141ee88f702e6070c03386fc800b41d4838851101ae018c837840f033a01c40088f79001a00140c08798800b00147e9806500cf490c83880d700223de400691e51d65019602f8f1f004241ac027807320ea41c428880d7033a018c83780111ef2003400086fd0ece070c0e3910502e605d4148809507e63fec831826104ce03c40b5818303c611c2002d07520e2144406b819d001a0004002906300ce17c4034907900ca47c437e8a09038d01960088f7901c200848359075001a0192034c05f1e3e0084835804f1b9a373c142905f1bea3322033c0111ef20384010906b00be3c7c83a90710a22035c031906f081e067400684290ece1dac3b491f10cee185c41a811f16b6070c0e38475058a41b40b98341063a23e49468d7520d2107419e855920f2210c34585d6800b00447bc80e1004241ac83a90710a22035c031906f081e0674038800d036641e400284290ece47c4032c83516b611d4459906c804341d4838851100c641bc00680211d65018e809907101ae00447bc800d20ea06742888243001a018c03f906a80c7018c02f8f1e80c7013c00083ef012e33ac1af8dcf072227342ec405f9d6641c483a901300223de40bf851100c9008649f8b8707bd004601085210021008603380111b9a373c02f8069004241ac029846706ba04543b092ff01da139c2d683fd268e14b47af4021a0e23acc010806280d3004400080670336139c8db805f00d212cc233816c80d3019c088405f80223acc286906d20e2101c069806320d6119c03483dd084a017c3b3406980c641ac069806700221434006800111ee4bfc78f835f0dca41bc36183e10411018e03380110a1a0034031893f170e1cea033c0110a1a00340b980671e3e06148098ffb032e01a4835907101ae070c03fc6fd248624fc75940699d66019c78f9013030a3fec0cb80110a1a00340b9907101ae070c37e9243000237346e78721206a1d7c9494067802205cc2868eb320260196063800d0dca1afc83a8617134d017e759800d0002373c921805e80c700041ee83e50336) (q (ReplayFast.packedGroup 6 0x117403491430c4602b42368687228a1954753808902da11d40c091430caa05b423a845b1b8614848a281270bca097c18c8145026603042f687f71c920f1c62340ad8e2611a42a6879a810b01a48a185430c4e1894892871280d31794034816d08ea451404283cb24560512042c069064e05b423a9145263e156c0448dc3010a023c05681ed0a420a8455e84a704ed02b61d2914504350216290816d08ea45145858b2b094e3fac08d896f037240aa034d14502da11d40348125245610cc236868714c901a68a2803d0cf202141a480f1073a01a46e1855b0c7202b423488a90d12152447f85e705c9021640e914500d30e7411040638442051a01ed17f0079015e0ff8a76807b05b401e88e31616129c23a914500d2138402b80e30282370c031803d11c605b48a2808514e629c42418a86810b018c0fc816d007a238c2ad9145011e2a3404281eb0236157c57740e380d213848a2816d08ea015c01e88e3011204440a2406980c605b401e88e31616129c034814103f213bc8a2847512ba156c0478a8d02363fac00a8b2a80d305b401e88e31616018c2ad8475228a01a498f8111074a1c143e284a7011e253c54681b9139101a60b68679007a238c58584a700c6156c23a9145028a159c0988e17005a23ec595821b1579018e33c803d11c605b423a914509a645fc58584a700c613bc275811100d2159c5ed8e1715e62cac8158edb01c6401a034c111028a238a031c16d007a238c8bf8b0b094e134c23a863909ea172c5958e4a807b45fc031817b007a05bc2ad816d08ea0ea40c18069031206947b7418983d222f47c582311ce501a601e806302da11d40b783a903060ce40b68475228a450c6e18655044217940a28133054615a4034418382da11d48a2818191f60602092c1450bc9018e01e816f00c6134c8a18625024a370c0b68475075245140c191930a660c647d84183a6863afc0c0c5e502ff04c40a240638b62134c0bd803d02de299403140698ab605b423a83191579018e2ad816d228a450c32a8063118601a42c381dc80c71954329855b02da11d48a2817f03da0884150806282ff05b423a8f711ede24cc25184a7164101a623a88c300d2231c0f68651056e14a469083130f3a10bc2e0417b807a2efc2f2855b02de060c8a2816d007a13bc23a895d02f6040c59084a7078105ee0fc847503020ea47b7403d82de04440c1863902fe13bc0b684750ab60ea410883390b9605ec01e418382da11d41d4814082ff044460088fb08023afa0b7c17f02de0e940c1821300a21f120c1c17f02de05b423a9145263e13ac2ad87130bca25242e5808f02f707a4195416f94c605fc275846d088605bc1eb83870c5a172c0fc816d08ea4514915855b0f360fd40c48183151a3dbc7e68ea91ff23c7409c817b117d06260fc84750bca2d6400a83190b6e046c7e7417f89d645140b6847512ba05fc2f2811b054a172c423417f82da45140c1817f0891060e2f284a716c906060f68928807b413c0b68475228a4c7c7e6817306823aa401e92ad201905fe19c88e4829304c44e780191281050619c8576820325d44fb8b0502022c2209fc1411d6e04fc73e4141947205040a48fbc82f3000c0fc81791ece3dbc7b688c91ed23dac4f5858e82f3253c546820b14ad01a647080691316040c4b7417583da0dd416187290e561a9c2304171946a16020b6cdc904a505ae1828bb682d321d4081874282bf21f411d812d132e062a0aec32115c505662c1825e82ab008c8fd41518bca12a4129414f9fae405c09e8eba826f2c441078d20824b1b1c17e412386e6430c86e83e5181a1444871412185d6092a08fc67d22be37e208ec29b047104562748a4c818b145448a81270189044e33e84ac82030404197410f8c8a1292082c19f265103ce2c582e081e319f401192ea81cf0c6c36391510b5e4bc402f40c98b4e039c70980c9070a017a076c0ab234903ae175855081d314ac68c40e7a41a1b1c18d40db9b42158a06cc2ed1a89034e31d8ddc81930c6c6d840bb82061b5c6eb40a989d602a204cd03f20963714999407fa1ca44b2022c2ad0c110106111865314d6368498186390cf614b48b380410592011490786e1223e0b3c515404591f6454422783a70176473a020c6531b424c0c2d78e0f0dc20b4c70b40358c76169c26e80348077357c4c740398b9227943fa9038806b12242d380d301b246ec01a88ff016a00e41cd80410076010e27284b90a3901066a28655008a366456e800e8077169c069803501b21224902821d01b618ec8dd80b50082032401c8371260600ec129804300fe28ec62d8c3d181e08bc04c407f9cea120472f40438ac201fc7aa8e67027a010a06dc0d301b2169c01a80b5260612248dd863b0082036c1294041a23e4c0c0978041035e003a06dc0390b3a034c06c85a7006a02d4244920511fe0694274934103ed010e02189171222243448c890b0a561574265859f08ee28ba064c0390b4e00d405a848901b246ec06993030c760a3c01d8a4100821c94129804321aa12047f34041a23e4c0c0988b750cb2286201cc5a7006a02d424480d92376034c9818039051e01143e7803b218a409476a80411f45011698184890b4e18ec6a2839d0caa12e437087eb059e017a01cc5a7006a02d406988ff091203648dd93030c76204401c8d45073a) (ReplayFast.packedGroup 6 0xc40ed821d002e00b433f85ab0b6201e401b843d0c7a2fe441788b516b2156c029808d14662c540f6905480a700b42d885ab00f210f400b867f0c7a2fe44178037116a359c03b85c505e60a240474031806200b42d585b10cfe01e401b8017087a18f40298bf9105e01842bd88890ab615fc15a808d026a3132030c0790029014e03c8015103a01e40168665006e16c42d5868704d6038c2f3858905e20bcc1b6808d08320212018c63d087a199400b8079005a19fc6b38061006e16c43a6868706ce22a41e1848b06d22914029803100e62f0c04185c50afe0a2418440838b5616c42c4857f0106293c5298a6f09ee105a030c36703b60a0429b4031887a199400b803700f200b433f85b11ace1a1c31e836711520f0c2458a4500a64c4417480310a6a0e941d880c100c1021681881231e6900c601880850212025a029c63d06ce006c085804b0a6e0a24140931105d22614018c24f03cd00b601680170062359c31e8db3220d00c60168053058a11d41588323054a0124048803106aa482c5538895029a35dc07286e30aaa072c0e6815b05e9024621e8091054a092c33e8665087a126c68283432236069c007869f05a637ec0ab4091854a092c33e8665058a11d42ac849b2236003c1698ac505ea37ec0a681cb02ae09ec70a4053887a119c46f402d93ce01e400b8665087a18f4094802d08ce014c03d8363072600cc6748107004d01ee33e91ff013900b603c8037087a00b434083c3091618ac125828f05ae4bb4187402d805a04a4332843d0c7a01ec048810c80f701ec06f402d8252026401687ef013b092c52e800e805b01e400b86650c7a0274049836b05620c8c016828e813b13b4051818e8133042c276812b025201e400b8665087a18f433e843f088a11c471e914d022e33a413a409785122612048c4eb125901e603c89cd1ad901e6125807908ea024400782d305aa19ec162805d012e0a9417a8dfb00e22b140ab814d0402476413d80e5249238c434f409182c619f42d78fe307b101e604884b30c56058c33e80370cca10f423a85590496026403c83d906ca241c954849b016e106c16b81708133092c162800f00ba0b5416980a7054a0bd40ab827b012e350c56283db029a093c70a81cf0135025e125800f05a60bd402e80a702ae09ec16a82a500e20b1414b80e104024764924840f0685024634081630cfa10f41e191bb001e092c16a88de804f009c086407b80360faa01bc4b50cca450a00bc633002e4c9401b807b002e0af415d843d096a03bc6c68a30806f01ec00b82bd0c5e199421e863d01223c3401b80970132023409f4099812e01ec048843d002e3c3415e863d0c5e199401b817306e604c415d82d105e60d0433a88b5146640a482a8ed914923fa204bc07b01221d5415d82bd087a005c786810b006618f43178665006e0dcc3ac848b226a29141d5830f0106025c17986751abe28cc20c85e721b9025e44580d52159020e04682f31116179203dc017057a0aec041807a81230aec04c81e503fa03bc24e80f908f1021e0bb80d6810713ac2d883ff01222284019810d06ca229203dc017057a0aec319843d09d616c41ff8091114200cc086836f05b20f3c0564017857a0aec31780870db2005c039803300f60e041ae89c7012e03ac15d847505fa19d40468083146622d416882cf059a3b6486890bb219240a47f49087019e01c4206813d17a9025e04382bb057a005c039803306ba027404382bb057a005c03980330c5e01ec17e835d07020bcc04182ab0ade025a09fc2f3026315bc041c0150262038a00bc665027e10f404382bb057a005c019835d092e0b4416e814505fa1f5200bc14505760af409f8017087a13ac2d880831016342c905413f8c7a18bc2318087096a119c0c982bb027e05043444145857a18bc408807a81f302ac07c90f31301050615d8d1c827f482c2d88098810f0aec048805300aa013c04380ef0d0e12d40c98098812310f42d8809101ee0144905413188163a1a092c4ed1ad903be21e886b0d0e13b40438a310a9e037a071c58914bd034645a808e815b0af49548e4c813b199421e84b50e46154204cc28908f1023e51990ae811302341548a3320aa3b648438faf044e03440a19028810b00cc3aa810c805b14fc5ac4027803200bc013802d0cca22440774069815619ba01ec2c311aa040c2f24029873a00a40318521007a156c0b6806908ea0ea41c78b5904be16448608a67036a154c20f4069a2861894031803d02da11d48a285e5011201a42d7808508dd02260b68475007a1794031914511ce021688f92ab02fd01a6031816d08ea451447d813118020512014c063007a00a42d3914314ca189405a8de3240a267202bc131139e23ea014c063007a0e3c031803d0ab605b423a914500522f6c98f81310292273c0168019005e083404e81a5043e0ecc0bc40298052156c8a286392286049c3138b59159e2c3c0fc80570b0e082c04c402980c614842ad816d228a049c0fc8475075217945ac84371f9a046c014406380d202248a2816d08ea156c01e8069010a450c312865500c613b44ae87a30bca2d6410f808f146e07b409f8b0f04162b3a031cdc311fe179c4c18062810b01a427680851d8a0f0c2a68b54810b021403480899d8a1d62042c2fd007a133a034c069010a015401e87ab010a)))) (q (q (ReplayFast.packedGroup 6 0x18ec3ee878300da01c4012803f1106169c01a8b911082357c0288886807f0c1442440258e6a009401f8053060a20fc035885e80a7049c441405193e221cc6d4805c807f009431d878300da01c40288883110e169c01a8b9113e221cc6d4911c804b009401f8051860a018a01fc82d06222102012d11d0b5e1e0c036807108721efc012830510de1344439402580da01c4039401f8fba1e0c376801b00da01c402882c1007e094400f802510420184018911d00a610e43df830500e501863ee801b05821cd40308865116e21ec035c06d00de0c02030c01b058200fc12887dd004a208439a806100da01bc41f885f06022102030c7dd0dda0c1402e801f00a500963da807100de168c59889d310b216d46b48024807f006c16087dd00ea00fc41b830710f500fe3da806f00e2168c030806b107a20a41c5803e80d70c5418888090716217a030c01b000e079403087b513a61bb4374807100d601bc12e85f706220f9c426407593b220e2039c85109a2214a028c051005d013e3da88fd009d01864168305105101463ee805110660182031c307105101863ee805116210176189880e80a718ec225929310da26945c840518f6a01444e985b51afa0092028c01b00e201bc3ef80ec8097348455288fc8037006c025404f8d322202025c83b108a00de1818840806321ec1828856804b0094443402f90ce0c14422401f912a4ba4127889521fa0a6200dc01b003e00c4038806f005e225404d805d219e044a018c01b003e00c44248029093a00da01fc313100d00de31c881b09ba00dc3fc9119100500de08189ef0626205a018c01b003e00a425c881510a100be40d92a28037182c00d801f005e212401880371092206c1898305005200fc43884b510dd00fe014807108ea01fc25e8861101e04843f74037909201c403684d10f0a1dcc67b8031860a1ffa017c853060a21ca00dc01f00364472012c30510bd007e42e83051109006e31c881b1b51003e00d84ed031a4c6400b80370fde006c00b843d003e119c00f867d0c46009435e800f1ae628fa012c323029a19f40b9839b0916446c1d182a5040a041437b8329015e0f1200fc67d0c4647fc00792970929006e276801f030a00bc8e88025003500be00f81850212042c03a8017087a18f4018802f0cc21d04125870f057e07546748275006f16bc1f6402f806200bc00b887d003200ce2f3825b0bc900c600b82ee805f007c084801700660bb44d1401fa1f6007c01780310067068c1548868806310f4786801f06ba49fc697801710fa00c453a8988806334bc00f86f109da10f4786838506e248cc00b801916b2097c3bd8c6d08fe28cc0508440805b2a2c28c401f802e43ec00f802d09da48cc00c9177030d00b621e8f0d09da48cc69780170c7a0aa401683930f4622d48ce821b011100b6177824b1bb1007e87d84ed246618f42d8844b003e0aa4030401f887a277c049844b0b624acc05e401b91ca29342b84019802e006425a80631809006633d88e500361c6c00d867b11ca07c400b843d0cba19ec00c90fb11ca006c51f8289041e11d400a81f505de135c0d6833306a64cec377875b083a42d485490af215a3ca401f90008037005c00c867b139a1dea00cc01911e613b44e380170c7a034c27a8a33116a0bbc8574019802e10f432e867b130a239438d8a3f003e00643e989c700360bbc6ef8a331ffa42ac7c880d7005a035200dc01b00a2012c2718014803f005c177867b130a23944e3865d002e10f438d81ad147e377c519835326763ff4855801f010e3c92016c0ff02a62bda00fca332039005e31e843d0cca005c03c802d003e00dc03982fd0e11007e092801f0c7a1994016843d03ae01e48ce81fc803f007c21e867d0c561994125857d05a60b5c487401f803e1a0433e802d058a10f423a839b07560eb488d91fb00620ef41e18ac5091622548f082a50746092c1a1814d05a6103c0728032806300b403c91fb0cfa446c1cd801f058a11d4018836d09160a941d1829704960d0c070807105a6069c2078033940e0bd46fd8263017e055c8ec9248806310f43328495025201ea016c079006e005c21e863d005a34bc018805300663c3445083bd14861a04144804f024e0342027c5fb0cca0dac144804f0cea22d4519808921a215fc0d8404f8a160b5c8cd8d7d116a28cc041403380a600c40168d2f00f200dc00b843d0c7a013c10c8033011a01dc285919b1afa22d4519808305ae42ba041cfaf1db23fa486e81390fd101de33a8a46806700c4027821900a6005c0168079006e10f431e84eb0b6203dc37889e7006604a4041807705a6176400784468107092c472404f8062014c2ac8079006e00b4697863d0d92013c27585b1024e018203bc2df00c3291c344404f811a0e4c0278605116a28cc044908720aa426405c8f2e80a701e401b8017005a34bc21e80530cfe1a1c2d885ab1ace0ef4236852506e2127417988b5215e28cc33787dd0f3e15045ac4053805a00dc02984eb09da0a24179851680a700dc31e8e08806300c44728079006e01ca018c02d006e10f401880610b561c74029406180f200dc00b806100e70c3c14740618cca18f45428d6680a73c3404b4031805a34bc03c8037002e199421e863d0b120a3c6b38a85002a260c78685e721ba0a24519402d8cca10f431e802d0cfe) (q (ReplayFast.packedGroup 6 0x2427883dd1abe007c0128007003a06b433d85af00160d2419982510cce12ec0998f271ffe3b2c7ed901f00fa031c3428706800b005400f8025001a049c003820f0cf616bc0058349051a007400480a9139a00640d681510cde1f8c35987151b560e340588004800f005400680250b5e11ac00a80070716003415380d307e600449678531049d0096333888c803f135c00ec015001a18949928015001a049c32d865d1abe034c33380f5003e118c25d400d802a019c0068d610ef1006e29680330f4e11ba006c7791abe005400388fb1a220794006801d08aa011400d401d80120054003820f11f6003431d84d711d600742768191031a01b422f843d003f0544016401d8cce0bbc0048015000e23ec68881e5001a18ec33d801b0c9e164c0358d3e8037083c900866f0fba1f8c359801b0062097a00dc727007a0adc224400d8ef235843bc820f0cba0054006806f0cbe196c004834102e60e2c22487fd0df6235400d8b1109b200741838ae9008e2baa00eca7f14fa0efc087401b841e012c18282b7062210c46fb8a9e801b196c3fe80150ef20e2c0064009802a00249828667003600941c587bf02ca007c107861b1802007425f812f009a01a401d404d804a083c0048667003e4c141c5801d097e00b6333859a804b00249828667098a00240888667004a00b47c982ef01563eca016c009034900969829200803718ec33d8025000d002633d8009104a001a004d1a109be034c33d800914c62b242a687ef249d0026333867b0036290c2a687ef0011006e333930500360e2c261801d9abe059a00dd1a109be034c9274009a60a0e1c38d84c2800701dc6ed802907320ab40398045006a169c31d85f1003a226c2ad85e50b66016468780710ce2002425a807b04aa088402b83dd07a201d424d862d0c6243e405a88ff080a01340d292a500064bec0168403019a109c3e1876311b6006c1038f751ef501d603b83990b4e00d402c8ddb00e601d469b80fb02aa23ec875407580ee376c43e80570b4e00a4039801d113600d41cc8059001201ec12a8221096a343c2ad82ad09de01340888075018204b447d8a0d026a26ba03ac077005200246ed85a7006a0e6402c8073003a226c03f40578b4e01dc6ed802900e6007444d803507320164004807b04aa12d40388671055a011431d807906c201d4344400980ee0e642d3803500b2156c6ed8073008a16cc2f280290c76032425e8253044200246f4811b00f20c6434487ef0b1a1194231816108d60c8402b8ae30efe3d12038c5a7006a0e6403b80591bb601cc02285b30ab60eec6a282211d62000432b805700e2318462384f9058d016601483490776488c312805908c611ba03fc07b04aa011497d407b8b4e16841d6848523f6025203ac49b10fa01d427889db02bd01e6125927301e101de03980450732169c35b82af00f219645ba9143113601dc00e807b25f6018623a863b0a5a15f40308cfa80f718ec16b856b03a20b4c2b691fb08a501de03c8073095601da03cc0d900ef0e640398e2f008a37f2004c0090189007600e915125e21b1c96140758aea3f8c1da4073824e43ea038c16b16590116186806f006a011490f806f008a01c401a849f0976166c1078e9c808b169c4158045046501c619a830d0b4e178c4088045018501be2d384390ef101b633d91c880d7454447d844e80d30c1425080170fba1c9c0f28771007a179430a919511a9019e1c5877880771cf4471403196162afc26c4017802e02ac01840178076005c2b2403b815619bc03387bb00d202ac337849d0a0200ea034c0ab234a019c3378069095e23b2034c0ab234a2ca405591a517ee019e05591a501661cfc337402b82ba2c5a00dc01b0dcd009e4938b908043009c0158539002a00840348b17162203b432087dd00ce0dc42db806b051202940fd406b8f6a14a41e688f5055225ca010c02700560084055806b00c614e400a81ef0fba2c5c5828b11161e16142e48b030b520fda035c539002a02ac0f787db21d21f743da879f00d22c5c5888b0f1ac646448b2837107720dcc360825309fe2c22034c02700c707b42ad40278a7200540558063004e01a2015c539002a02ac0f2802b00c601a63ee81ee80570794013c6630a72005405580630fba03b403481510e7e027c0158d2f0d3a009a031c79f026e348487a40618ab20e6c16283a3023e47ec05382f505aa055c152827b250a053470a81c9039e093c04d405da3ee2c4a029c7d9052501461ba81ed02ea184c30a854520060a52027c551096a00a4176404b86221ad201fc305171d00de243922a806719846cc402f9a8a376c1dd86571b42049c1a78032804b138410a401fa60a4b1200dc01f006e006a00fc30b0037006c00f8025041e00bc027901910c900be00d820f00a6014400f802f0582012c076803f1175014e012801b0ef6014400f802f003603b4027805310be00fe247803e809f006c00f80ed01560144012802f116e123c027405383da006c00f80ed005e357c413402580a2007c00d805310b2411c44b801b0c820092029c7930ab5014612f801b003e014400d802f0c8e1904029883f1abe217a029c01b0c8e0c144308305005e006c3208d5f110d014668f855a809f19ac3218858807f452c42c403182a219ba012c5950035007e017801f004a1f740278030804b) (ReplayFast.packedGroup 6 0x1fbc18c8342802b00346d584db0626046c4dc855f1321003e2f290fb000a00a40068b1716162b3c00784b504a6120c571400f8022003487d8b0b159e2c5c29c85e5000a1954004802b15c60ae40078101002a43fa007cb050c9a17940028029093a002431c8da9161213dc2268d03001e1ac40fd853b0296149408c84ef051e0cb439240158a7217944ba81a5022204040dc84e1071e07ec7ad400f89ee003a006c001001a216c00280d9001b003400a80050052002400b84390979005600280150012039c6d8401780020832006c011000a0054001800904aa459c6a285730019004600080ca801b00143298015009e156c33d80090c72017c707852d0716213c0ec81a50021002e6898974800335b4000800b0aca00346ef90fa801b001417590fa8003002c2ac8001002e001412f89830ab6162c00e82eb001a0c2c00580050ab2005c00085e71306097c2ad858b003a0bac00481bd254618e45f780191b52009200ec0db0009002e0008559003a179c4c181bd00120014821800500124a8c00f801d04be005c010800b004a1fbc0168c11181630345818c070a5613dc21887f31f6d00b60028029093a00042ac898304be005c0168c3f189213dc8ea8458805b097c295802d187203cc2ad402d8a561b4c0748b0b16421edc218926a804b2fbc5f38be90da62f82005c00b002d008600491fd0009007e0008559003a260c12f80170012001431c8b6b00322d7400f92a316ca1b4c6d48b62803f0904078401d802e002400291fd003e2d8c00e84f709fe2d9412984e924d1007600280090aca47f400f8b63002e00742e485590ab6000c5ac85870a4e08843248d5912960efc053926d16b9007e00b801d0b9200142ac85650ab6000c5ac8587001208848fe820b072e00e417a808b05522f9c95184f717d1007600285590aca156c0018b59001208848fe8b6b187e082c17a856f184610c409d8b108033097c00b856508962d640ac8080802f0004945400f88621a4a000d0fb000a0054001825f0cf6156400486390052156c2c5800109724a4c6af81a50222088400b82f88003000400484391ad9000600280150ab235b40078009000a18e46d4929b002a0e2c2ac8005002a0884001825f0ab6162c2f280190416000480b81431d7500660028029093a0054001825f0ca62b3c5b28b5f02d22d72000c5590442082c0008017038a053a00bc20b1f0500461a48b7a801f000c329833107e1003657d80dd0f95002e18f8a4b0ab5002687d80050052002400685af0b622c446088b590ab6003c25c8c2300161792007c0050cfe1a1c006934104be16bc5ac80090b62156c2c88b1103da3044128863918920c14211831320aa3b6413282690f22424c84c8f2f04f2091c12b400d801205f2005c10300a10026343867f000a0034004825f26821332004c00d0d0e002400a80d30999002600680090b724afa004c5f1001a0024007855b00220c1c2c88305162e29dc567802b0c9a16c415c8a03053a002c1128349067e426a008c00d0d0e19fc5ac8a4d0999003e002802f099a00362ad800d0d0e19fc007825f0b222d645268564801f0014343867f26821592006c009000a1a1c33f800d04be000c9a08b59001e156c2db80110caa35142f286870cfe4d0400181f9005218e400b8aa30afe00dc6bd40178d0e19fc00b4011800a0024006825f0ab61a1c33f9341000607e45ac85b72096003c31c8011002f0d24122904d0a8e4172008c2210afd003e0028003002a003c4fb400d8d0e19fc0068a4d06f1003e1888ab8801b003400a8b9c801b2b8c0068b590cfe1a1c52685ce801b00245a2855b0a5216e4326800f001a0c5c3488a0307f21fc40f6879f0f6a2c0c4188d62801f16e42d884371a421e7c3e39229152100362ad86070017193434380050016003429485b900522aa47dc81fb0972275a006cb0307720efc58484710d8210b40fd8556801716e47d6879f0f8e49c42fe40099bb60012003c30b0491001600280071ad9001695b80050582005c3ee879f0a72005410789f718ce018c69040078012001495b82c1002e1f743cf820f072a34846b1804906e219043f186b30f6a15944b18b0303f644ec007800704be016c316856e8013001495b83950a52190411f855a800b0e546b692b7001215945ac820f089643ec002812704be4a2c8d287e30d66481c013830500ba2c2a004cb59256e083c01a825f00162c44004830d000a06ea004d2b7162200d412f863b0b5e35b4819855b162e04740048afa80172d6401a825f060a2e5c0058311256e083c8d68005226e2ae2005cd6d0b5e0c145cb803504be18ec87d8009a0664adc10791372515001e00b87dd0f3e358c1b887db21d21f8c35987b508a20dcc1298009000e097a004cd630b72481c21a8376800f00842f24005802a0034002867b022a35b2002c01d1abe0054006801f004a001c0f981f5000a12740a8881106661bbc4118490800b0034093825f0cf6009400f8015001a16bc003800b0692004400280fd00a61792002c01500220e2c107866f0fc61acc3ee8771000a0074004860b157e4a6c3cb8b9f060a2c62008c015003e00940068007041e19ec2d7800b0692007400481ad01620044012801f0666357c00680190c8e09c440682170ddd0066012820f00220a3417b85128023001400a800d01a6))) (q (ReplayFast.packedGroup 4 0x156c17585e5093a040c4f684b100a20ee40df81b700262f8200acd89001a00146ed8afa8007000406580051a8a00141ce8009000a36c400680151c1e01546ed8003001e196431c84bd002e226c167801b04e60e0a00bc0550a5a005c10c82d705a607dc13984530c5a243a00bcd990d920eb403040158a5a196431c867b1b86368425e8015118a0b4c0ec40159b420b3470b400f8012001431c8da91ad9003600290fb005212740088655001a002431c800f16b216cc7078db10a5a02d412a837101ce4c6424287a7002a2c5c5858b0500561134584867d09a6472200ac00521f600440078b59001236c470781e506e216cc2f28029093a02ec0028011001e2d640048db101ce4c64188852d016a383c12a87a71556112c6cb400f9ada001487d8029002a12d42ad800f03da14e40048019003e1e6c00b84ef003a18241548846803f008c15880f1232635cc0fc4019a1f600140148015096a156c00781ed0a7218e400c868105960ac200cd0fb000a0024007879b002e13bc00c83490c1200762ad81ed04be1644182802720a9005e00b8019800a35140084017800a43ec0148015096a14e40fc8ebf180217942ad8017069229748ac8236802f21fc1a8825f04ce16443ec8724802b001487d800f0bca00a400680090c72094c25e80151b52) (q (ReplayFast.packedGroup 3 0x2d12000c0030002001c63080050cf6002431c92930419001e0038003001200142398db12606039a003c00b0002001c4958d450009001e005800112560014175800b000e0014001800b1d864c14020400b800a000c0008009161e002c58b89f7260a088c981804100c9002e00180050016094c25b80291b21002e00280030016010c582400b801a2b3c3458005001218e40158ae30bca0ae4291826d0e622c243b88da90015003600280030012228c57d8ae3087604849514003801a0014001812121f5000e00180090fde35b2001c60b001e000c239400f97fe003c00a803f002a1594008800316b200340028d45073a) (ReplayFast.packedGroup 1 0xb060a35b4001800521f600a425b82530bca12e400080090c7213a49498da917162e3c09084ff0d06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38697 : (runProg 6 (evenMask 217) (s38697,get4 s38697 0) p38697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h64 h68 h76 h80 h84 h87 h90 h93 h100 h104 h111 h116 h117 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38697 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4004 u36 36) u76 76) u100 100),(R (R Z7360 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5085 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1976 u104 104),(R Z5647 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2908,(R Z6528 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z269,(R (R Z4407 u93 93) u117 117),(R Z7615 u111 111),Z269⟩,⟨(R u7 Z1141 7),(R Z5201 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5765,Z2207,Z2207⟩,⟨(R u126 Z3198 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z453,(R (R Z4825 u76 76) u93 93),Z453,Z453⟩,⟨(R Z1473 u61 61),(R Z5350 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2417,Z6036,Z2417,Z2417⟩,⟨Z3473,(R Z6899 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4948 u90 90) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1743,(R Z5513 u93 93),Z1743,Z1743⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨Z3733,(R Z7104 u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4147 u84 84),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5113 u84 84) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2038,(R (R Z5667 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u121 Z2953 121),(R Z6592 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4590,(R Z7742 u28 28),(R u7 Z305 7)⟩,⟨Z1206,(R Z5234 u93 93),Z1206,Z1206⟩,⟨Z2245,Z5815,Z2245,Z2245⟩,⟨Z3319,(R Z6793 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u3 3),(R Z4850 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1566,(R Z5375 u90 90),Z1566,Z1566⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z6080,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3548,(R Z6993 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R Z4978 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5537 u93 93),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6328 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3778,Z7152,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4259 u90 90) u93 93),Z7500,(R u1 Z41 1)⟩,⟨Z1041,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1041,Z1041⟩,⟨(R u121 Z2117 121),(R (R Z5684 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6668 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4739 u36 36) u76 76) u100 100),(R Z7813 u116 116),(R u71 Z331 71)⟩,⟨(R u30 Z1305 30),Z5277,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5855,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3357,(R (R Z6819 u28 28) u68 68),Z3357,Z3357⟩⟩,⟨⟨Z555,(R Z4883 u76 76),Z555,Z555⟩,⟨Z1606,(R (R Z5414 u90 90) u117 117),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z6138,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3620,(R Z7048 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z779,Z5010,Z779,Z779⟩,⟨Z1885,(R Z5561 u93 93),Z1885,Z1885⟩,⟨Z2831,(R Z6384 u104 104),Z2831,Z2831⟩,⟨Z3824,(R (R Z7192 u28 28) u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4315 u93 93),Z7570,(R Z162 u3 3)⟩,⟨Z1105,(R Z5185 u84 84),Z1105,Z1105⟩,⟨Z2171,(R (R Z5701 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u121 Z3058 121),(R Z6732 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4784 u76 76) u90 90),(R Z7850 u111 111),(R u1 Z389 1)⟩,⟨Z1387,(R (R Z5327 u90 90) u93 93),Z1387,Z1387⟩,⟨(R u126 Z2382 126),(R Z5980 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R (R Z6883 u68 68) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z4919 u84 84),Z625,Z625⟩,⟨(R u65 Z1694 65),(R (R Z5445 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6208,Z2623,Z2623⟩,⟨Z3677,(R (R Z7077 u80 80) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),Z5055,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R (R Z5587 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2857,Z6452,Z2857,Z2857⟩,⟨Z3861,(R Z7256 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4059 u90 90),(R Z7398 u80 80),(R u1 Z12 1)⟩,⟨Z924,(R Z5094 u84 84),Z924,Z924⟩,⟨(R u7 Z1986 7),(R (R Z5654 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6544 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z288,Z4467,(R Z7627 u111 111),Z288⟩,⟨(R u7 Z1148 7),(R Z5208 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,Z5787,Z2223,Z2223⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6760 u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z473,(R Z4837 u76 76),Z473,Z473⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5355 u36 36) u90 90) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2426,Z6046,Z2426,Z2426⟩,⟨Z3500,(R Z6915 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z696,(R (R Z4954 u36 36) u100 100),Z696,Z696⟩,⟨Z1756,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1756,Z1756⟩,⟨Z2671,Z6292,Z2671,Z2671⟩,⟨Z3739,(R Z7116 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4191 u90 90),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z974,(R Z5119 u84 84),Z974,Z974⟩,⟨Z2054,(R (R Z5671 u36 36) u100 100),Z2054,Z2054⟩,⟨(R u121 Z2957 121),(R Z6610 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4630,(R (R Z7752 u28 28) u116 116),(R u7 Z314 7)⟩,⟨Z1223,Z5246,Z1223,Z1223⟩,⟨Z2252,Z5820,Z2252,Z2252⟩,⟨Z3325,(R Z6802 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z535,(R (R Z4864 u76 76) u117 117),Z535,Z535⟩,⟨Z1577,(R Z5381 u90 90),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z6092 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R (R Z6999 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4991 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,(R Z5544 u93 93),Z1803,Z1803⟩,⟨(R u126 Z2812 126),(R (R Z6340 u80 80) u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3786,(R Z7161 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4267 u36 36) u90 90) u100 100),(R Z7523 u28 28),(R u1 Z45 1)⟩,⟨Z1049,(R Z5167 u84 84),Z1049,Z1049⟩,⟨(R u121 Z2125 121),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R Z6688 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4750 u76 76),(R (R Z7825 u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5288 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5867,Z2310,Z2310⟩,⟨Z3375,(R (R Z6841 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z564,(R (R Z4900 u76 76) u117 117),Z564,Z564⟩,⟨Z1637,(R Z5421 u93 93),Z1637,Z1637⟩,⟨Z2592,(R Z6150 u104 104),Z2592,Z2592⟩,⟨Z3642,Z7054,Z3642,Z3642⟩⟩,⟨⟨Z811,Z5016,Z811,Z811⟩,⟨Z1895,(R Z5567 u93 93),Z1895,Z1895⟩,⟨Z2836,Z6404,Z2836,Z2836⟩,⟨Z3828,(R (R Z7200 u80 80) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4374 u36 36) u93 93) u100 100),(R Z7588 u28 28),Z194⟩,⟨Z1115,(R (R Z5189 u84 84) u117 117),Z1115,Z1115⟩,⟨Z2180,(R (R Z5705 u36 36) u100 100),Z2180,Z2180⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6737 u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R (R Z5331 u90 90) u93 93),Z1393,Z1393⟩,⟨(R u126 Z2390 126),(R (R Z5992 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,Z6887,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u93 93),Z4927,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5449 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6224 u111 111),Z2651,Z2651⟩,⟨Z3692,Z7087,Z3692,Z3692⟩⟩,⟨⟨Z875,(R (R (R Z5061 u36 36) u84 84) u100 100),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5591 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6468,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3868,(R (R Z7285 u104 104) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4068 u93 93),(R Z7412 u80 80),(R u1 Z16 1)⟩,⟨(R Z940 u3 3),(R (R Z5104 u84 84) u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1993 7),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6554 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z292,(R (R Z4487 u36 36) u100 100),(R (R Z7650 u28 28) u116 116),Z292⟩,⟨Z1191,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1191,Z1191⟩,⟨(R Z2236 u111 111),(R Z5792 u117 117),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6780 u68 68) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4841 u36 36) u76 76) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4967 u36 36) u93 93) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1760 u100 100),(R (R (R Z5525 u36 36) u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2679,(R Z6304 u80 80),Z2679,Z2679⟩,⟨Z3756,(R (R Z7132 u28 28) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4207 u36 36) u100 100),(R (R Z7488 u80 80) u116 116),(R u65 Z33 65)⟩,⟨Z982,(R Z5126 u84 84),Z982,Z982⟩,⟨(R u57 Z2089 57),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6628,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4646,(R (R Z7763 u28 28) u111 111),(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5253 u36 36) u100 100),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2261,Z5829,Z2261,Z2261⟩,⟨Z3333,(R Z6807 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R Z543 u76 76),(R Z4868 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1586,(R Z5389 u90 90),Z1586,Z1586⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z7032 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4997 u36 36) u100 100),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1814 u100 100),(R Z5550 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2818 126),Z6356,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3800,(R Z7167 u111 111),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4275 u90 90),(R Z7550 u116 116),(R u65 Z69 65)⟩,⟨Z1076,(R Z5171 u84 84),Z1076,Z1076⟩,⟨Z2136,(R (R Z5693 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z6708 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4755 u76 76) u84 84),(R (R Z7835 u104 104) u116 116),(R u7 Z340 7)⟩,⟨Z1370,(R Z5316 u90 90),Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),Z5872,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R (R Z6853 u68 68) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z606,(R (R Z4905 u84 84) u90 90),Z606,Z606⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5427 u93 93) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2608 u116 116),Z6172,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,(R Z7066 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,(R Z5574 u93 93),Z1908,Z1908⟩,⟨Z2840,Z6416,Z2840,Z2840⟩,⟨Z3835,(R Z7213 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4387 u93 93),(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5193 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2187,Z5717,Z2187,Z2187⟩,⟨Z3107,(R (R Z6743 u68 68) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5335 u90 90) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2396,(R Z6008 u68 68),Z2396,Z2396⟩,⟨Z3445,(R Z6891 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4938 u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1712,(R (R Z5453 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2657,Z6240,Z2657,Z2657⟩,⟨Z3708,(R Z7092 u111 111),Z3708,Z3708⟩⟩,⟨⟨Z885,(R (R Z5069 u84 84) u117 117),Z885,Z885⟩,⟨Z1960,(R (R Z5595 u36 36) u100 100),Z1960,Z1960⟩,⟨Z2878,(R Z6488 u116 116),Z2878,Z2878⟩,⟨Z3882,(R Z7293 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4122 u84 84),(R (R Z7442 u80 80) u116 116),(R u65 Z21 65)⟩,⟨Z958,(R (R Z5109 u84 84) u93 93),Z958,Z958⟩,⟨(R u71 Z2016 71),(R (R Z5663 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6572,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,Z4524,(R (R Z7725 u104 104) u116 116),Z296⟩,⟨Z1199,(R Z5228 u93 93),Z1199,Z1199⟩,⟨(R Z2240 u111 111),Z5801,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z6787 u68 68) u80 80),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z493,(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117),Z493,Z493⟩,⟨Z1554,(R Z5363 u90 90),Z1554,Z1554⟩,⟨(R (R Z2480 u46 46) u64 64),Z6068,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3528,(R Z6940 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R Z4972 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2692 u36 36),(R Z6316 u80 80),(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3762,Z7139,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4239 u117 117),(R Z7496 u104 104),(R u1 Z37 1)⟩,⟨Z1023,(R (R (R Z5132 u36 36) u84 84) u100 100),Z1023,Z1023⟩,⟨(R u57 Z2099 57),(R (R Z5680 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4707,(R Z7774 u116 116),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5257 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,Z5836,Z2280,Z2280⟩,⟨Z3351,(R (R Z6815 u68 68) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4876 u76 76),Z548,Z548⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5397 u90 90),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2560,Z6124,Z2560,Z2560⟩,⟨Z3609,Z7040,Z3609,Z3609⟩⟩,⟨⟨Z771,(R (R Z5001 u36 36) u100 100),Z771,Z771⟩,⟨Z1871,(R (R Z5555 u93 93) u117 117),Z1871,Z1871⟩,⟨Z2827,Z6368,Z2827,Z2827⟩,⟨Z3806,(R Z7185 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4295 u90 90),(R Z7562 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5181 u84 84),Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5697 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R (R Z6716 u68 68) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4768 u76 76) u90 90),(R (R Z7844 u104 104) u116 116),(R u7 Z344 7)⟩,⟨Z1376,(R Z5321 u90 90),Z1376,Z1376⟩,⟨Z2346,(R Z5968 u68 68),Z2346,Z2346⟩,⟨Z3388,(R (R (R Z6876 u68 68) u104 104) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4911 u84 84),Z618,Z618⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6188,Z2613,Z2613⟩,⟨Z3665,(R (R Z7072 u28 28) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),Z5048,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u117 117),(R Z5579 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2848,(R Z6432 u104 104),Z2848,Z2848⟩,⟨Z3854,(R Z7228 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u93 93),(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5197 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z5728 u117 117),Z2196,Z2196⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6749 u68 68) u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4819 u76 76) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1453 30),(R (R Z5339 u90 90) u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2407,(R (R Z6024 u68 68) u116 116),Z2407,Z2407⟩,⟨Z3469,Z6895,Z3469,Z3469⟩⟩,⟨⟨(R u30 Z655 30),(R Z4942 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1731,Z5502,Z1731,Z1731⟩,⟨(R Z2661 u116 116),(R Z6256 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,(R Z7097 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R Z5628 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2897,Z6508,Z2897,Z2897⟩,⟨(R Z3975 u76 76),Z7316,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4019 u76 76),(R Z7367 u111 111),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5087 u84 84) u90 90),Z917,Z917⟩,⟨Z1977,(R Z5649 u117 117),Z1977,Z1977⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6532,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z270,(R Z4411 u93 93),(R Z7621 u116 116),Z270⟩,⟨(R u7 Z1143 7),(R Z5203 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z5768,Z2212,Z2212⟩,⟨(R u126 Z3204 126),(R Z6757 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R (R (R Z4826 u36 36) u76 76) u100 100),Z456,Z456⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2418,Z6040,Z2418,Z2418⟩,⟨Z3488,Z6900,Z3488,Z3488⟩⟩,⟨⟨(R u30 Z669 30),(R Z4949 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1744,(R (R Z5517 u93 93) u117 117),Z1744,Z1744⟩,⟨Z2667,(R Z6276 u104 104),Z2667,Z2667⟩,⟨Z3735,(R Z7105 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4160 u84 84),(R (R Z7452 u28 28) u80 80),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),(R (R Z5114 u84 84) u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2044,(R (R (R Z5668 u36 36) u100 100) u117 117),Z2044,Z2044⟩,⟨(R u121 Z2954 121),(R Z6596 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4595,(R (R Z7743 u28 28) u104 104),(R u7 Z306 7)⟩,⟨Z1207,(R (R Z5235 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2246,Z5817,Z2246,Z2246⟩,⟨Z3320,(R Z6795 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z518 u3 3),(R Z4857 u76 76),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1568,(R Z5376 u90 90),Z1568,Z1568⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6082 u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3550,(R Z6995 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4979 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5538 u93 93) u117 117),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6330 u80 80) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3780,(R Z7156 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4260 u90 90) u93 93),(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨Z1044,(R Z5140 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z5685 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4745 u76 76),(R Z7817 u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5278,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5860,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3359,(R (R Z6829 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z557,(R (R Z4885 u76 76) u117 117),Z557,Z557⟩,⟨(R u30 Z1608 30),(R Z5416 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6140,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3633,Z7049,Z3633,Z3633⟩⟩,⟨⟨Z780,Z5012,Z780,Z780⟩,⟨Z1888,(R (R Z5562 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2832,(R Z6392 u111 111),Z2832,Z2832⟩,⟨Z3825,(R Z7195 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4319,(R Z7578 u28 28),(R (R Z163 u3 3) u36 36)⟩,⟨Z1108,(R Z5186 u84 84),Z1108,Z1108⟩,⟨Z2173,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2173,Z2173⟩,⟨(R u121 Z3059 121),(R (R Z6733 u68 68) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R (R Z7852 u111 111) u116 116),(R u1 Z392 1)⟩,⟨Z1389,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R Z5984 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z6884,Z3424,Z3424⟩⟩,⟨⟨Z626,(R Z4921 u90 90),Z626,Z626⟩,⟨(R u65 Z1695 65),(R (R Z5446 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6212,Z2632,Z2632⟩,⟨Z3689,(R Z7078 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z859,(R (R Z5057 u84 84) u90 90),Z859,Z859⟩,⟨Z1931,(R (R Z5588 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2859,(R Z6456 u28 28),Z2859,Z2859⟩,⟨Z3862,(R Z7262 u111 111),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4060 u90 90),(R (R Z7401 u28 28) u80 80),(R u1 Z13 1)⟩,⟨Z926,(R Z5101 u84 84),Z926,Z926⟩,⟨(R u7 Z1987 7),(R (R Z5655 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6548 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,(R (R Z4472 u36 36) u100 100),(R (R Z7630 u111 111) u116 116),Z289⟩,⟨(R u7 Z1149 7),(R (R Z5210 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z5789,Z2224,Z2224⟩,⟨Z3211,(R (R Z6762 u68 68) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z484,(R (R (R Z4838 u36 36) u76 76) u100 100),Z484,Z484⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5356 u36 36) u90 90) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2427,Z6048,Z2427,Z2427⟩,⟨Z3501,Z6918,Z3501,Z3501⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4956,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1757,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1757,Z1757⟩,⟨Z2673,(R Z6294 u80 80),Z2673,Z2673⟩,⟨Z3750,Z7124,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4192 u90 90),(R (R Z7483 u80 80) u111 111),(R u65 Z30 65)⟩,⟨Z976,(R Z5121 u84 84),Z976,Z976⟩,⟨(R Z2055 u36 36),(R (R Z5672 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2958 121),(R Z6612 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4636 u117 117),(R (R Z7754 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1224,(R (R Z5248 u36 36) u100 100),Z1224,Z1224⟩,⟨Z2254,Z5822,Z2254,Z2254⟩,⟨Z3326,(R (R Z6803 u68 68) u111 111),Z3326,Z3326⟩⟩,⟨⟨Z538,(R Z4865 u76 76),Z538,Z538⟩,⟨Z1578,(R Z5382 u90 90),Z1578,Z1578⟩,⟨(R u57 Z2518 57),(R Z6094 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7020 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4992 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z5546 u93 93),Z1805,Z1805⟩,⟨(R u126 Z2813 126),(R (R Z6344 u80 80) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3787,Z7162,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4268 u36 36) u90 90) u100 100),(R (R Z7529 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5168 u84 84) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R (R Z5690 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z6692 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4751 u76 76) u84 84),(R Z7828 u116 116),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z5302,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5868,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R (R Z6844 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4901 u76 76),Z599,Z599⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5423 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2596,(R Z6152 u104 104),Z2596,Z2596⟩,⟨Z3644,Z7055,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5017 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R (R Z5568 u93 93) u117 117),Z1897,Z1897⟩,⟨Z2837,Z6408,Z2837,Z2837⟩,⟨Z3829,(R Z7205 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4376 u36 36) u93 93) u100 100),(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5190 u84 84),Z1118,Z1118⟩,⟨Z2183,(R (R Z5706 u36 36) u100 100),Z2183,Z2183⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6738 u28 28) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4797 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R (R Z5332 u90 90) u93 93),Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z5996 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z6888,Z3430,Z3430⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R u65 Z1703 65),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z6228 u116 116),Z2652,Z2652⟩,⟨Z3694,Z7088,Z3694,Z3694⟩⟩,⟨⟨Z877,(R Z5064 u84 84),Z877,Z877⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5592 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2875 u87 87) u117 117),Z6472,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨Z3875,(R Z7287 u111 111),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4076 u36 36) u100 100),(R (R Z7413 u28 28) u80 80),(R u1 Z17 1)⟩,⟨(R Z941 u3 3),(R (R Z5105 u84 84) u93 93),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1995 7),(R (R Z5660 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R (R Z6560 u28 28) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R (R Z4488 u36 36) u100 100),(R (R Z7680 u104 104) u116 116),Z293⟩,⟨Z1193,(R Z5224 u93 93),Z1193,Z1193⟩,⟨(R Z2237 u111 111),Z5795,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6782 u68 68) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4842 u36 36) u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2472,Z6060,Z2472,Z2472⟩,⟨Z3519,(R Z6932 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4968 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1761 u100 100),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2681,(R Z6308 u80 80),Z2681,Z2681⟩,⟨Z3757,(R Z7133 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4211,Z7490,(R u65 Z34 65)⟩,⟨Z983,(R (R (R Z5128 u36 36) u84 84) u100 100),Z983,Z983⟩,⟨(R u57 Z2091 57),(R (R Z5677 u36 36) u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6632,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4648,(R (R Z7764 u28 28) u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R (R Z5254 u36 36) u100 100) u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2269,Z5831,Z2269,Z2269⟩,⟨Z3335,(R (R Z6808 u28 28) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z544 u76 76),(R Z4869 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1589,(R Z5394 u90 90),Z1589,Z1589⟩,⟨(R u121 Z2547 121),(R Z6112 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R (R Z7034 u111 111) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z762,(R (R (R Z4998 u36 36) u100 100) u117 117),Z762,Z762⟩,⟨(R Z1815 u100 100),(R Z5551 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2821 u117 117),Z6360,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3801,(R Z7168 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4283 u90 90),(R Z7555 u116 116),(R u65 Z70 65)⟩,⟨Z1077,(R Z5176 u84 84),Z1077,Z1077⟩,⟨Z2145,(R (R (R Z5694 u36 36) u100 100) u117 117),Z2145,Z2145⟩,⟨(R u121 Z3045 121),(R Z6712 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),(R Z7838 u116 116),(R u7 Z341 7)⟩,⟨Z1372,(R Z5317 u90 90),Z1372,Z1372⟩,⟨(R Z2342 u111 111),(R Z5956 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3384,(R Z6863 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z609,(R (R Z4907 u84 84) u93 93),Z609,Z609⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5428 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2610 u116 116),(R Z6176 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,(R Z7068 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),Z5035,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,(R Z5576 u93 93),Z1919,Z1919⟩,⟨Z2842,Z6420,Z2842,Z2842⟩,⟨Z3837,(R Z7217 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4391 u93 93),(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5194 u90 90) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,Z5720,Z2188,Z2188⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6744 u68 68),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4815 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2402,(R (R Z6012 u68 68) u104 104),Z2402,Z2402⟩,⟨Z3446,Z6892,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4939 u90 90),Z652,Z652⟩,⟨Z1718,Z5480,Z1718,Z1718⟩,⟨Z2658,Z6244,Z2658,Z2658⟩,⟨Z3710,(R Z7093 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z897,(R Z5072 u84 84),Z897,Z897⟩,⟨Z1968,(R (R Z5596 u36 36) u100 100),Z1968,Z1968⟩,⟨Z2884,Z6492,Z2884,Z2884⟩,⟨Z3883,(R Z7294 u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u84 84),(R (R Z7446 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5110 u84 84) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R (R Z5664 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),Z6576,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z297,Z4531,(R Z7732 u116 116),Z297⟩,⟨Z1200,(R Z5229 u93 93),Z1200,Z1200⟩,⟨(R Z2241 u111 111),Z5806,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R (R Z6788 u68 68) u80 80) u104 104),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z503,(R (R (R Z4846 u36 36) u76 76) u100 100),Z503,Z503⟩,⟨Z1557,(R Z5366 u90 90),Z1557,Z1557⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6070,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3545,(R (R Z6944 u80 80) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),(R Z4973 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1765,Z1765⟩,⟨Z2735,(R Z6318 u80 80),Z2735,Z2735⟩,⟨Z3763,(R Z7143 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4243,Z7497,(R u1 Z38 1)⟩,⟨Z1027,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1027,Z1027⟩,⟨(R u57 Z2102 57),(R (R Z5681 u36 36) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6652,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4719 u117 117),(R (R Z7789 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5267,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u100 100),Z5842,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3352,(R (R Z6816 u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z550,(R (R Z4879 u76 76) u117 117),Z550,Z550⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5407 u90 90),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2563,Z6128,Z2563,Z2563⟩,⟨Z3610,Z7042,Z3610,Z3610⟩⟩,⟨⟨Z773,Z5002,Z773,Z773⟩,⟨Z1876,(R Z5556 u93 93),Z1876,Z1876⟩,⟨Z2828,Z6376,Z2828,Z2828⟩,⟨Z3808,(R Z7188 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4300 u90 90) u117 117),(R (R Z7564 u111 111) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5182 u84 84),Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5698 u36 36) u100 100) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R (R Z6721 u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4770 u76 76) u93 93),(R (R (R Z7846 u104 104) u111 111) u116 116),(R u71 Z363 71)⟩,⟨Z1379,(R Z5322 u90 90),Z1379,Z1379⟩,⟨(R Z2347 u111 111),(R (R Z5970 u68 68) u80 80),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3390,(R (R Z6878 u68 68) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z4914 u84 84),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5439 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,Z6192,Z2618,Z2618⟩,⟨Z3666,(R Z7074 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),Z5050,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),(R Z5580 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2849,(R Z6440 u111 111),Z2849,Z2849⟩,⟨Z3858,(R Z7253 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z247,(R Z4399 u93 93),(R Z7602 u111 111),Z247⟩,⟨(R u7 Z1135 7),(R Z5198 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z5729,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6750 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4822 u76 76) u93 93) u117 117),Z436,Z436⟩,⟨(R u30 Z1455 30),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2411,(R Z6028 u68 68),Z2411,Z2411⟩,⟨Z3470,(R Z6896 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z657,(R Z4945 u90 90),Z657,Z657⟩,⟨(R Z1734 u36 36),(R Z5505 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u116 116),Z6260,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3716,Z7098,Z3716,Z3716⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5077 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1973 u104 104),Z5631,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6512,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7322 u28 28),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4051 u84 84),(R Z7375 u116 116),(R u1 Z6 1)⟩,⟨Z919,(R (R (R Z5090 u36 36) u84 84) u100 100),Z919,Z919⟩,⟨(R u7 Z1981 7),Z5651,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6536 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z271,(R Z4415 u93 93),Z7622,Z271⟩,⟨(R u7 Z1145 7),(R Z5205 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2217,Z5771,Z2217,Z2217⟩,⟨(R u126 Z3205 126),(R Z6758 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R Z4829 u76 76),Z459,Z459⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2423,(R Z6042 u80 80),Z2423,Z2423⟩,⟨Z3489,(R Z6902 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z683,(R Z4950 u90 90),Z683,Z683⟩,⟨Z1746,(R Z5518 u93 93),Z1746,Z1746⟩,⟨Z2668,(R Z6284 u111 111),Z2668,Z2668⟩,⟨Z3737,Z7106,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4171 u84 84),(R (R Z7472 u80 80) u116 116),(R u65 Z27 65)⟩,⟨Z971,(R (R (R Z5115 u36 36) u84 84) u100 100),Z971,Z971⟩,⟨(R Z2052 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2955 121),Z6600,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4603,(R Z7747 u28 28),(R u7 Z308 7)⟩,⟨Z1208,Z5238,Z1208,Z1208⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨Z3321,(R (R Z6796 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z519 u3 3),(R Z4862 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1569,(R Z5377 u90 90),Z1569,Z1569⟩,⟨Z2507,(R Z6084 u104 104),Z2507,Z2507⟩,⟨Z3551,(R (R Z6996 u28 28) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),Z4983,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5541 u93 93),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6332 u80 80) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3782,(R Z7158 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4263 u90 90),Z7518,(R u1 Z43 1)⟩,⟨Z1046,(R Z5146 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2121 121),(R (R Z5686 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R (R Z6680 u104 104) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4746 u76 76),(R Z7821 u116 116),Z334⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5864 u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3372,(R Z6835 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z559,(R Z4888 u76 76),Z559,Z559⟩,⟨(R u30 Z1609 30),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6144,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3635,(R Z7050 u111 111),Z3635,Z3635⟩⟩,⟨⟨Z782,Z5013,Z782,Z782⟩,⟨Z1893,(R Z5563 u93 93),Z1893,Z1893⟩,⟨Z2833,(R Z6396 u116 116),Z2833,Z2833⟩,⟨Z3826,(R (R Z7197 u80 80) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4347,Z7584,(R (R Z164 u3 3) u36 36)⟩,⟨Z1109,(R (R Z5187 u84 84) u117 117),Z1109,Z1109⟩,⟨Z2175,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2175,Z2175⟩,⟨(R u121 Z3060 121),(R Z6734 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4793 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R (R Z5329 u90 90) u93 93),Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z5988 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z6885,Z3425,Z3425⟩⟩,⟨⟨Z629,(R Z4923 u93 93),Z629,Z629⟩,⟨(R u65 Z1698 65),(R (R Z5447 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6216 u104 104),Z2634,Z2634⟩,⟨Z3690,(R (R Z7080 u80 80) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z864,(R (R Z5059 u84 84) u93 93),Z864,Z864⟩,⟨Z1937,(R (R Z5589 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2868,Z6460,Z2868,Z2868⟩,⟨Z3863,(R Z7270 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4064,(R Z7407 u80 80),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5102 u84 84) u93 93),Z935,Z935⟩,⟨(R u7 Z1990 7),(R (R Z5656 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R (R Z4475 u36 36) u100 100),(R Z7631 u111 111),Z290⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨Z2225,Z5790,Z2225,Z2225⟩,⟨Z3231,(R (R Z6764 u68 68) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4839 u36 36) u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5357 u36 36) u90 90) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,Z6050,Z2454,Z2454⟩,⟨Z3503,Z6919,Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4961,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1758,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1758,Z1758⟩,⟨Z2675,(R Z6296 u80 80),Z2675,Z2675⟩,⟨Z3753,(R Z7126 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4199 u93 93),(R (R Z7484 u80 80) u116 116),(R u65 Z31 65)⟩,⟨Z977,(R (R Z5123 u84 84) u117 117),Z977,Z977⟩,⟨Z2083,(R (R Z5673 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z6614,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4640,(R (R Z7757 u28 28) u116 116),(R u7 Z316 7)⟩,⟨Z1228,(R (R Z5250 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2255,Z5827,Z2255,Z2255⟩,⟨Z3327,(R (R Z6804 u68 68) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z540 u76 76),(R Z4866 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1579,(R Z5385 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z6100,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7025 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4994 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,(R (R Z5547 u93 93) u117 117),Z1808,Z1808⟩,⟨(R u126 Z2815 126),(R Z6348 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3789,(R Z7163 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4271 u90 90),(R Z7537 u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5169 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z5691 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6700,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z7830 u111 111) u116 116),(R u7 Z338 7)⟩,⟨Z1368,(R (R Z5313 u90 90) u93 93),Z1368,Z1368⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z603,(R Z4903 u76 76),Z603,Z603⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5424 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2605,(R Z6160 u111 111),Z2605,Z2605⟩,⟨Z3645,Z7061,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z5020,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z5571 u93 93),Z1899,Z1899⟩,⟨Z2838,(R Z6410 u28 28),Z2838,Z2838⟩,⟨Z3830,Z7211,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4379 u93 93),(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5191 u84 84),Z1121,Z1121⟩,⟨Z2185,(R (R Z5707 u36 36) u100 100),Z2185,Z2185⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6741 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4798 u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5333 u90 90) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6000 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z6889,Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),Z4931,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1704 65),(R (R Z5451 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6232,Z2655,Z2655⟩,⟨Z3696,(R Z7090 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z879,(R Z5065 u84 84),Z879,Z879⟩,⟨Z1956,(R (R Z5593 u36 36) u100 100),Z1956,Z1956⟩,⟨(R Z2876 u87 87),(R Z6476 u104 104),(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨Z3880,(R Z7288 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4083,(R Z7419 u80 80),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z942 u3 3),(R (R Z5107 u84 84) u93 93),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1996 7),(R (R Z5661 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R (R Z4503 u36 36) u100 100),(R (R Z7695 u28 28) u116 116),Z294⟩,⟨Z1195,(R Z5225 u93 93),Z1195,Z1195⟩,⟨(R Z2238 u111 111),Z5796,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4843 u36 36) u76 76) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6062 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,(R Z6933 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z4969 u93 93),Z705,Z705⟩,⟨(R Z1762 u100 100),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2684,(R (R Z6310 u28 28) u80 80),Z2684,Z2684⟩,⟨Z3759,(R (R Z7135 u28 28) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,Z4224,(R Z7491 u28 28),Z35⟩,⟨Z986,(R (R (R Z5130 u36 36) u84 84) u100 100),Z986,Z986⟩,⟨(R u57 Z2093 57),(R (R Z5678 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R Z6636 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4679 u117 117),(R (R (R Z7766 u28 28) u111 111) u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5255 u36 36) u100 100),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2271,(R Z5832 u117 117),Z2271,Z2271⟩,⟨Z3337,(R (R Z6813 u68 68) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z545,(R (R Z4872 u76 76) u117 117),Z545,Z545⟩,⟨Z1598,(R Z5395 u90 90),Z1598,Z1598⟩,⟨(R u121 Z2548 121),Z6116,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7036 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z765,(R (R Z4999 u36 36) u100 100),Z765,Z765⟩,⟨(R Z1816 u100 100),(R Z5552 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2825,(R Z6362 u28 28),Z2825,Z2825⟩,⟨Z3803,(R (R Z7170 u111 111) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4284 u90 90),(R (R Z7559 u104 104) u116 116),(R u65 Z71 65)⟩,⟨(R u30 Z1078 30),(R Z5178 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5695 u36 36) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6713 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z7840 u111 111) u116 116),(R u7 Z342 7)⟩,⟨Z1373,(R Z5319 u90 90),Z1373,Z1373⟩,⟨(R Z2344 u111 111),(R Z5960 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3385,(R (R Z6867 u68 68) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z612,(R (R (R Z4909 u36 36) u84 84) u100 100),Z612,Z612⟩,⟨Z1659,(R Z5430 u93 93),Z1659,Z1659⟩,⟨Z2611,Z6180,Z2611,Z2611⟩,⟨Z3661,(R Z7069 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),Z5036,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2843,Z6424,Z2843,Z2843⟩,⟨Z3839,Z7223,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4392 u93 93),(R (R Z7594 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5195 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z5725,Z2189,Z2189⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6745 u68 68) u111 111),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4816 u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1449 30),(R (R Z5337 u90 90) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2403,(R Z6016 u68 68),Z2403,Z2403⟩,⟨Z3447,Z6893,Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R (R Z4940 u36 36) u90 90) u100 100),Z653,Z653⟩,⟨Z1729,Z5481,Z1729,Z1729⟩,⟨Z2659,Z6248,Z2659,Z2659⟩,⟨Z3712,Z7095,Z3712,Z3712⟩⟩,⟨⟨Z909,(R (R (R Z5074 u84 84) u90 90) u93 93),Z909,Z909⟩,⟨Z1969,(R (R Z5597 u36 36) u100 100),Z1969,Z1969⟩,⟨Z2885,(R Z6496 u28 28),Z2885,Z2885⟩,⟨Z3884,(R Z7300 u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2022 71),(R (R Z5665 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6580,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,(R Z4539 u117 117),(R (R Z7738 u28 28) u111 111),Z298⟩,⟨Z1203,(R Z5230 u93 93),Z1203,Z1203⟩,⟨Z2242,(R Z5807 u117 117),Z2242,Z2242⟩,⟨Z3317,(R (R Z6789 u68 68) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z509,(R (R (R Z4847 u36 36) u76 76) u100 100),Z509,Z509⟩,⟨Z1558,(R Z5370 u90 90),Z1558,Z1558⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6072,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3546,Z6955,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4975 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1779,Z1779⟩,⟨Z2738,(R Z6320 u80 80),Z2738,Z2738⟩,⟨Z3775,Z7146,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4251,(R Z7498 u111 111),(R u1 Z39 1)⟩,⟨Z1032,(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),Z1032,Z1032⟩,⟨(R u121 Z2112 121),(R (R Z5682 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4734 u76 76),(R (R Z7794 u111 111) u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5268,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5847 u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3353,(R Z6817 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z551,(R Z4881 u76 76),Z551,Z551⟩,⟨(R Z1604 u87 87),(R Z5409 u90 90),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2570,(R Z6130 u28 28),Z2570,Z2570⟩,⟨Z3611,(R Z7043 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z776,Z5007,Z776,Z776⟩,⟨Z1877,(R Z5558 u93 93),Z1877,Z1877⟩,⟨Z2829,Z6380,Z2829,Z2829⟩,⟨Z3818,(R Z7189 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z152,(R Z4307 u90 90),(R Z7566 u116 116),Z152⟩,⟨(R Z1099 u54 54),(R (R Z5183 u84 84) u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2164,(R (R Z5699 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u121 Z3056 121),(R Z6725 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z4772 u36 36) u76 76) u100 100),(R (R Z7848 u104 104) u116 116),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨Z1381,(R (R Z5323 u90 90) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2377 126),(R (R Z5972 u68 68) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R (R Z6879 u68 68) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z621,(R Z4915 u84 84),Z621,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5443 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z6196 u28 28),Z2619,Z2619⟩,⟨Z3670,(R Z7075 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5583 u93 93) u117 117),Z1924,Z1924⟩,⟨Z2850,(R Z6444 u116 116),Z2850,Z2850⟩,⟨Z3859,(R (R Z7254 u28 28) u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,(R Z4402 u93 93),Z7606,Z267⟩,⟨(R u7 Z1137 7),(R Z5199 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,Z5731,Z2200,Z2200⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6751 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4823 u76 76) u93 93),Z440,Z440⟩,⟨Z1458,(R Z5342 u90 90),Z1458,Z1458⟩,⟨Z2412,Z6030,Z2412,Z2412⟩,⟨Z3471,Z6897,Z3471,Z3471⟩⟩,⟨⟨(R u30 Z658 30),(R Z4946 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1736 u36 36),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2663 u116 116),Z6264,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3718,Z7100,Z3718,Z3718⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R Z5643 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6516 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z3979 u76 76) u84 84),(R (R Z7357 u28 28) u104 104),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,(R Z7392 u111 111),(R u1 Z7 1)⟩,⟨Z922,(R Z5091 u84 84),Z922,Z922⟩,⟨(R u7 Z1984 7),(R (R Z5653 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6538 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z287,(R Z4419 u93 93),(R (R Z7625 u104 104) u116 116),Z287⟩,⟨(R u7 Z1146 7),(R Z5207 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2219,Z5772,Z2219,Z2219⟩,⟨(R u126 Z3207 126),(R (R Z6759 u68 68) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z461,(R (R Z4834 u76 76) u117 117),Z461,Z461⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5354 u36 36) u90 90) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2425,(R Z6044 u80 80),Z2425,Z2425⟩,⟨Z3498,(R Z6907 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z687,(R Z4951 u90 90),Z687,Z687⟩,⟨Z1755,(R Z5520 u93 93),Z1755,Z1755⟩,⟨Z2670,(R Z6288 u116 116),Z2670,Z2670⟩,⟨Z3738,Z7111,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4187 u84 84),(R (R Z7477 u80 80) u116 116),(R u65 Z28 65)⟩,⟨Z973,(R Z5118 u84 84),Z973,Z973⟩,⟨(R Z2053 u36 36),(R (R Z5670 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2956 121),Z6604,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4624,(R Z7748 u28 28),(R u7 Z309 7)⟩,⟨Z1222,Z5239,Z1222,Z1222⟩,⟨Z2249,(R Z5819 u117 117),Z2249,Z2249⟩,⟨Z3322,(R (R Z6801 u68 68) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z531,(R Z4863 u76 76),Z531,Z531⟩,⟨Z1574,(R (R Z5378 u90 90) u117 117),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z6090 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6997 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u3 3),(R Z5542 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2809 126),(R Z6336 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3784,(R Z7160 u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4266 u36 36) u90 90) u100 100),(R Z7520 u116 116),(R u1 Z44 1)⟩,⟨Z1047,(R Z5165 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2123 121),(R (R Z5688 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R (R Z6684 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4747 u76 76) u117 117),Z7822,(R u7 Z335 7)⟩,⟨Z1358,Z5284,Z1358,Z1358⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3373,(R (R Z6837 u68 68) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z561,(R (R Z4899 u76 76) u117 117),Z561,Z561⟩,⟨Z1614,(R Z5420 u93 93),Z1614,Z1614⟩,⟨(R (R Z2586 u54 54) u58 58),Z6148,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3641,(R Z7051 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z783,Z5015,Z783,Z783⟩,⟨Z1894,(R Z5565 u93 93),Z1894,Z1894⟩,⟨Z2834,Z6400,Z2834,Z2834⟩,⟨Z3827,(R Z7198 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R Z4371 u93 93),(R Z7586 u116 116),(R (R Z166 u3 3) u36 36)⟩,⟨Z1114,(R (R Z5188 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2177,(R (R (R Z5704 u36 36) u100 100) u117 117),Z2177,Z2177⟩,⟨Z3071,(R Z6735 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4794 u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,(R (R Z5330 u90 90) u93 93),Z1391,Z1391⟩,⟨(R u126 Z2388 126),(R (R Z5990 u28 28) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R Z6886 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨(R u65 Z1700 65),(R (R Z5448 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6220,Z2635,Z2635⟩,⟨Z3691,Z7082,Z3691,Z3691⟩⟩,⟨⟨Z866,(R Z5060 u84 84),Z866,Z866⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5590 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6464,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨Z3866,(R Z7281 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4067 u93 93),(R (R Z7409 u80 80) u116 116),(R u1 Z15 1)⟩,⟨(R Z938 u3 3),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1992 7),(R (R Z5658 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R (R Z4476 u36 36) u100 100),(R Z7632 u116 116),Z291⟩,⟨Z1187,(R Z5222 u93 93),Z1187,Z1187⟩,⟨Z2230,Z5791,Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6779 u68 68) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4840 u36 36) u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2459,Z6052,Z2459,Z2459⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4966 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1759 u100 100),(R (R (R Z5524 u36 36) u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,(R Z6300 u80 80),Z2677,Z2677⟩,⟨Z3754,(R Z7130 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),(R (R (R Z7486 u80 80) u111 111) u116 116),(R u65 Z32 65)⟩,⟨Z980,(R Z5124 u84 84),Z980,Z980⟩,⟨(R u57 Z2086 57),(R (R Z5675 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),(R Z6620 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4644,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5252 u36 36) u100 100),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2258,(R Z5828 u117 117),Z2258,Z2258⟩,⟨Z3328,(R Z6805 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z541 u76 76),(R Z4867 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1585,(R Z5387 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z6104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R (R Z7029 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4995 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u100 100),(R Z5548 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2816 126),Z6352,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3799,(R (R Z7165 u104 104) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4272 u90 90),Z7542,(R u65 Z68 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5170 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2131,(R (R Z5692 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u57 Z3033 57),(R (R Z6704 u111 111) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7831 u111 111),(R u7 Z339 7)⟩,⟨Z1369,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5871 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,(R (R Z6847 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z605,(R Z4904 u84 84),Z605,Z605⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5426 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2607 u116 116),Z6168,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,Z7062,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),Z5021,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R (R Z5573 u93 93) u117 117),Z1902,Z1902⟩,⟨Z2839,(R Z6412 u28 28),Z2839,Z2839⟩,⟨Z3833,(R Z7212 u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4383 u93 93),(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5192 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2186,Z5714,Z2186,Z2186⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6742 u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4803 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R Z6004 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z6890,Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),(R Z4937 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1706,(R (R Z5452 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2656,(R Z6236 u80 80),Z2656,Z2656⟩,⟨Z3707,Z7091,Z3707,Z3707⟩⟩,⟨⟨Z882,(R Z5068 u84 84),Z882,Z882⟩,⟨Z1957,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1957,Z1957⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6484 u111 111),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3881,(R (R Z7290 u111 111) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,(R (R Z7421 u80 80) u116 116),(R u65 Z20 65)⟩,⟨(R Z943 u3 3),(R (R Z5108 u84 84) u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1997 7),(R (R Z5662 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6568 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4511 u36 36) u100 100),(R Z7720 u111 111),Z295⟩,⟨Z1197,(R Z5227 u93 93),Z1197,Z1197⟩,⟨Z2239,(R Z5798 u117 117),Z2239,Z2239⟩,⟨(R Z3259 u128 128),(R (R Z6786 u68 68) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4844 u36 36) u76 76) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1553,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6064 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,(R Z6939 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z4971 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1763,Z1763⟩,⟨(R Z2691 u36 36),(R (R Z6312 u28 28) u80 80),(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3760,Z7138,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,Z7495,(R u1 Z36 1)⟩,⟨Z989,(R (R (R Z5131 u36 36) u84 84) u100 100),Z989,Z989⟩,⟨(R u57 Z2095 57),(R (R Z5679 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),(R Z6644 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4691,(R (R Z7768 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R (R Z5256 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2274,(R Z5834 u117 117),Z2274,Z2274⟩,⟨Z3341,(R Z6814 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z547,(R Z4875 u76 76),Z547,Z547⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5396 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2556 u117 117),Z6120,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,(R Z7038 u80 80),Z3608,Z3608⟩⟩,⟨⟨Z770,(R (R Z5000 u36 36) u100 100),Z770,Z770⟩,⟨Z1817,(R Z5554 u93 93),Z1817,Z1817⟩,⟨Z2826,(R Z6364 u28 28),Z2826,Z2826⟩,⟨Z3805,Z7179,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4291 u90 90),(R Z7561 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5180 u84 84),Z1079,Z1079⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5696 u36 36) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6715 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4767 u76 76) u84 84),(R Z7842 u116 116),(R u7 Z343 7)⟩,⟨Z1375,(R Z5320 u90 90),Z1375,Z1375⟩,⟨(R Z2345 u111 111),(R Z5964 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3386,(R (R Z6871 u68 68) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4910 u84 84),Z615,Z615⟩,⟨(R u1 Z1663 1),(R (R Z5431 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),Z6184,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R Z7071 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5047 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u117 117),(R Z5578 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2846,Z6428,Z2846,Z2846⟩,⟨Z3840,(R Z7225 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4395 u93 93),(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5196 u36 36) u90 90) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z5727,Z2194,Z2194⟩,⟨(R Z3120 u128 128),(R (R Z6746 u68 68) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4818 u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),(R (R Z5338 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2404,(R (R Z6020 u68 68) u111 111),Z2404,Z2404⟩,⟨Z3449,Z6894,Z3449,Z3449⟩⟩,⟨⟨Z654,(R Z4941 u90 90),Z654,Z654⟩,⟨Z1730,Z5487,Z1730,Z1730⟩,⟨(R Z2660 u116 116),Z6252,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,Z7096,Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),Z5616,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2888,Z6500,Z2888,Z2888⟩,⟨Z3885,(R Z7301 u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4127 u84 84) u90 90),(R (R Z7449 u28 28) u80 80),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z5112 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5666 u36 36) u100 100),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2952 121),(R Z6584 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4543,(R (R Z7739 u28 28) u116 116),(R u7 Z304 7)⟩,⟨Z1205,(R (R Z5231 u93 93) u117 117),Z1205,Z1205⟩,⟨Z2243,Z5810,Z2243,Z2243⟩,⟨Z3318,(R (R (R Z6791 u68 68) u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z4848 u36 36) u76 76) u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1560,(R Z5372 u90 90),Z1560,Z1560⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z6076,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4976 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5532 u93 93),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6324 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3776,(R Z7147 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4255 u90 90),(R Z7499 u116 116),(R u1 Z40 1)⟩,⟨Z1038,(R (R (R Z5135 u36 36) u84 84) u100 100),Z1038,Z1038⟩,⟨(R u121 Z2115 121),(R (R (R Z5683 u36 36) u100 100) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z6664 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4736 u76 76),(R (R Z7810 u104 104) u116 116),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5270,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2291 u76 76),Z5854,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3355,(R Z6818 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z553,(R Z4882 u76 76),Z553,Z553⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5410 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2576,Z6136,Z2576,Z2576⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩,⟨⟨Z777,(R Z5008 u117 117),Z777,Z777⟩,⟨Z1879,(R Z5559 u93 93),Z1879,Z1879⟩,⟨Z2830,(R Z6382 u104 104),Z2830,Z2830⟩,⟨Z3823,(R Z7191 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,(R Z4311 u90 90),(R Z7568 u28 28),Z158⟩,⟨Z1103,(R Z5184 u84 84),Z1103,Z1103⟩,⟨Z2166,(R (R Z5700 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u121 Z3057 121),(R Z6731 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,(R Z4774 u76 76),(R (R Z7849 u111 111) u116 116),Z387⟩,⟨Z1384,(R Z5324 u90 90),Z1384,Z1384⟩,⟨(R u126 Z2380 126),(R Z5976 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R (R (R Z6881 u68 68) u111 111) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z623,(R Z4916 u84 84),Z623,Z623⟩,⟨(R u65 Z1692 65),(R (R Z5444 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6200,Z2620,Z2620⟩,⟨Z3672,(R Z7076 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z854 65),(R Z5053 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R Z5585 u93 93),Z1925,Z1925⟩,⟨Z2856,Z6448,Z2856,Z2856⟩,⟨Z3860,(R (R Z7255 u28 28) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z268,(R Z4403 u93 93),Z7612,Z268⟩,⟨(R u7 Z1139 7),(R Z5200 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,Z5759,Z2206,Z2206⟩,⟨(R u126 Z3197 126),(R Z6753 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z452,(R (R Z4824 u76 76) u93 93),Z452,Z452⟩,⟨Z1461,(R Z5349 u90 90),Z1461,Z1461⟩,⟨Z2413,Z6032,Z2413,Z2413⟩,⟨Z3472,(R Z6898 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨(R Z1738 u36 36),(R Z5511 u93 93),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2664 u116 116),Z6268,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3719,Z7101,Z3719,Z3719⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,Z5644,Z1975,Z1975⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6524 u111 111),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7358 u28 28),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38697 ok38697)
