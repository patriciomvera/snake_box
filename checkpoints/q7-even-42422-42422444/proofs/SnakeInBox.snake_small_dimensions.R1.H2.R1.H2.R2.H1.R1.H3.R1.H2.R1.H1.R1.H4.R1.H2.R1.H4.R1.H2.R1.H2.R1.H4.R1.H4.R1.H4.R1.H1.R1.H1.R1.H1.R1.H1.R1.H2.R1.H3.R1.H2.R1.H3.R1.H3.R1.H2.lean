import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s41543 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211615) (lf 1044943977952362558) (lf 90117)) (node (lf 10805829787) (lf 8412490002516081475612) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421881) (lf 9150485882748046737466) (lf 106115691421881) (lf 106115691421881)) (node (lf 127558718603460) (lf 96766956077076) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 9740205152082650513412) (lf 837755296490422283) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88255274378863047984037892) (lf 1116987273641295912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 24696963152) (lf 6272640667264605274138) (lf 24696963152) (lf 24696963152))) (node (node (lf 11879456909) (lf 119856096297012) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580074636) (lf 819749695953223724) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 855785093397463048) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 1044926384021225508) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 109956934729739) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1035937872303685684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 828750301761896460) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 999900283755282474) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597573) (lf 3285391) (lf 999906875724726340) (lf 1597573)) (node (lf 10625756967207516225552) (lf 8043600157037493141532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 900825484362317888) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 999880487445659668) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 102263641554984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 1008906378532012072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 5682263782215928414216) (lf 128107132035269) (lf 128107132035269)) (node (lf 958565) (lf 909828290133966874) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 900819990360948790) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 1044942874816839688) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 127555698196516) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868947) (lf 125353386082390) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834533905444192282) (lf 1117019159478976564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610177917086) (lf 855780695619387404) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 999903582692819006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 1071971067906162768) (lf 4630585349)) (node (lf 123708011454609) (lf 8486367050803601473564) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940559313576148996) (lf 8486529200181396406336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 882802294054748182) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 253963) (lf 136347495235591) (lf 253963) (lf 253963)) (node (lf 10994520702000933650442) (lf 981894675969933352) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663171) (lf 828747002958528520) (lf 1663171) (lf 1663171)) (node (lf 136356019617974) (lf 828753601639006240) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10537312403) (lf 981886982408585274) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 8412724198492798189612) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 5903624713299868942348) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 127555161341990) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 1026943867054456843) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685107357) (lf 900819986804178998) (lf 12685107357) (lf 12685107357)) (node (lf 123710025113761) (lf 891789697939456012) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 130857454403694) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 8412724189696705167388) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 1044939577221431318) (lf 892973) (lf 892973))) (node (node (lf 1433735) (lf 1116987273641295879) (lf 1433735) (lf 1433735)) (node (lf 1351139264859291660) (lf 1035953265466703912) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (node (lf 893021) (lf 882793493800976416) (lf 893021) (lf 893021))) (node (node (lf 10805764245) (lf 105562445103168) (lf 10805764245) (lf 10805764245)) (node (lf 11437512780695877238806) (lf 981886979388424244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 7010438364923710062604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 7674737338654227218470) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 819740897712603164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405471) (lf 9150593966940080570422) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892579) (lf 828747003763834900) (lf 1892579) (lf 1892579)) (node (lf 3260753) (lf 1071965575314260038) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3440993) (lf 999903577189843006) (lf 155655)) (node (lf 10671579287) (lf 864776894657495068) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 1035930175722405946) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 7305766418486741418004) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 981870486713761803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125355869642914) (lf 109955995041832) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 7010528444612839030810) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 125351036878859) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8486322023603420708908) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 101164197281800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3449251) (lf 882802294994272292) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1008916277022687304) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 125351037157428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 8781370831999322030092) (lf 6510338127) (lf 6510338127)) (node (lf 3506477) (lf 107764488994884) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1044949476047454278) (lf 1597575)) (node (lf 123705863954589) (lf 9150404801462079504412) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 7674539171474529533974) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95117487743109) (lf 109960223064104) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035923583015338118) (lf 900822184887795752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747652) (lf 7305577260705321746440) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147495) (lf 855768597501820954) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1008906381149601846) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 8265042159511796252716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 891802892078989348) (lf 3260687) (lf 3260687))) (node (node (lf 8043618171440365453450) (lf 126453166162006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 8043618185729653817398) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051105) (lf 999895883695505420) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522875) (lf 107763951403076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 130857453863000) (lf 2483200005)) (node (lf 2885984291) (lf 8265042150715703230492) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 1008916274136924232) (lf 13490495683) (lf 13490495683)) (node (lf 1117020816129425608) (lf 999895884366594070) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 94561490010123) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 1117002666804314152) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027415749) (lf 1044919785072312328) (lf 14027415749) (lf 14027415749)) (node (lf 1693419988264583256) (lf 855780696961564704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312389) (lf 1008908577555300363) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 792714907673067532) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 891813892429758502) (lf 3244315) (lf 3244315))) (node (node (lf 10478164980977407000588) (lf 1117015860944044043) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787617948) (lf 8486403093894271664182) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709957996704) (lf 8191264172823892541452) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211591) (lf 936853188446388286) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 109960223064075) (lf 188423) (lf 188423)) (node (lf 55528088969251) (lf 9150611967044938924060) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217785703672605851654) (lf 1117012562409111638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 936831191771381782) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695919) (lf 100059182432267) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 837764092583641132) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 792727002032717832) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 1044943975939096608) (lf 7449862207) (lf 7449862207))) (node (node (lf 12416458903) (lf 1008911878707740736) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 1116994970222805044) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765561280206010400794) (lf 5903651734897633214476) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 936839987864404006) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413179532) (lf 85767678656540) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911309471) (lf 7379562422871689527354) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859747) (lf 693635712381304852) (lf 1859747) (lf 1859747)) (node (lf 3490135) (lf 127557308973136) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 7674737355146901635140) (lf 286739)) (node (lf 14966579351) (lf 1008892084880834588) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 8486484160886587736122) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012120989734) (lf 8781532965983954173972) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 352267) (lf 1116978478555529244) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 125351036878888) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 122057602801758) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 8191120065332397817882) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 136347495333895) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 15101206729) (lf 7305766411889671651336) (lf 15101206729) (lf 15101206729)) (node (lf 3211529) (lf 96768029818916) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 1035937872303685643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1026940568519524404) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 7453232280287582666764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 12349472856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1071965570348023878) (lf 1335443)) (node (lf 10805813393) (lf 8264979100320919928860) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 8191075027137100775446) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 119852807553035) (lf 95118293049477) (lf 95118293049477)) (node (lf 22542605918217) (lf 1026922976333217832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 792716006916276232) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974935) (lf 891797394520850458) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 1035927978913873974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 981879282807259180) (lf 105564995960976) (lf 105564995960976)) (node (lf 1720468) (lf 8191291192222633558024) (lf 1720468) (lf 1720468)) (node (lf 3178773) (lf 999889283538681892) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 1008926172627337306) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 127555697999884) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408193) (lf 127556637818950) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 981870486714236956) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 8265123239698251857992) (lf 1646789) (lf 1646789)) (node (lf 16040681643) (lf 891813891356016662) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187975) (lf 94567060389932) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 126450683002920) (lf 12550791339) (lf 12550791339)) (node (lf 13960298692) (lf 7674566185375712411656) (lf 13960298692) (lf 13960298692)) (node (lf 136905775456441) (lf 1071953479075741728) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777031044682629126) (lf 1035930177937129530) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387172460461703188) (lf 100061329932340) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426882121) (lf 7305577262904345001996) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391773) (lf 999900283486847014) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638235) (lf 1117018060974129252) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592311) (lf 1026920777310191670) (lf 4362592311) (lf 4362592311)) (node (lf 1859683) (lf 8781587004781436207116) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 774704906874748956) (lf 1237127) (lf 1237127)) (node (lf 24741763391493) (lf 837764092583575592) (lf 24741763391493) (lf 24741763391493)) (node (lf 113812943986883) (lf 1035953265466703958) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449927759) (lf 127553415872534) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 105557411659787) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511141) (lf 981879282806980652) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 882802293115224072) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 1044949473497317408) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416360585) (lf 1026926274868150283) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669463) (lf 1008911876090232884) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 7010456379322219577356) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 101166882308138) (lf 3424553) (lf 3424553))) (node (node (lf 4228128799) (lf 1116978477548240924) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299262110) (lf 8412580091001303466042) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604257418382426148) (lf 7674566191972782178324) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293529) (lf 127558248497246) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 936856480538820676) (lf 1106053)) (node (lf 53330676293661) (lf 6863008536317934354460) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 9150593969139103825978) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726957799) (lf 8781541973183208931348) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1400971) (lf 94560953106443) (lf 1400971) (lf 1400971)) (node (lf 56628540203047) (lf 864791188308672552) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 999895884635029530) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 837769590141796363) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 7379562415175108132908) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 1044939576281907208) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 855785095276511268) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 119855827861590) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 1035951066443415604) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 7453250294686092181516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 891817191635730494) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3375481) (lf 999910174259609674) (lf 1089541)) (node (lf 123705863938193) (lf 864776896133988380) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530236715075) (lf 8412697187890150195264) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870067985174806694) (lf 792724803948953622) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 125353654517800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 162730472669192) (lf 981890277923356712) (lf 162730472669192) (lf 162730472669192)) (node (lf 12175256455500754599946) (lf 675614716802023432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 127553684307994) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 864793387331960843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 8265123224305089069100) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 127552476348424) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162391) (lf 101166882275366) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1117012563415990362) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 8265006136212335362102) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517664) (lf 8781505939988143390732) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522881) (lf 122057602613336) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 1116978477548617756) (lf 11476983971) (lf 11476983971)) (node (lf 1876165) (lf 8412724213885960978504) (lf 1876165) (lf 1876165)) (node (lf 15973564586) (lf 7305766419586253045782) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302667) (lf 1008900883591462956) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1035947767908483112) (lf 24741897609229) (lf 24741897609229)) (node (lf 13960249484) (lf 7231862342004387381256) (lf 13960249484) (lf 13960249484)) (node (lf 140754200477880) (lf 855771896036704288) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 1035927976698888244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510664) (lf 8191020978444014092300) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3522845) (lf 855775194571587622) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 1117019159478976523) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228309039) (lf 8412697182392592056374) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 8781650055176219508748) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 936857586492899398) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 819740903148535836) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528088969221) (lf 981879282806915112) (lf 55528088969221) (lf 55528088969221)) (node (lf 1035937878814244998) (lf 8486511200076538052698) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976913) (lf 7010483408616565243930) (lf 7449976913) (lf 7449976913))) (node (node (lf 5436088337) (lf 9060401204) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123812) (lf 1116987273641361452) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 96766150770696) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 1071944679627096096) (lf 3162371) (lf 3162371))) (node (node (lf 101165808402580) (lf 1116998269764829248) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015642742935) (lf 109956934729780) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 693631314334793740) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 96768432472106) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 7084324429206577840156) (lf 6375596059) (lf 6375596059)) (node (lf 21475369022) (lf 8043681238323460374586) (lf 21475369022) (lf 21475369022)) (node (lf 128108474425541) (lf 101166882127892) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440987) (lf 882809986475393086) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 909831584239665214) (lf 155653)) (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 981886979388653626) (lf 106115691421873) (lf 106115691421873)) (node (lf 127558718603428) (lf 127555161194516) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 9740205152083120300038) (lf 864776894657298443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 125905692565667) (lf 100059182432296) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 8486529217773582450784) (lf 48933166964805) (lf 48933166964805)) (node (lf 24696946768) (lf 828753601236353050) (lf 24696946768) (lf 24696946768))) (node (node (lf 14026940557) (lf 123154362794036) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 8043600165833586163756) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 882806691161735176) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 7453250307880231714852) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 109960491614280) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 1117002666804314164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 7010483400919983849484) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 7453340383171314171946) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138823) (lf 3375473) (lf 127556502880324) (lf 1138823)) (node (lf 10625756967207516209168) (lf 8264961085922410414108) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 8043681241621995257920) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 127553281654804) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887580933094851559428) (lf 102258474024971) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617059360931) (lf 1026920777309929512) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455598217) (lf 5903624711100845686792) (lf 114912455598217) (lf 114912455598217)) (node (lf 958517) (lf 936849887898239002) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 100064618528822) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 7453376393276635529224) (lf 1794259) (lf 1794259)) (node (lf 3162383) (lf 7674701308757696561188) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 125351037157387) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559979) (lf 7084387493895012302902) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 891809492638416908) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 127556100948030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1044957173300052048) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940559313576148996) (lf 9150611986836148224064) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 891809493309505558) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385035) (lf 136348502523944) (lf 385035) (lf 385035)) (node (lf 96218878664867) (lf 1008916274136809512) (lf 96218878664867) (lf 96218878664867)) (node (lf 1794251) (lf 7305604282303086018568) (lf 1794251) (lf 1794251)) (node (lf 2039929) (lf 7305658338692754096160) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 981886979388424203) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 1071953479478394918) (lf 3326231) (lf 3326231))) (node (node (lf 85837127537679366701088780) (lf 1035951068658057312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559213) (lf 8043681236124437119030) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 8191246158425383026700) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260741) (lf 882809992917844030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8338730055520019054755) (lf 8486511165991677591580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 9150620998433449492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315693613) (lf 7674728322658879438870) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 1116987273641295883) (lf 1695879) (lf 1695879)) (node (lf 11068532857727317475340) (lf 1117018059967332392) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 7305658325498614562824) (lf 7449747535) (lf 7449747535)) (node (lf 208914994790492) (lf 8191237162221244547104) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10134659209) (lf 981890280943468608) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 1008908577555300404) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 7453160222693544607756) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309861) (lf 891803991590617126) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413228692) (lf 837755296490520604) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691372719) (lf 8486529194683838267446) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 936859785516154954) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 127556100227134) (lf 155659)) (node (lf 12819095707) (lf 900805692213329948) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 1116994970223034426) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 8191210134026410508308) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 1008892084880637963) (lf 1138699) (lf 1138699)) (node (lf 1026915284114751620) (lf 5771788328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1071933684980760588) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 7453250302382673575962) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 125353654517812) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 999900281473581064) (lf 14027448521) (lf 14027448521)) (node (lf 3482023) (lf 891809494249029668) (lf 3482023) (lf 3482023))) (node (node (lf 50031738707987) (lf 1026930675263766600) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 126450683002932) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 6272631652368769122316) (lf 6510338079) (lf 6510338079)) (node (lf 3522861) (lf 108864000622662) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8781587036667273412678) (lf 1204363)) (node (lf 12953329823) (lf 7084387479601361141788) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 6125039690877872898070) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 109960491499560) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981061849222) (lf 102260353220648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 7674512142180183867400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147479) (lf 8191210137324945391642) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1008906378532012043) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 8412616112101741101100) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569875) (lf 1044943974328483848) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 1044943976207532068) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 136348502523990) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 8264979114614571089974) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 127555161128972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 936857585956028486) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 1071984269562069086) (lf 4630683653)) (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 1614019) (lf 1026930672914841672) (lf 1614019) (lf 1614019)) (node (lf 136355080093896) (lf 127555161210902) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647215) (lf 819749693805658123) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 119852807929896) (lf 11611234467) (lf 11611234467)) (node (lf 14027415693) (lf 6125039683181291503624) (lf 14027415693) (lf 14027415693)) (node (lf 206716307144792) (lf 891809493980594208) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1237015) (lf 1008908580441292858) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 837769590141796404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038389123694614) (lf 828743704692031500) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3277083) (lf 909828290939273254) (lf 3277083) (lf 3277083))) (node (node (lf 10478164982626875768844) (lf 1035953267681312868) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 8781559983183671934988) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227975) (lf 104465953390654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 123154362793995) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 9150620974244193681436) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 1026943867054456918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 8191291199919214952470) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581133446) (lf 102263641554996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460059301) (lf 864785690750517292) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 7674611221371986198536) (lf 6375989319) (lf 6375989319)) (node (lf 210014640652382) (lf 8781541979780278698016) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12416376969) (lf 1008911876090232843) (lf 12416376969) (lf 12416376969)) (node (lf 135802505339063) (lf 900825483422728244) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 6125012663782550487052) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 8191291208715307974694) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 981870486713860124) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 864793388808405050) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 828750302298767380) (lf 1876069) (lf 1876069)) (node (lf 3178841) (lf 122058139484248) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 891820484265033796) (lf 548883)) (node (lf 14966841503) (lf 1026906483658752028) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 9150566947541339553850) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777123) (lf 7674737328758622568468) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 614411) (lf 1116978477548142603) (lf 614411) (lf 614411)) (node (lf 30239321546787) (lf 126450682724392) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852041) (lf 130853695823982) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 855780696558911514) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 136348502523956) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8264979109117012951084) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 7674701293364533772296) (lf 14027399313) (lf 14027399313)) (node (lf 3227913) (lf 999895885306118180) (lf 3227913) (lf 3227913))) (node (node (lf 87421711769747) (lf 1035937874786959432) (lf 87421711769747) (lf 87421711769747)) (node (lf 136352328261814) (lf 1035947767908483124) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 8191102043237306908684) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 122058140155998) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3391859) (lf 1044957172628963398) (lf 1597587)) (node (lf 12953329821) (lf 8412553052910864777244) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1035933474257289280) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 6125057705276382412822) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10537246853) (lf 123154362794024) (lf 10537246853) (lf 10537246853)) (node (lf 162730472685604) (lf 1116994970222805032) (lf 162730472685604) (lf 162730472685604)) (node (lf 1044949476249731208) (lf 7010438362724686807048) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974903) (lf 1044943975536443418) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 1026915279752052780) (lf 105564995944592) (lf 105564995944592)) (node (lf 14094467220) (lf 1044949471886704648) (lf 14094467220) (lf 14094467220)) (node (lf 3195157) (lf 127554355396644) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1026940568519524363) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221098) (lf 7379562420672666271798) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555735073) (lf 7305766414088694906892) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440961) (lf 1071965574777389126) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 1008892084881113116) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 8412697192288196706376) (lf 15369576645) (lf 15369576645)) (node (lf 15235375275) (lf 101165136805910) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302673) (lf 94563771711499) (lf 1302673) (lf 1302673)) (node (lf 12550758563) (lf 136347495612456) (lf 12550758563) (lf 12550758563)) (node (lf 114362766885004) (lf 720650713075810312) (lf 114362766885004) (lf 114362766885004)) (node (lf 141303956185273) (lf 999900283084193824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777044238822162438) (lf 1035930175722176523) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11363716796102272647188) (lf 981884780365135924) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 7453151215494289850380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 127555698212902) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 1117018059967332363) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592303) (lf 1035927976699150390) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 999876089399148556) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 774704900767711243) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 864785690750451752) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 1117018059967332438) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 1071939182068957206) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 105562444922932) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 1008900880973856812) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 891809492369981448) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 8781587015776552484896) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458889) (lf 1026926277485690944) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841255) (lf 1026926274868150324) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 7305604284502109274124) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457321) (lf 855780697632653354) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 774704901304713244) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 8486367067296275890234) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134604253569890156580) (lf 792723704303091732) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342681) (lf 1071978769453793374) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 8191291225207982391364) (lf 1138821)) (node (lf 53330676293649) (lf 7084369465202851627036) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 8486529196882861523002) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777095) (lf 936830092259754004) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1663115) (lf 3489988615) (lf 1663115) (lf 1663115)) (node (lf 88858040197222780681601030) (lf 900819985864507432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 7674476113383164837896) (lf 128107132035271) (lf 128107132035271)) (node (lf 1728691) (lf 127555161243674) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 864791193073483830) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 864785692227010604) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 891813892295540772) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 119852807929867) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 1117015860944044084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373598) (lf 8191120057635816423436) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408183) (lf 909831590145245246) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3408249) (lf 127556905533514) (lf 872488965)) (node (lf 123708011454621) (lf 8043645193033766928412) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530236715013) (lf 8486484164185122619456) (lf 55530236715013) (lf 55530236715013)) (node (lf 136904835916005) (lf 828753600967917590) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 126452897726504) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1026926274868150312) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 8191029983444245594120) (lf 14698537163) (lf 14698537163)) (node (lf 16712130791) (lf 792723705108398112) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 900822189115768890) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3557187619) (lf 8412697176895033917484) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 1071984263790706696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 882802295128490022) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521685) (lf 1117012562409111563) (lf 51129505521685) (lf 51129505521685)) (node (lf 855786745484361882) (lf 8412580088802280210486) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600452128) (lf 8781532961585907662860) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 15570698328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 8265123215508996046876) (lf 12013854883) (lf 12013854883)) (node (lf 1613957) (lf 8486511190180933402696) (lf 1613957) (lf 1613957)) (node (lf 15168258218) (lf 7674701301061115166742) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433739) (lf 1008900880973791243) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 1117012562409111592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 7674584199774221926408) (lf 1695823) (lf 1695823)) (node (lf 136905708339384) (lf 8191210140623480274976) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12282224791) (lf 900825487919087680) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248956297288) (lf 1044916486805815308) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 1117019160754192486) (lf 103914654638229) (lf 103914654638229)) (node (lf 96111964126363120197550110) (lf 8486484158687564480566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876195) (lf 792716007721582612) (lf 1876195) (lf 1876195)) (node (lf 3178833) (lf 108863999901766) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061023700435124228) (lf 819740897712504843) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 29140078338053) (lf 1008900880973791272) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177416278150) (lf 9150593986731289870426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317522370640) (lf 7674566195271317061658) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10035389081661512712200) (lf 5771788299) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 792728653582860428) (lf 6863008545114027376684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 999895883427069960) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 1044957170078826528) (lf 3187075) (lf 3187075))) (node (node (lf 101165137297544) (lf 1116998268757737483) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802505322663) (lf 981894675969933364) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 8191048000041778364428) (lf 6510321755) (lf 6510321755)) (node (lf 3244331) (lf 127555161374762) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8265042167208377647162) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 855780696156258324) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473755) (lf 7674737351848366751806) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 936853182003937342) (lf 286725)) (node (lf 12819112095) (lf 819740897712701468) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1008908577555529786) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909249589412) (lf 101165002588180) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 13490004101) (lf 85770967367708) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565637) (lf 102258474123304) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 958515) (lf 792727003240677402) (lf 958515) (lf 958515))) (node (node (lf 10805715081) (lf 123154631229492) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 8264961094718503436332) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 891813890416492552) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 101166882258980) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397651) (lf 981894678989979720) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 119852807929908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338139) (lf 7674566187574735667212) (lf 6510338139) (lf 6510338139)) (node (lf 3440941) (lf 8191210146121038413866) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204359) (lf 3408241) (lf 936857580050448454) (lf 1204359)) (node (lf 10805829789) (lf 8412535038512355262492) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 8265042170506912530496) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 6272586621870053474326) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 105562176487464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127005875298467) (lf 1116992771199516712) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 792714907404632072) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 101165405241370) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 100061329932299) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 900814489246040108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 7674737322161552801800) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 8191210142822503530532) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 126452897726550) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 7379535399074901999670) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051161) (lf 936845488912203788) (lf 53332690051161) (lf 53332690051161)) (node (lf 3473723) (lf 891820490170613828) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 8781650092559614853200) (lf 2483134469)) (node (lf 1335331) (lf 900805693153017884) (lf 1335331) (lf 1335331)) (node (lf 1459221259681832964) (lf 9150620994035402981440) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136355080093924) (lf 909823891819020310) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385031) (lf 136347495235595) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 1026930672914726952) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698537163) (lf 7674539163777948139528) (lf 14698537163) (lf 14698537163)) (node (lf 1693419988264583256) (lf 7674593220167616217120) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286293) (lf 981886982677020730) (lf 1286293) (lf 1286293)) (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 6124985642184786214924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162395) (lf 855785095410728998) (lf 3162395) (lf 3162395))) (node (node (lf 10478164982626875818004) (lf 1035951066443415563) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953559197) (lf 8265042165009354391606) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 1044943974596919308) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342661) (lf 891817192172601406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1026940568519524438) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1044943975268007958) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 1351139264859242508) (lf 1117019159478976552) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5302214727) (lf 7674593206973476683784) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 891800693055733792) (lf 2105533) (lf 2105533))) (node (node (lf 12416376981) (lf 981890277923356683) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957911) (lf 1026922976333217844) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625000986) (lf 7674521151578461880332) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162407) (lf 8191246172719034187814) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228684) (lf 864776894657396764) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691372703) (lf 9150611981338590085174) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 7305604288900155785236) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 114361558040656) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 1044957172092092478) (lf 286731)) (node (lf 14966579355) (lf 85767678754844) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 8265123232001670463546) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219142) (lf 7305793440084505690132) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 106507) (lf 1026906483658555403) (lf 106507) (lf 106507)) (node (lf 125355399856260) (lf 119852807651368) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 108863463268422) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 7674611231267590848538) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 126452897726516) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 7084387488397454164012) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 127555697967112) (lf 15101206735) (lf 15101206735)) (node (lf 3383707) (lf 909823892758544420) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 1026930675532202056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 136347495612468) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087639) (lf 792723703766220812) (lf 6376087639) (lf 6376087639)) (node (lf 3375413) (lf 111063023878218) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3506545) (lf 999907975236354118) (lf 1335435)) (node (lf 15100813471) (lf 7379535384781250838556) (lf 15100813471) (lf 15100813471)) (node (lf 15235326147) (lf 981890277923536960) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7305631311597431685142) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537279629) (lf 9060401192) (lf 10537279629) (lf 10537279629)) (node (lf 1035927981531652230) (lf 981886979388424232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 666607517547266056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121147447) (lf 7674728324857902694426) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1026920779659116598) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 8486403088396713525292) (lf 97318457409680) (lf 97318457409680)) (node (lf 14161584277) (lf 7674755336560062316552) (lf 14161584277) (lf 14161584277)) (node (lf 3326223) (lf 936838888352776228) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 136347495612427) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 8412553067204515938358) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 909828289194442764) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 108863463030854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 3422871587) (lf 8486403079600620503068) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 1035937872303800392) (lf 15369543875) (lf 15369543875)) (node (lf 136355080077512) (lf 1071953478404653078) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81605370723245044590002182) (lf 837764092583575563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 123151745466408) (lf 12550774955) (lf 12550774955)) (node (lf 13624713357) (lf 792721504474497032) (lf 13624713357) (lf 13624713357)) (node (lf 141303956300009) (lf 96767761383456) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 47832446984211) (lf 1026922978682372154) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 864791188308672564) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 7010429357724455305228) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326235) (lf 936849888703545382) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397525) (lf 1035953265466703883) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 981884780365398070) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564843680) (lf 936825694213242892) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260743) (lf 999903583229689918) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 94561490010152) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 1035951066443415638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909391) (lf 8781587010278994346006) (lf 909391) (lf 909391))) (node (node (lf 1187857) (lf 102258474123275) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 900814488306352172) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 101166882029576) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652350) (lf 936836689329520672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10805747849) (lf 1026926274868150279) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 105558888153140) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 6272586616372495335436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 999890383050309670) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 1008892084880736284) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327662) (lf 8043645209526441345082) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 55531981545509) (lf 7010483405318030360596) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227993) (lf 15570763864) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 1044943978355015748) (lf 548899)) (node (lf 8191210140627843104918) (lf 1035913683047710748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7121298999747529801888) (lf 8412724206189379584058) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608643271) (lf 891794095985967124) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 56628003282983) (lf 136347495333928) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455614661) (lf 5460866824533992112136) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 891809493577941018) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 136347495333899) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8412553061706957799468) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 855758701897170952) (lf 15101206673) (lf 15101206673)) (node (lf 3260681) (lf 127555161325604) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 1117002667811340360) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1117012562409111604) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 828755799320117260) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 15570763952) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3424627) (lf 8781650087062056714310) (lf 1597603)) (node (lf 15100813469) (lf 9150422815860589019164) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 1116998268757917760) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 792723704437309462) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11610988677) (lf 123151745089547) (lf 11610988677) (lf 11610988677)) (node (lf 1333088032240467976) (lf 900825483422728232) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 936833390794637338) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465171) (lf 1116992772206690358) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 1035922479141011500) (lf 1466419) (lf 1466419)) (node (lf 14094467220) (lf 8781587002582412951560) (lf 14094467220) (lf 14094467220)) (node (lf 3227925) (lf 1044957170347261988) (lf 3227925) (lf 3227925))) (node (node (lf 51129237069845) (lf 1026940571136852058) (lf 51129237069845) (lf 51129237069845)) (node (lf 855787295844221082) (lf 864791189785149494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287299617) (lf 7453340366678639755276) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473729) (lf 114361021169744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 1026906483659030556) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 8486484168583169130568) (lf 13490495621) (lf 13490495621)) (node (lf 15973761226) (lf 999900282413105174) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433745) (lf 981879285827190828) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1008926169741606952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13960298636) (lf 792723703497785352) (lf 13960298636) (lf 13960298636)) (node (lf 140754200477928) (lf 7305766425083811184672) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10256777044239291965446) (lf 1116994971229945914) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387172460461588500) (lf 1008906378532012084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1549291054346977352) (lf 7674512144379207122956) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3473693) (lf 1071957877524906022) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186389) (lf 1117018061242564708) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592287) (lf 1116992771199778870) (lf 4362592287) (lf 4362592287)) (node (lf 6778806339) (lf 127552744783884) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 107764488273988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 85770967089180) (lf 1630343) (lf 1630343)) (node (lf 29139809902597) (lf 900814488306286632) (lf 29139809902597) (lf 29139809902597)) (node (lf 927851487757353094) (lf 1117019159478976598) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 1071984264730230806) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 109960223064116) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511117) (lf 1026915279751774252) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 909823890879496200) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 999887084515426336) (lf 17248821441) (lf 17248821441))) (node (node (lf 828750302433935496) (lf 1035933476472012864) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841239) (lf 1035933474257109044) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 7453178237092054122508) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522857) (lf 891809494651682858) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 6715389547731715719196) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 9150449853951027707962) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 107598678076771388835266596) (lf 828753600833699860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 7305793463174249873470) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1044949475913236548) (lf 1204357)) (node (lf 10625612834976808796176) (lf 7379517370382741323804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602263833815416992) (lf 9150611983537613340730) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777063) (lf 8191291198819703324692) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3489988619) (lf 1155085) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 100061329932328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 630578720528236552) (lf 114912455614601) (lf 114912455614601)) (node (lf 135255098540210) (lf 855785094605422618) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5570224147) (lf 864791188308672523) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 936849888569327652) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 123154362794070) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814563866) (lf 1035953265466703924) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 8781415867995595816972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 936853187909517374) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 999913472794493008) (lf 1409359877)) (node (lf 15100813457) (lf 8265006121918684200988) (lf 15100813457) (lf 15100813457)) (node (lf 1459221259681833026) (lf 9150566950839874437184) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 128108608659657) (lf 8191102048734865047574) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385041) (lf 126450682626059) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 1116998268757737512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 1044917586049024008) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 7674584212968361459744) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243022085866012676) (lf 102263641784378) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3557187603) (lf 8486484153190006341676) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 5534689831825006821388) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 891809494383247398) (lf 3227927) (lf 3227927))) (node (node (lf 51129505521677) (lf 1117012563684425818) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559227) (lf 8486367065097252634678) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738332016672) (lf 7453376395475658784780) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178821) (lf 130853695766616) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 8412697168098940895260) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 9150593976835685220424) (lf 15369543813) (lf 15369543813)) (node (lf 130857051963562) (lf 855766398478565398) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695883) (lf 1026915279751708683) (lf 1695883) (lf 1695883)) (node (lf 1351139264859291684) (lf 1026943867054456872) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5436465227) (lf 1044925282630533128) (lf 5436465227) (lf 5436465227)) (node (lf 140754200363192) (lf 1044939577892519968) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 100615985488019) (lf 105562176667712) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 864793387331960884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8781316788803793485836) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 1044939578295173158) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638221) (lf 774704900767809564) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405495) (lf 9150566945342316298294) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 7674521155976508391444) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 999907981276201030) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 1026915279751708712) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 8486529214475047567450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 24696963180) (lf 1044923084815204378) (lf 24696963180) (lf 24696963180))) (node (node (lf 9731940489) (lf 119855827861556) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123788) (lf 7084369473998944649260) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 127555161096200) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 792724804888477732) (lf 3195139) (lf 3195139))) (node (node (lf 101165808402568) (lf 109956934729735) (lf 101165808402568) (lf 101165808402568)) (node (lf 135802505322647) (lf 1008916274136809524) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 1044919785340747788) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 909828291207708714) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 8412616119798322495546) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 891809493175287828) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 891817185730150462) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 8191291221909447508030) (lf 548869)) (node (lf 14966595743) (lf 837755296490618908) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 1026922976333447226) (lf 106115691323553) (lf 106115691323553)) (node (lf 127558718357668) (lf 127555698065428) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 13490069641) (lf 85767678558219) (lf 13490069641) (lf 13490069641)) (node (lf 94569074278532) (lf 105557411659816) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 9150621011627589025888) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 828755800259641370) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 125353386082356) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 6510223433) (lf 936849886690279432) (lf 6510223433) (lf 6510223433)) (node (lf 3350935) (lf 855780697230000164) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1008916276754251848) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 123151745466420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 8191075021639542636556) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 104465954111550) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3441009) (lf 8191291226307494019142) (lf 1335431)) (node (lf 106113677910173) (lf 8486322014807327686684) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7010456384819777716246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652997285959254020) (lf 105557411561483) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 819750800901554310) (lf 864793387331960872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035209) (lf 7010429355525432049672) (lf 128107132035209) (lf 128107132035209)) (node (lf 991351) (lf 999900282681540634) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 981884780365135883) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8043681230626878980140) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 891787498916200456) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 7674737337554715590692) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 126450683002891) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399648923) (lf 837769592020877366) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051153) (lf 96766419206156) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506491) (lf 936856486444400708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 127558247759960) (lf 4630618117)) (node (lf 2617548835) (lf 8043681221830785957916) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 981894675970048072) (lf 13490495683) (lf 13490495683)) (node (lf 128108541542600) (lf 96767090294806) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385055) (lf 94561490010119) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 1035937872303685672) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 693629115311538184) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161204) (lf 828755800662294560) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220741) (lf 1008908580172857402) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 6272559594774731063308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 882806693175001126) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875817996) (lf 1117015861950873696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 8412616117599299239990) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 8781541968785162420236) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162439) (lf 909831590682116158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 85771235328007) (lf 73735) (lf 73735)) (node (lf 29139809902627) (lf 8486529180390187106332) (lf 29139809902627) (lf 29139809902627)) (node (lf 98530627489893313900199942) (lf 1035947767908483158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909415) (lf 8781541974282720559126) (lf 909415) (lf 909415))) (node (node (lf 1695903) (lf 100064618266676) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 819749693805723692) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8191102041038283653128) (lf 6375989323) (lf 6375989323)) (node (lf 2097340) (lf 8191246169420499304480) (lf 2097340) (lf 2097340))) (node (node (lf 10805764233) (lf 981890281211904064) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091751) (lf 1035930175722176564) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955624935450) (lf 8781325796003048243212) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211559) (lf 1044943976341749798) (lf 3211559) (lf 3211559))) (node (node (lf 846763051944411276) (lf 900805692213231644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911309487) (lf 9150620988537844842550) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859779) (lf 7674539170375017906196) (lf 1859779) (lf 1859779)) (node (lf 3424599) (lf 999913478834339920) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 1071984267414585406) (lf 548875)) (node (lf 12819095703) (lf 981870486713958428) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 8412697184591615311930) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 7674728321559367811092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 221195) (lf 1035913683047514123) (lf 221195) (lf 221195)) (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 11812118616) (lf 44535120437257) (lf 44535120437257)) (node (lf 13651122103079349665842) (lf 765696604954247194) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 126450682724363) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 7379535393577343860780) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 7231979435594699227144) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 936845490522816548) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 1035937874518523976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1008926169741606964) (lf 16711622839) (lf 16711622839)) (node (lf 6376054815) (lf 828753600296828940) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 114361558761552) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3539313) (lf 127556637098054) (lf 1597579)) (node (lf 123708011454623) (lf 8043618171436002656284) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 1008911876090413120) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 7674566193072293806102) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11611021453) (lf 119855827861544) (lf 11611021453) (lf 11611021453)) (node (lf 8486322024707295297670) (lf 1008908577555300392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 8191020976244990836744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 974951) (lf 7674737332057157451802) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 1026920777309929483) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 9150485875051465343020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1720516) (lf 936823495189987336) (lf 1720516) (lf 1720516)) (node (lf 3457297) (lf 8191291207615796346916) (lf 3457297) (lf 3457297))) (node (node (lf 18143888236565) (lf 1008926169741606923) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 8486340043499488362550) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 999900281742016524) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 999907980739330118) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 6644097059) (lf 9150485866255372320796) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 1117002666804428872) (lf 15369543875) (lf 15369543875)) (node (lf 16040878251) (lf 855785094336987158) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187979) (lf 864785690750451723) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 125351037157416) (lf 11745452195) (lf 11745452195)) (node (lf 14027366541) (lf 7305631303900850290696) (lf 14027366541) (lf 14027366541)) (node (lf 141303956299961) (lf 127555161292832) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856606773254) (lf 1026922976333217803) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703204) (lf 900819985864507444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769431) (lf 7231790286609372577804) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375389) (lf 101166210547750) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 1117018059967332359) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 1008906378532274230) (lf 4362592315) (lf 4362592315)) (node (lf 140752589553824) (lf 8191291194421656813580) (lf 140752589553824) (lf 140752589553824)) (node (lf 3293511) (lf 127556101013566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 85770966990876) (lf 1122439) (lf 1122439)) (node (lf 29140078370853) (lf 819749693805658152) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 1117015860944044118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909359) (lf 999881586957287446) (lf 909359) (lf 909359))) (node (node (lf 1140957193) (lf 105562176487476) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 94563771777068) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 855780695350951944) (lf 7449862223) (lf 7449862223)) (node (lf 210014640521278) (lf 8191291205416773091360) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12416458901) (lf 1026926277217255488) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 981890277923356724) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 828747003226963980) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 1044957170481479718) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 1026906483658653724) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327646) (lf 8265006138411358617658) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13134604257418382426180) (lf 7305631310497920057364) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277145) (lf 130854232637528) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 7674755369545411149892) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1116978477548339228) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 8486511182484352008250) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608643239) (lf 8191246162823429537812) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 94560953106439) (lf 1269899) (lf 1269899)) (node (lf 56628540153895) (lf 837769590141796392) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147973) (lf 792710509358055432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859795) (lf 96767358730266) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 136348770959412) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 9150422824656682041388) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 8191210127429340741640) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293449) (lf 1071953479344177188) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 1117002668079775816) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1026943867054456884) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 7010528436916257636364) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 130854233178222) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 1071984267951456326) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 7379562406379015110684) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 8265123235300205346880) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1044925283570057238) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611119757) (lf 125353386082344) (lf 11611119757) (lf 11611119757)) (node (lf 162730472685576) (lf 105558888153128) (lf 162730472685576) (lf 162730472685576)) (node (lf 1486230763019452426) (lf 7674521149379438624776) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7986798647) (lf 999883785980543002) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465157) (lf 1116992771199516683) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 1116987273641639980) (lf 3691421747) (lf 3691421747)) (node (lf 1605780) (lf 999873890375893000) (lf 1605780) (lf 1605780)) (node (lf 3277077) (lf 828755801064947750) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069837) (lf 1035947767908483083) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844155546) (lf 8043645207327418089526) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600517712) (lf 8191210129628363997196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 127557308907600) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 1035913683047989276) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 9150566955237920948296) (lf 15369576645) (lf 15369576645)) (node (lf 15973761194) (lf 127555698081814) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 1026940568519524392) (lf 1417261) (lf 1417261)) (node (lf 13557596300) (lf 828752500516749320) (lf 13557596300) (lf 13557596300)) (node (lf 1153058410315186360) (lf 7674701306558673305632) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84023517546408279781031942) (lf 1116994970222805003) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 666609716570521612) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3490077) (lf 7674701309857208188966) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 1117019160485757030) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 8265123229802647207990) (lf 4228341815) (lf 4228341815)) (node (lf 6778806307) (lf 1071933684510818316) (lf 6778806307) (lf 6778806307)) (node (lf 3244363) (lf 999906881764573252) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 85765396856843) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 94563771711528) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 8412724223781565628506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 828750302701420570) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 109960491499572) (lf 5435957257) (lf 5435957257)) (node (lf 103915460010125) (lf 1035922479140732972) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 936845488643768328) (lf 16040730831) (lf 16040730831)) (node (lf 141303889002688) (lf 127554086961184) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 87970997764232) (lf 1035933474257109003) (lf 87970997764232) (lf 87970997764232)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489179290) (lf 7674539165976971395084) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162411) (lf 909823893161197610) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 6862963500321660567580) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 900822185827434554) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382180388) (lf 7453250299084138692628) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391835) (lf 7674728344649111994430) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 8781587035567761784900) (lf 1335429)) (node (lf 10625756950164884652048) (lf 819740899860201500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 9150620990736868098106) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 1044949472692011028) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 24740957888517) (lf 100059182333963) (lf 24740957888517) (lf 24740957888517)) (node (lf 88859811120682653817520134) (lf 981884780365135912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 5534689829625983565832) (lf 128106595147913) (lf 128106595147913)) (node (lf 991349) (lf 891813891624452122) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 900819990092513334) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 8412580083304722071596) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 882780299661443080) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 999900283352629284) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 123151745466379) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414162721943142426) (lf 1117018059967332404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 101166882062348) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 104465416519742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 127557308186704) (lf 2483101701)) (node (lf 15101075617) (lf 8412580074508629049372) (lf 15101075617) (lf 15101075617)) (node (lf 1459205866317692932) (lf 8412724209487914467392) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136904835915977) (lf 855780696290476054) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 126453166161960) (lf 647185) (lf 647185)) (node (lf 10994466657705893576714) (lf 109956934729768) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 792718205939564552) (lf 14698504387) (lf 14698504387)) (node (lf 16577781943) (lf 8191093047033168429088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220755) (lf 102260353220619) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 96768164036646) (lf 3277079) (lf 3277079))) (node (node (lf 51129237020685) (lf 1026943869403299936) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107373) (lf 9150449851752004452406) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490641) (lf 7674737324360576057356) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 127558248431710) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 8486529204579442917448) (lf 15369543813) (lf 15369543813)) (node (lf 893029) (lf 8191210135125922136086) (lf 893029) (lf 893029))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 1302663) (lf 1302663)) (node (lf 11068532857727317475340) (lf 1117015860944044072) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 792724803009429512) (lf 5436465223) (lf 5436465223)) (node (lf 958573) (lf 7674728328156437577760) (lf 958573) (lf 958573))) (node (node (lf 819742003734659206) (lf 105558888153099) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 900822184887795764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 792716007184711692) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244321) (lf 7674728331454972461094) (lf 3244321) (lf 3244321))) (node (node (lf 103914386137229) (lf 85765396955164) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405487) (lf 8412724203990356328502) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 8191029990041315360788) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 127556637884486) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 837755301658050588) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894275589) (lf 1035922479140667432) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 9150612001129799385178) (lf 1646665) (lf 1646665)) (node (lf 202317522370640) (lf 792723704705744922) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 7379517379178834346028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 1071953477465128968) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 101165808386184) (lf 109960223178824) (lf 101165808386184) (lf 101165808386184)) (node (lf 7010591510958326464662) (lf 1026930672914726964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 8781343810401557757964) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 936849888971980842) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 8264916049926136627228) (lf 6375858207) (lf 6375858207)) (node (lf 21475368992) (lf 8486403096093294919738) (lf 21475368992) (lf 21475368992)) (node (lf 128108474179749) (lf 936845489449074708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539291) (lf 8191246185913173721150) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p41543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6c0088005228545a603387170e8245a28f1c2d7065147868af8748a297005c066914b0df91dfe401877e8f8320dc3e051df851a477612982fc8fa31eb43e847658eca03328edc05905da476612982868e4b1c940665095819a142484a8722a3af46bc1ff51d582020ca28e9d18b043945561289154a3a3019c07780a100fa473e389871ea39b046c0a742bd872e0af28e5c57b0a3a160c2b2513380e644ca8e4c20b238f0c541f851bb81ca46ea8e2c0910579470e8cf82b30ee621028cfc69f233d47061e783f8a37f21743d0c84f0f411ce639c88470e6204ea8ded15f0ebd1df6410877ca377034c19851ad820246b28dcc10b066146de3f187ad0e4111d603a84f3084e11d28dac313066146ce3538585224545fe04a810105e645fa8d8c23f0b9d46be41e87b2a35b0bcc19651ab86260a9a8d4c6c7234f1b8c41d884f1099469622c8604a3471e4c3b9c82b0ee544ce1899132a343436c2dc519f8d4e1b1a8cec85d0fef213c3fb51078c76180a3cfd1070f3d20f641f883c8e571cac066519b8d460ce41a8510b87f2442c3cf51998d62161c377519786720d3a8cac20b07e9464e19f83d7073509e607f827890b3216c42c911aa3231a7c19c839b0f3e216c41c86c6a31f13dc075470781fa1c1a8c3c251050d44d606980d922691dae3518339230d19c603587290ed6033433882a08ef30afc066914b0ef11dde4238776a31b092c30582a08ed320dc3b4518b8ebe1c4e41b8712a31301a4066915d02ad461e1a790ff0735461642d879ea3071a8c1a791190d8d1c76424871c8e1b1c343775181a0ce20428bfc059017145be048806b049645bc15f876722fb21243bc517b80d645ba8adc1ed0362033405187658e46211c38d4707812a013c05c47058fa20334383872c8df71d943b686fb0e0a1c3c3e7915aa2f31c9c066515ba2b601fa8bbc42122eb0334234872722e720dc3e551718eda200c3e7516f84960a728b6c4250a8611ba8b5c11b0e0545a603d8003029d459e02990a6a2cb026c8b1c4f101d545868ae80cc8e071c0c066515f906e1cf28aec73d106e1c9a381c7030e51456e003846884f302540ec913484eb211c39c427184e209e413a8af4a2b301a401f80f522af01ec89bc0cd226e1c3a8aac31f00e60d9c153515390421d2a39fc27718d51c0e381873f029d44fe89f8764a2a307d40a7514f8c7a0a328a6c8470ec91d1e42487468f8f211c3e3514b90921c928a4c40707e1451e3ad821e834f025c0d351458e7e20843b55143829e01ec8a0c739227f211c387513d90921cca89dc7050ed90a3e3b680cd0e0a1caa144c289003e0a3a0d5c097035544e6125829a8357049c0d55137908e1c8a89ac057017144ce12882a6a2632184414c67d0e171c2c414512f8d4e1bb4834d0690d8944b603a842708f144ae0108035050d423602a908ca2531bb4386c8590e1a212e42586e2a24f115c2975125812e06aa835c4ff0b410fbe353906a87db0fbc07283eca247154c28390dea1ff43fc3cf425d84b6097434e50ed878a43b2890c63f0da9447e05684d8a23b04cc0bb511b8d4e1bba87bd0f70f3d446641d878f909e1e3a88bc523222b11442974709907a1c243d983f8a2271ad42328544a223148c298510f8d7a1bcc1c686d8a21b095c01b510b8e1a1eba884c6b30ddd441e38687af07f544163d7879990b61e62881c14503c51e463c883fb0e121eca880c85921ff216c3c650fd86a242e637190b90f2143ee19b829706b920d641a868ea1f31ff440687a68feb216c3fa50f790b620e287ac7090f3a0d7a3f2c85b0fc943ce3a990f1907e1e42877c0ad04720792876c237015a0792875c31b05a943a622c84d0a1cf1a44872c6f10da9438e26184d0a1c31bac33d885910b6208a86fc6c521bb16dc86dc83d107e202286cc25504a60ee286bc4ff2161435637886dca1a71bc432650d1877e0ee2867c4ff04221662866c3c30dcd432e2438d2aa19301d423a50c78f9a4316410873ea18711dc30fc6150c3e1a72860c0dd01c600da85fc65f217b1a842fb90bb8dc6205485cc83f10a1095e12a82570d3942de03a84f908e942d603a86d50d7611f2859c50301d5377e7108ddf0a7e385a858c2070b3142be37986dca15b1aec36d50ab8b0a16ea854c0d101be090a853c06f094e0222852c5c1214713d428c50a18662427e0728242a13b193432386bb0d39426e03781070111426603784a50111425e085840f0661425642387daa1270c5c33b45c58b8a1b9a848c5bf0dcd423e37a86e68b3713cc03a8495084e11da2cbc59b01ce165a842c4f321094236037810909460222845c2070b82422627a859ca10f13cc24e8474a10b127428c50838dc60fe4426884f0f6142061e386e6a0ff0f14373507d8ac61b8c3fa885b109541ee12c82d4a0f31a7c36385f120ef20ec409c84f102541d616e90738dc61e1c4158852a0e31a6c349820904160e0a837c0b30dca145411c84d900be07a228bc57b0ac9143e287851701d541b634f86a70c721994835c6c70dda41a641c906790b62162832c69320c71bc4830c38f0db1417e09781a4a0bb1a5c34986350c5e0c8415346c98d3e1ab4364505b8a4a149c01b50598cc21a0a82bc33f079a0e6282ac25906320aba829c57b0b06414628e8562a09f198416e504d852e0aca362c69f0d89) (q (ReplayFast.packedGroup 6 0x11da201c40308121b9a95ec81d0ff2158a95dc24722d244fc14d413984de04e295cc10f06614ade24b8476a56b01c410780eaa567102c37352b18076123c03e92afa39e028a956c5db0c014a761f883f307824a72955c57b0e014aa618b8328a54f0c5c19652a5880e4a8e18a91b8a5431704121438785ea0e1a94fc3f3253b0d041dc529b880a0c5419843e187c203aa94cc3150426486294bc21321654a5633b92938bc2196a948c5b50a114a3e2108466a51b047c0af5241841e01c4920528b80664322944c21f01461d7638e875ca50f140c92b528589fe11f2859c32321654a0e2ed865aa503178431a527fa3d6142293ec42724f713fc864527986720e62853c109214d49de01d807aa4eb06cc09d527389e64322938c34f24df1e3c936c7b107f149ae2da821ea4d3186c23e526782a249968a282a0a4c705448628016870f03fc1c352618af2168292fc0d501a60fc217bc2f70dcd497621390c8a4b7054413a8730a4b3150c0ab51478fa6451a92bc3230ced49568fa821ea4a7084c2cc5251884e11f2927c39507d54936304847ca4971404924c42708ed491e2108468a46713cc23e521d8cbe203290dc32307e148263ed8508a40308748fad1f50ebd1cce399807ca3f717fc14451f98e3e47d639a813aa3df1b8c8f3c7b907f54746216842b0d39464603d914122a1463619183f2a2e31e643c6516f909a202c2db43878b8a14621bfc37f0d2a0e1a8b6d17108d11c9e03987268ecb02343b2428f80d60a3a8adc6ad232119c61868670a2b303c48ad50c380ea430a382c4e50e091bee03686faa19707bc8ac42bd81220af2850c0f72401216e049920890af0c2c8fd485580da4632429c4e722d9214604691d0909f042c850484983de48ca423c075243920fe03a921a906f07bc8f7483589be47d2418c08d23f120ae182916e90430174143481f8926432a03fc06700fd01ee033807a8103019c040407d80ce01f2041c067010517ce35085f28beb1a842fa418d811e063214dc06b0535029604680a4814f023405342bf81220afa0c7c08f031d0646047819088d701b4235446980da11a2050c08d014112de04984b688cf01b4233446f80da11ba236c06d08d90a7e035829e854301ac150429d80d60a720abc06902ad0546034815082a701a40a9415580d205520a7c069029d028e04680a286a71a8c1a943518d460d421aac6a306a90d3e351834e8583024416044b9812612e2363c69f0d8d1b2e34f86ca8bef1a842fb45ef8d4217ba2f8c6a10be1207641f8834903720fc40e47e7907e1f9a3cec83f0f391dc641f8770902b20fc40a480d909e20c23c1c84f0f051d4642787508dff20dc37f47ed906e1fb239ac8370e691f4e42391e68df3211c37c47bb908e1f4a3dcc7bb0f711ea63dd87a88f2f1eec3cb478b8f761e2a3bac7bb0ee91d663dd87589017203440547fd901a1ff23f4c80d0fd11d5e406875681f720ac07d48179056207a401c82b102d1a3e42d868e8fe7216c40d47ad8f5a1fca3f1c7ad0fc51f163d687c48ec7200c3b147ef90421fba3b0c8210ec11bf642486fc8f7f21243df46e390ae1b8a426c8550dc520c642686e28e5f214c371470190a21b8a347c8310d1d03ee39780fa802f1c0400b46ff8dfe005a37ec6fd002d1be637c8016a3a703d403391d2a27301ac89c5151823601a48a8523f83da48fa8d5c0732355465e3519196a48b1aec89050eb813243aa921c0612131421e03a9086a10b042484250a5821a4292153c073054d0abe03982ae855701cc15542a980e60aa2156c07305590b5604c82d4a0f7026483d447780ea11da0afc07102bd02e604a80b8811301bc044505f812e417a0d2c0970349068e04b81a28353025c0d4447980ea11e223dc07508f542de21790b6a137014c84d51678212459a82ac07320a94906191918e8e671c4442487330275474e8e9807aa47f023c08b81af031948f62f38036a4771e4c3c3c82b0f0d48e637a90cca37b07dc8e691bd043947360fb806b06b6473223ec07508f91eae10385a08efb457c3d5474b877e0eda20dc77d0e95105620d86e5082948de2c38b308fb31eb43ec4745908e1d1291ac4f709a948ce08a814ea4630bfc917c101066148b6087922b87160cc2914c097041a4862913c25105194896128828aa447034c06b85a0a44301bc02980888e5313fc31c40cd8e52033290fc16b0711487624f8088a437043c27980eaa433043c90bc4f501d51d963b280a4a3db28641e88a2a8e7b0c5c198473790421cda393c067019a019c39388370e7a47b40a7521581224622909c7c70e1d1c1603380930e0a47ca908c82f241f1eec3dc83fea41b1d1c3e4520ba37a0882904c425097144e61829138a40f043c90247d590921f52902c099062203aa8f8c06723e1457603392048f9703348ae81508e4703343918727108e20dc38787cb240b01f40038466a40701cc18980eaa403123c28451fb83ee023c8fd51ff81ae03a419651fd89ea16823b6c35b0ed947ee08d835b231147e601d80a4a3ef035c19851f389ba019c21291f2a3eb019c8f9c48908d147c6003807c8e5b1cb406651ef80ce05428f6c357054d47ae38987dea3d3113430251e78e460332147c28f053920ce42788330d1d47961e78a96a2d3019c158803f00f5450e1fb83308edb019c8b488030eda) (ReplayFast.packedGroup 6 0x45840aa433387e20eb494e432b86660354195530da1e21eca984c3dd06820eca983c0b703d12766333867c91bf08fc46f49c58ba617c24dbc6671ea924ce30787f31021243e2dc888f9016218a3a9c6f30dcd15ae09081a28387070c4ec89330ad61bc44db89c48ad724cc3ab890f0ad6223c047808d038e085c3a989b7138a273628885ce936f1d5c047808d0ad6223c48781c902661ff40499343222226da499c933260e4c5a4d3c4510a6d24ce986890f8ad6223c2be89b70a4644543a9456b8ad627340e189d90cbe1a8448789c50de226444db93150dce1cbc3c3931c8ad7243c4e281c313b21bc43a98991136e023c04986410daa269c35e851d0b1a24cc2b587ff0f524c24373490f8126023c4c889b70af64d0c3fa890f0d464c1c4e693218cbe212a983c75303862764982c4570c824ab24c8c145222125de18d83f292a7148c29748bd8de60e4436c486d885e11da3a9c9910386276445e86f1138a141c436852f0a461d4c4db89a70fee15ec2c2854d268d237e2e785cb083a4a6420b48bd8dce25dc099808d012222f448789530f261e343c39185260e237c330826f05c5254e8cd835512a609bc990486d92ee04cc0e189d926c6237c98286f10dce4c1c1df87a312a621b44875305938a11644e689771322141c9b4857f26094da632f86a126954d9e4128682a6cb02dc180536392ee10dc0998459139a243c331808d012209f4171878521e220541a9868b0be94d86351872e92ef25dc4c8534b8e5e41963858682a073085c2e54977a22226dc049808d0a6e14c43a989a70ffa1ac42c6886312ee1bbc8328597207213346e950658d26070c4ec86f10db2070c4ec906507224d2c49949778d621a4c0e189d90a9a271437890650db224cc1c8897707a21bba0e1c1c326bf20ec8cf535d8d1617ba0e1c7f7038614c43a9c08f0126146c2918753136d4d6e2c6856aa6b3148c29a5355879e0e729a8c08d01220b8299cc6a70bb6130c2b993390ca94d3622b8536a67319942c086eaa0770cdc1e8835e8387070c4db85230d86024c261852f222a11644c88643134e154481d41c3838615f4982c145111d1d4e2b5858d134d070e099808f011a4d340e181c9111e243c3a98953260a4cde3d1886da1e2466a3a9c86d0116023c046809107821b9c330865f11be4ce44e641c3838626dc099808f01261d4c99b874ea69b070c4db81330d3e023c049884b0e024cde3fa90f10ad21a3499b5349859a43429a2c5810ae9070e0e193418d4e46a634f91a8a62320f436341c38a46070c4e281330ace1a9c04780910b024d2442e86ef2682254c1e789770dea1b9c9a2890f26221d3a9a0c5810d4e4d2442e86ef07961bac332808f011a4d3444781c90ea643c49a0934f0ade4d441d99355059a237a9abc0af09a94d5633189cd26a7176c32a5351875219629a7c4c30af14d361e583c103360ed41a086e712661bd49a5c3d112ed4d262c98595011e02343a8878f0f420724447930512a6066c9a45305811e0244982534990da022c1e09341076a0ee418d90ef01d54d0619a93368acf130c2b941c38386159c2919341136e269c3fb85850a9e4d1e40385b68acf04cc047808d028a223c0e48753107a159c365532f833615d22b3c553222a26420e1d32f02661a9c04780930d8a20ec41c87510f1e1fdc83381c30ace1bbc9a389b70796223c487919b12a60f040cd83b5066a0d420e1c7f726821e3c3a88133011e02342c085850b5e26dc0e18575111e066c487919b12a54d1e099808f011a07229a2c08f011a0f140e4888ea68716142b35341811e024c28d85230ad226da99fc8430d894cf618d83f0a6771efc3ee53398bb602dc37282cd0cb60bfc6b684c1050a0a0c0cb8036a65b4cb41a8533786a2243a99ac4370bdd4cce0a48534a663177c2ee8036a5ff15fc97f532f8a9e269a996c6890d894cae26193298a4615ca993c19b264b148c2ba53238d221812983c08f01220efc9835321877e237a8d7d1af07f508e611c822901d54c261e283c1261225dc1e68952a63f0514298531d811a02441e382e111bd4c56370808f011a02442be9315111d4c6e1df86e6a6330b3432b53178cbe273298ac6e7078e0f0448788df12a60ce41cf87a50f0e0b8c13788bca627212c988c339230a0e7a987c3bd0dcd4c3642686a3121d4c2e16683b2a613023c04883c1073a254a983c953260b243c981c339073d4c068d386c4a5f74bec3a952ff811e023410c81c6a5fb472c3fc92fb907a1b121d0c33f07ae0e828cac31b075e465297cc09501fe03aa97bc01d050d4bd602e828ca5e707d497952a1821a4a82979c1f903ee397a978c71d0f914bbe234921300fd4bb61878da0a42f081c0869216a5d701a42a18853218e055a974c04300d203c4972884925cf09d438d52e583720282971c5e10ca94b86020848508d24b7e909807ca5bb4b6c7d684911f494b6e242848b1f5104e60248138a5b3082409381a2a5af15b482f475d81421d7410f52d5820e426602a9098a5a707ec1ad814ea5a303cc02380a4a59f068c0d3812f0ae54b36087832ca47b17a491e52cb8aba1662314c4f50b3d18960198123024a11f431286290d394b262ae85a0a58f148c2bc4433886610c434e52c5a28a053a961c315080a4ae2960d2c1081b104c20686e6a58302dc19952bf89e6))) (q (ReplayFast.packedGroup 6 0x1d403783aa86673d6c282807500de0ccc45988ad0a9a0eae454845109550cce03a807300e20ccc379910f0722412c7a886d91fba395435d9450866712c435e80e101be01cc038806f071e05f41bf838521520fc41d5833289633d6c282807500de00640138e2b1eca12c4320863f051a51b44e5827701a20384198807500e23c2c71a94518a7e5142938c33724e13d967158f5b01c2034403a806f1eca121c249833119e53d967b2895911ea261c48f898b0b6a0cdc13b834f287f1e3c970c7b107fd3d9603a806f1d86207c48f8297131e1aeca1e4ec38c7650fc28394629c6710849704e2b9eb6141436180e101a201d4039806f0032009c71584b10c820a341988cdf1c7a137c671807300e203dc7618e330a7e15643f7915c9d8701cc038803f1c7201f429f87150fde156271ec07500e63cf2715cf5b19c6038c06f807500e6261c2da8e2b1e923d94a398ec29c57038c06f807300e225fc29f8e3b1c7a38aca39c59902de4442671c07500e601bc243849319c551c62918598a8df1534456544fa8de51c431d944ea8e3518c2a69450a8df50fca27c019004e0a3407080d100ea01c4198946f05623c2c71a8f0f0a7e513ca28543f8c761904a1f546f81a20384198806f0032009c1468cd500de33dca27946d04ee272e4968297139551b64738297121951ae1588cf8a8d34e149e7834ea8bf1084a2f546786623ed2a32c3cb0711518e49482971385513e07180d1289d3d6e8258f5aa89f18fc28c4f5ba89e0e447ad9461a07a0384a2ed2b91f713d6e0388f5b1cd6517403880e125723922a2fc7110f7e10faa2ec391289d516e49489c3052e22ca7add44f072201d47ad853f204e01d40709459a5723eba819c07500e201bc69b8cbb0a7e34a27add44f01c2037c7ad945907220e3c1f9903312455166a27839100e2513c07080df12ba51641c783f312460f4472f545992ba513c7ad8359871e22b449188f905620d6c1ac92709eb7038406f807307220e3c4ae83f312460f447ad54578c820a32a27d04b289d5156038807501c6034428c903d1cd6409c245853f12fd514e32f90e0a89f01c403a80731fd63f9c7ee8e551ea214fca2786bb0d7a51464d28923052e22b2a27c0e10db21bcc95c8f92a097038c06f859ea06701c40378cbb06b6345a7b7cf6f2066182c825544d8cce1baaa25c3d1221251261fc94478f722192983c3c7260d51160cd81e2a88703840688330a8830ac4782543f923e0a5c4c7543d80ea01cca1dc5d90c6950e603a8f8aa86f0064013828ca86b038c0688518a2bb1c543e6848922b950ce32886530c5d1bee37d829ca8631a5c34d8262a85f0efc1da542d8842120c233542b848e50a6186829c80530084014802f006a14ce82d8532a84f1f043eb54258a0211daa11c5e10cb9508631193a0a83f19cc2f0862e8adb15b4892541d84ba0a9aa0dc3c10dcd50662b08190a82f07d408d8156a82b01a40fe872aa8270344067842900be00daa08c3050541503e095815ea81b15740d68395030e069c662540b81fa0222a04c45f00ba18120eac1d50ad5090612085150b99501e0f281e902424492984c3bd26115016038806f047e05daa01c073055200b407554019076204c2f75233895e48cc25953ff8d160d4a9fec6890d8d4fee26184d6a7cf17649f3535da1e220549ae8350a7f312f426a53f7828207a29fac57b0b0a158a9f9c3c7016e0bf29f8c3d107f54a4e04d809925254f1e35193c6a7df33847a384851e914fb640c877505654fae40a88268daf1bcc36b53e98fca151a9f3c63d0c014f9604d80970aed4dee9bd85b8a7c7419c37653e18cc220326f5c6650dd937866f58de10362352a9efc57d23514f7635691a8a7b70d449ecc797108a1b129ebc41125654f5604a801b013200b414682fea7a7025404c82fca7a317c49e7c8030f254f3619b8350a797025404b81e6a3070cdc8c153c98d3e0f5c1f74da185b236829e3d0b9232d4f1604d809901ba036c9e1d2950cb14f0606e80d90136025c2cf8576a77f20ec3c79196a77b026c04b92c68c27184c34e53bb8b0244229dcc8290e5d4ea639788030bdd43d617e80db019e0cc26f6c01b005a0a326f1c72f0e1619fa6c1cde3275237b40d98d829cf343d442f4de39bc639e29d5c79727554ede28c84d4a76b0ce487e53b3807601f48e78830a76308cc20b53af812a025c11a81e4a75b036c067832ca75721143634de39bc606e46b853a9835e06c46a653a78632096415453a586264e829d1c25f04c21a729d0c25105514ade21392b6a73f042c2078328a73b182c236539b82361f2a9ccc09309ce1f4a771c0f71e1d3b8677085ab0b6a3b8a770d0210b5e3b829cbc20b075e068a9cac6af0dd94e4e085820501d54e46085938f840e03aa9c6c50108f54e2e188832ca713094c16a53879b62010c70353858cbe271242cc859107141de2fb90770d8d4e0e33e93818e16210296fd2df08cd4dfe8ce8564a6fb158425c537b901621329bcc04b02754dde04c831b01d54dd618f82a68e6712443995373822a046c69f5371825a44923e5c0690f95478608a81b303ea06348f08150a6df01849b6c5ff05194dae0308036a6d3092416c91c4a6c7178c98ec6bf0d394c5e19383c3015e0bf298ac0e901ae0aa400f8088a2c30824093815e90db13e443643ad83de) (q (ReplayFast.packedGroup 6 0x1bc29d848319e2234628280272912133c18088d10dce1b4c4d590592702467a70ac6e528a93296205806f194932a695c8ca90a3132b607080d1286a4ae4654d2390659328e03a8ca31c2a122c2448e1a994701d40378ca31951102e0ef8cad1cca102c67d4e978b5a3342205c40b28853996372858108fe038c07080d10a32172c20692b8995b11fc07180d100e201bc6568cfb0a3217140be4cfb80ea33ec732848b09123f92732cfdb09263f621d4c06f07460ea42438d32995b1b9c2089442993f4054248902e8b7f121424590228747122c1d145bd8a8626721d4c06f1a710e8e244903e83bf038464f8cad074616fc73284890916077c1d48fe5212e173a1d4c48b0b7e01c403786e728ba05f4070947083bf0e8c732848b0912327c65685bf1ece0e8c73292db074639942458fbb195a0e8c732848b22f601c47238c9f195a0e8c732848b28ba16f406f8073004e3cfc766948901ea07bc78891690e1e1c543bb8761043e08841fb81df077e075474b81b1099e369a0efc1ad00e63cfc0ef83c91b4e0e540d88e9707523de41829368a8bb17040b78feaa8b3198c13e835528a34f3c2fb517b8b7e1b9a7b3d4911fc9399664f8cad074616fc03a8e651ece124ca488fd89ecf01d4a488fda9ccb01d47328f67205d4246182917a9ecf0e8c03a8e65195a3f6c2df80e128b939966568c9f074651642e0807100de05f41d18491195a327ca2c85c10b7e01d403894971dd2399480a80f503de526c373807100ea39940398f6728a24004185876d05624244795549b80ea3ec407080d12455526615892baa92f0e8c65685bf01c201d4a2ed45d25ba4acc95c545d995a327c1d194590b8216fc0139489099e1b9c06f807500e601c4a2e930f0802102c0ea8f991e7a390c7658da31e163a541ad80f500760ac48c8545d80ea01cca218f3d1d96368c78580f5007645a4388871d1062028c16b82d9035a06c47ba83c907523a52a2cc5bf00ea51547ee45bf81c201d437a945d292e16fca2c549780ea510c7d584931f59517637a80e10912122ca2e85bf292b510c7da545da8ba40f21d1ccad193e01d403783a319f65254a4886f5288633caa4accfb292a524403786f5288633e2a4accfb00de121ca4886f5288633daa49c859233d52460b785ce99f701d40378d051a12121c68343a3993e32b467d807100de17041d1817ca8f334ac2418d20a7571afc1c943a3995a327c67d83a32755077e068801903bd51c620592b8a757038c06f852f0a461682848c02708b24bd2666c06f19f90e8e26784c9195a327c67d85c10b7e037c03a807300e201bc1d1930f2122100420581d519de33cc66f8cf9199a32c467a8c97197e14fc27280f110ad0e8e64f84cf099232b467d85c101c24ae484883a328e14e6e9d593cc874701d4039807100de01946798cdf19f233346588cf5192e07bc29f809309ca03c4a3c8cef074a0e8c65f8ce9060a4e6aa38cc9f195a33ec264909101be0754071852d24c133ee070807500de34dc6858d29090e34c4a2a86f5257233eaa2ac16f0b954f660cd834107693d8e9ec919a9e5309dc4814cad995a11fc07180df1e5212242cf94549e53038c06f806f1ec6167c69b4cad995a038c06f80751ec640b4671d4710a5d32b62de8c9f00ea01bc0138cad0a0a338c7b18f28995b16f464f80e301a211fc28c8caca91f1a241a84f638b7a0ccc7b189c6a91b20eca45c78f279932b603a807300de009c7b08cad1a493d8e2a8899c9e53349c656ce17291232b47944ce380ea01cc7b18ce31ec13ca679484931e4d385e8148493205d327e64f807500de32a470b8e159c26124c70a4e1780de01d464f8e1700e232bc2e08176995f11fca1a4cad856222ca64fcc9f09163884127c0e301be44442d0424d849e09343474ca3995a121c6554c9f80de32bc0388c9f0b7a522c6518cad090e14fc65585c11339522e0378071290f085c0bb54778f9a45cc8629179001605422dec5a3066651dc2de806f01c6034423f85070a3234baa42c5d90c05520e448821912f1474e326864b0bb218128acc08f22b116f6a4294830a0e11fc01394870916522c365883b10861e3c40585bd0b6e15ec2bf91d304ca52241aa895311f9519e185876ca3a7038c07080d100e601c428c8e691ed23cb40f7803f0562474c1fb9466a917521c2458485290a520c283847f0666038c0688073004e14647b4901929123cb415888c2a91317fc97a5487866651dc283847f01c6034403a9488a90b5214a4354898a324092a43c33328ee01d481754858916141c23f80e301a2146481f54838a0e11fc07180d12906146470f46378f1e0d52319c6370d2218caa41c50708fe038c06880752906146470954838a0e11fc24294351c1e1164199864ca90312147e9547f801e11ba0efc1df017150de2ff94369d8706e4761547d8d4e1baaa3dc4c30ca951e61ad830b075951de2a9854d135551d605b84d8a8e71164326511b879e446aa36c3c107e1518e0fa939aa8a3038406f840107e551163c7834ea5df01bc67d4f6584ee465a7adc27d0cc617da761d1f9014538ae2588d049397005400292ee915b0f04a2246d78af61c32258c489091e3f421d5c6bd071a1b5a199d04b06663d6c03a807300de00640138d371eda40b424483ab05623fac7989047071e3b0c14643ab8a0a) (ReplayFast.packedGroup 6 0x469e8d386caa9a3153c980475d81e21d72a67c21102bd04f6025813ca3c303c48f04ccd8d5e33328aec0f722b936866d08f06a97303d410f52eb83fa4baa312c5010c491c1607b8704a167197ca5c4d23812a42ca64fc06b1a4516fe2df8c9ea83307e4a0c54cd846a172a9cec4ed2739532e07980a2a7270c549c952e580864b929adc51d26b54d0e2bd9342a56303cc95842bd860e0af2a64c4e510b52156184885490a701b44294851807621421f7c69f07dd42ae2bd90aaa95b096ca56549580c25252a30c4dd28c150d61069434a98f08346574cb5808632d2a62c3d12211502e109918ca543081c950484980d22122423c107108d20c607788308adb08342b654018c2e5002027c04f28154b5e10692d6a0f70c6483d46fb8c161beaa61c08f01224c0aa60c503063a03aaa5fc27d05c552f612882a6a0e741cc17054bb86820e02a5cc2770be152de29786930db152d635886eaa96709cc33189c4a9630c4c15654af8062007414647238e46000400792dea95b0d8c15554ab84a20aaaa54c65f0bdd529e2ed8602a94b032c23654a38d064e0436554a18d360e128c3c053230d11ae210846a93974a340bf46fb93961bea929c50324a550461259410a93f043c08585c89c2f1afc2ec862e903f041c19843a3874634cc40f8d3887470e8c70b549d8cbe17dca4dd3eb0cf915b6097856ca16701bc07e90b2a92f013c253940a8537091c185829aa92b0b9c2ff949184a60a2aa44c20d0ad551c607984e30ec951be34e91d128cf179401b50698d4e41a2a30c4230971517630d9424a89f04bc2b89124a4b7496c79e543589f615bc2ce54298bce130432a4a01a85250d44f98277140150d61378273142550a64ee89ef04fa277aa06c2cd05f1501633386ed10be1e7440d835d0d16183a499c5d3270a199c49954018d221a5c12e933b86260aa2977c05b017132e621f933b0a1132b635485d328021b1a0efc60b285102960ef80a500e232e4245847f091239a46568e46997301c4037847f1972121c65b8cad19614a263dd84b6a4eb197c33d5069a0d21baa8f0c04325113a563b3829c99f71c243654caf8ade06921d4d0c708dd0d669eb92b883bf077c05281330752122c2448caf06b25014a4a435983be04cc038806f02ee077c0998caf280a170410b80a50752122c74a8cfb0a860d644ae8f59a3ae1b2a67dc0a50912122ca30435981c2037c0398543135625741c7892307a20fcc1ac8f58995f02941d4848b09123a546578cfb1f690ea6052807300de50d4243853f24ea0ea467291e1133a154c05284871d2a26744d58391071e513ca3751e1814a50d4241848700de49d468e81df0a7e04cc888813301be0344038806f004a00644cc8177046a22140d2940d198a24f48f08c9b099a02e469683bf0ac21b9c2e18d30a4eb077ca1a80a50a7e04cc039807124ea085c65785a30b8250144ae92ef135614c4349869b28aa0fec1e5838907a2248aa2ac7b3286f20f48cf52ef8a7e045407086c30aae1fac13a824f25724bbaa1ac1df026601c4037817700de33e4a1a8e94a72f0dfc1e59492a67f48e428c52bb89ca109425b4e9580de077c0998e3d80e205ea127c1fd03bb150c0a840a583be01c4052806f026605ea052c24f03ba077c03a943528aa3eb42498fab1f6201d42678da301de01cc79e80a50e2245a4a1b8f0a814b03bc03a80711c8601cc79e803d004a1c7405180a5286e06b40d98e3d1e163a5416c933f1eea4aec9cb835b1f3151560ef9439826614daa1ac40f28854e7e0fd9466a67f01d4012830b060a3e649cb8f748fd31aac2a287e9267d38f603a8e3d24b70ac4785424fa4ea077a0eec07500de077c682824f03b932d60dc8cb49a47024412586fc996b03c405141dd80de01d4038813301be0094888925b1932077466181a5039e05da0eec06f00ea01c465a81332222496c64c811501c6034400c81f502a21cec3a381dd017249d444289990a6e061c266893d1a460efca0c86e71a52170c858527580de01c488e41dd80de01d40388cb5022a07d40a8873b227a1d1c92d8c99026606b409d818f0096346c2668d230ac234a40bb80e301be077437385c30b31496e037807500e232d408a939f198607d492d9274a73f010c037807500e232d408a80e101be00940d281ad02761cc439a82750e3e054405d81ef0142333c16b939f19e5093e0ef806f00ea01c465a8d270a7a093c6945275808649d29b4c7350e91093e099824ea51306e494452dd8d2614c2761c04301e23b0a8bdc601202b1a5c29a4f678bb2180274bc7c91c2b1f5425b4cfba7ae510a666c6670c19329633383d12729328e3cb835491a3234468284911fa1234624584831a05102e35586c483bf077c037840b11a233ec6518ca519f238542c0806f090e14ec666899d02de3a5a70ac07500de16040388d251a4e32d42d5853d199a2672652c075194a38542498faa9c2b01d47d64ccd82de1722652c48b09123ed2468c40b00e232947b3848b1c8e102c6528f6709163eec0ef8f67081632946668caf091638042a185811c2a234496d4f67881601d40388e4303be102c6528ccd195e160403a8dfd25ba3eb470a853d11a23ec2732c6c722320d42666cca508163e442459438994b102c0378ced195e102c0378cf903be32942058ccd00ea01bc67985811c2a)))) (q (q (ReplayFast.packedGroup 6 0x17d640a90f106aa0d3c099868b0bea14d2b50c4370a6d4bf62a792fcad3f0a4431c569d896a158ab4dc7830f6146de8db850885bb0aec16e5699acc61e329f1d3e310455a5e358851d0b1a4dfc377569587a22f5ab49c0b303d15a4635d88bcab9309dcae455a784fa569ab47c3370d722072b46c18103c5243e48786eead1722f4b44c693263d5a1e40692e08beb10dc2fa52378b0a48dab42d4c522034404ab756838d364c7ab40c4372bd158662c29618abff09f4aff82e2acff09bc570567d84fa3d6c171878b103148469088682acf74164b3cd66b07f159de9f58682aceb0a5c307567388a257a2a95c50b2a554b1e0cd92c6ace355bc1378ac4acdf10cc23e566d86425072b35c70b0f694bf635592fc905b20b42db56698cc2599e333960caccb44f43e456638fea1592b30c587289920b6405882cacbf016c0f3565dac7615e2b2dc16f0db125de1dc8977076959663578c4cacaf20944ec565584a218d2b29c80d10ba1baab28c841102e183ab27c321054d593619b90fca63b176498e54e38166538ab25c6b30dd950163599404ac930cdc356835ca76f025404d80cf01ba4eda011c097004658d2b23d03f1dee16bc8235645ac5e0ecab21d0c90c65590637b941aac7f043488f53478af64d1ab1ec54f16f14d1e8e58583268d55eeabd84d8ac7713ec2cf56398b0e16145c25637840a078a8d3c69f234d58d61da83b7013258bab19c09701320edab18d631200e16d476d56318b5a16ac76b4ed99db240142d79008ac5f0d1c1a48036ac5b0c2ca4c50fd8d4643f2b15c50720b158a626b962782061462b12c6ab0d5a2f3ab11c3910db958862c1934720a545ae034916aac3f18ec36d561d8de64912accc1452b31586e33390e0aa5b146c346952cac33161c61656178d261b52b0ac63b18f1584ea2486ecab4b0f74ad2561184de0d3aa5ac58d2969583e2c6947cac1b4e0c8cf560b8cce19eab04c6350c62581e28090c8ac0b04cc9ed56038b0e153c834552daa5a14d2b00c257050d551e28e9546abff54143c255fd84de55ba980c6ad260157ee01b834728dd57e613e90bcabef1bcc98755f584fa57be35395eeabe71614a2655f184fa49c2af7d19f20f220ec3459444abdb015c05c55eb8796568aaf4c1450a6d53662bf94d8aa7b1614a9e55e787a24662af2c27d04ee29eaaf1d0f127fd57860a28534abbf133429b55dd8d7e179434e55db98fe15ec64255d984fa09dc54055d780ae040405c55d58a3a31d2ae9c58d0b0a31baae8d5d118f615f453255d18af615fc52f55c58d2e1a4cae255cf8166573622d84d8ab97572c508857d171d572e2bd857f141d29fe13b8a7eab9309f453c55c78af627aa51eca3b0af628f2ae2c2a50c71570e34c83b2ab8304cc0e455bf82664f32aded0b70c6556ee2a88c6aab7309bc56e55b7973615fc50b55b586820f9c1d955b38d7e51baad8c21927e156be29195ad80c2017429a55ab87a2420aad4c3410d7a1a72ad3d0f12add56961c594baab471c2436350dda1ba1b2aad0c3410775567e1e89270ab3b198c406559b84ee49c2539c27d04ee29caaaad5550d89566611981e8ab2f1634635559584325592ac9c0ff017156461378ad6a53f069494f83b6ab1f007c8d5558d8b0e1baaac5c6bd071a0e023f9c7f3107156262e986a920f1561e19b86b70d1d56163548b58ab070b94ac0c1bd07fd4f3e9e78354aaff0d04abec6bf070955ee04e82e4aaf3198c85c5577842e0ffaabac6a90d8d55ce11f85caaae309f4ab7c337069d328e65186e2aadb0ef41a083dd076955ae3498574aad3029448f5561866e5582ab3c21923dd55961e8950a87fb1ee410c83bf07660f2c1fe556387960fe2ab0c265069d271613b89c4a6031a8c980555f81d20fca8f3d1e710c94a7e0d2929eaabb0d041f483b2aab70ecc10581a4aab342ec2f85557816a0bf2aaac83b0fee414aaa9c4f10a31554635d8638aa9f466c1a883371759553610c8ef4aa97061c5255549aa021b12aa3c58d0ac55516358858d0e19550e44785b6aa83039c1f9553f8b06448aa9ec58718c94cce22d93328ea70f0c3a9553b8d3e1a845cf553990ca37aa8e9c0a51329256605289588c0f474c30355378d3e1a8c48954d18d565342a9ac31b2a67082c1f853478fee4d1aa98c109011154be0c09302aa5b04cc1a8552b8a2603aaa94c6f10dcd475e8eb86c4aa4f10dc2829474aa4b1acc1e886ecaa4708940755521826606040f3551f832a079287fd0ff24f14ed635193b4a1ef0f3c8cf90f724f154768cd951ba232467aa8cd44d2a2f50dc42f5515a2021bb2a89c45327cd54461c1950f8412049c0d2550d821a1462a85c7912799523e4068701107643c4a4786c6aa1318ec2ec95069ecf18ec7b3544d8d5e5132a83c6bb0c5d54168788354aa071e341a755018c6e20eaa7fc58d18d953f61aa90f10ff153ee010828ca9f3272c0be54f7a70a305aa7ac327060153ce98190ff232d216642c86c4a9e30f3c60e54ef8c7218c431f90c8a9db18fc31854eb88a61812a74c06109b1523622a84d88d93523436454e788ba0a1430253958cce4e52a72c20101d5538e22e84d8875b01a41d654e18cce41a2a6fc38b06fd537632f86e291eb029447a54db86220cc2879d0f306a9536610c81c4a9af080412154d5a19218baa69c6672791) (q (ReplayFast.packedGroup 6 0x163c0a686650d2a1afc49493c907de0a2c4a383cb11b23ca61df930a9387163c03a8073250116f605289871206163c03a80710032009c19989690c7e26fc14682771c6e16f479549698bb201d403996f68b1f053407180e10ced05364b4814d138e0ccc05289870b1e270c333807500e23ca44df86411cea16f481b4f29814a261c2c789c30cce26749ca83cb1f82516c79489329f8301cc038838d06fd267632f91308b1f01d4039863f0c6505364b4814d13861aa4363883920ce20ec3c780a5130e199c9ca83cb0516163c481919b232e04cc1328277137e115c435d0150c09163e46c8947077a0a4e98c82cd2b850a2e330960c829b02944c380e301c2037c068807500e6006401386330c7a26fc32f85e10c72167c35f89292c1a053437483d7128e4c64196828b11b209cc789414d814a261c03980750c6618f44df865f0d4e467c41c90670f3217844ce86390d7e0194494960d0cda19bc420870b0d0620ec3c7886b01c20344038806f0dde163c7e0894726320cb4b8b97190526197c15880f720f241dc392868b0baa01041af814d0df93f0649480e101be01d40378395067e0fd41ae835f0a8634441589197120525a607080d106623f0403980750c6602944c3863f138e467c41c906712d2178449486bf0c713f0606880e10662270c7e0978d052a5e3c4e3864b0d5211fc363884110721c2c833807500e201bca268667272a3ecc7268cff0d0207ec2a184eb2df55e3e03a80710666199c7d985bd1c995e364e180d101c20cc403986671e853f0603a80731f823ec43058f4092d30d5c4b480e101be01d4038899d07e60f44a628f990a8638fab11c62d2e2124ce3578932aa7702dc26b54cd8de6588a691c2131a4550361df940ca8ef1bc4a6652e581e24b9296fc6a32a75418e35e90628e0701a438148df8dea237a960c103258145b6034947683bf182c8b681dea2bb07bcb9f4837891e010403e4003a2ba122486288370026000c96f5463811e518abc5d43f23355676350959caf1316dc44786eeaf0f0c9c19280eaa7ef449405693f6a35f46bc3635785862e4e422dcc2190afe16e2bc1c585221153d605594f4af03195c83d8638aeff0f3cb09577d812a026c26b577b812e026c2bc57798b7e34e2bbbcfeb0a863f6a098c6930d2a04c2011c3c1012e026406c80db253a008abbac5dd089e1802bb9d7410af15dc61e78b5eaedf1a643488382aedb45840ba56cf8d4e5b3a315c62b0d395dae10983f0aed31afc31a57678a46149c8925765a67a081410581e4aec7177c1418602aec30804892575f868a4492baec037032e58d2a32d4652b455d6e2c3916eaeb3051411a85cb03c215b4298575786e21a7281cc58120720feabaac3392e915d4e22c84d8ae6709bcb9956218af65882ba8c09701320ee27b9c6e503d136866d08f72ae83026cba0574f8b3a50d4ba6c21307693de67bc8da705b23c42ba5c3d1079e2beaba4c3cf07355ba60cc96e8ae8f0c4418b8656ae8b0c4416a574380c21802a65c04729954bde01892f6ae8310a401b573f822a0542af0c5232bc15cf6ae98c690b0e31ea3c8c791069d5b3e35896ceae770c7c1545739839e074c0bf503b8d6640eab9bc54328c55cd61e783faae670fe49869196ae6333dc7d384851f555cbe7e58feb0dd23fbab96c6932c112efe35f971b0d392ec65d88bbeae570f3c5d257299832161c6055715807a01f28f2d71523ca2a62b93c26f05655c961379196ae470e14095869cae430e04b8dc3432e355bb603980e12dd95c7e108817cae3b402c3749046ae370d1401b57199e7a150c71c571799e6150c658571587a20f5c5535713814a22a2b88c32105512efe5fa83d7177d5c3e1e786ef237e0e72b86c51d0b1a444ab85d05b006e0504298570983d2079c1129124ae0f1604a8b5705816e1352b81c69b07014c4e3519312974f0f3c1e88ba6ae0308d42e456ff879e0e62a20cf39288233b2b7ec34b23a15bee07b872380da1c8a5d8c3d1079e2ec2b7cc123024a1a72b5ec6a72d795bde31d86bb0c69548e1189522adeb08141f856f3871e0e02b78c339066e2eaa9dfd3bf233d44068809524addf0f3c9ca56ed80e2037c1f8837eadd702ac0f256e98a5615d2b73c63710495b962c690e0adc70f3493856e18282078ab6fcb4d07ae2d72b6ec29716955b66b6c85db059a196c04d8657078e02dca7393f309820bfc18b8283066203440858037032e0792a8bd51728f95b6e37b931aadb348e416685db0cb6195c27e96d92db61a5404d83c7016e539c9f984c105fe58bc849943d0c7a17fc28c84d887c30f7c1f056db878e0ecca0d840927e55b661e380ab064e0bf2b6bc6ab12fd5146a28834eadab066c2bc56d38a4a5b46225852ea2070f0488156cf8d5e31d2b66c0d501a60fcab65cb4904fa2e82b57c6b12d5d5b2618a83f2ad8f1aacad156c58d7e18c2b61c3d107f15b06139904ead7f14143415663acc6212ab5ec6b10d662f52b5dd4470dd9448635d86f122414dfe358858d0a3a4dfc37556b98de22732b5bc5150a1a03aa257c437095d534634f94d0ad6b02740f456b388965782b58c6970a4a5822a33c5e328cd5abe3f290670a3a16342a386ef02965192b56c19b07695aae2258534ad535a348e548598d4e2162b53c18125f94fa69f48838ad4b4164b51c5b307fd) (ReplayFast.packedGroup 6 0x158474149878d6639e488449858402025c0869162802f108c026801692a308148a4494184ba0aaa49ed4ad08fa59bc01a836f055523f60fe853d2e7d23ae275942c91ab137c29f942c915f13942128466910b125493e487f822e07b40c7426185aa098432a4879824e531a399c03d0e6521d60fe925890df1084241843e908732d497388488d1f176c32b4541af221ec21edc2970c210cce13b9468865304cc9ac424d8afe448a0c6c5e1263105360c680e301be167c0a6807500e601c4199869f0d4e0f6c365883920ce0ca42c39199205a3db47378ddf2f2a0c2c2a093e9022a07ec0a7824d24c90ca619983db031a038c06f859f0652029403a807300e240b47b68e6f1c4241a442c93e909da11b408a81fb0f9a43140a843db86661a9c0a680a5031a01d4038806f0a9e25fc8888fc1133205dc2bd821708a212ac28286c721b616ea199c14d031a0f6c2c38333134e474a1edc18d13560ccc194d1111f81063619483db1f820ccc0c688f90d1e26aa3bed48b10b91a3e34789230d4e04cc9cd468f80e601c4347949307960e241a0893d079e0e2c4ae468f80e601c49cb418d87b63f04199953701c6037c2cf877d031a26e407180df0b3e21bc28e814d0d620ccc0998145108624d419b93cd0f1a419c3fa868f0dd6414c2e888718cca26fa437c07500e221bc72a48438666038c06f859f029a05bc1c5948310863bd2437cfeb0a7e3f720c6c77d20661ac40a6813301be01d40398071004a153c8168f6d1cde15049c0818d035a069475b91510e8244ec42c954905620a6a0c6c6b1029a153c0398f6d00e239bc03a902d0a824e043be813301be00940a281a51d6e07d408d91510e761d1c7b1818c8efb1ac4199814d00e6244c47e854f0a3a3db49c088e70efa051443a477d91fa053406f8025035a069475b818711d655b43be43db829a038c06f859f00ea01cc03885230aea21bc199887f0d620f6c489854f205a3db473785412702239c98f88752f1e1df6854954d11dd0f6e2918329029a0f6c199911523a50f6e35885230aea060409980df00ea01cc03880250a9e40b47b68e6f0a824e0443c81ad10e2068c1ca93db10b20cf418581fb25a61df41ed487980e6148c2ba80df00e2009498f81a310f20d04bc9838890ff148c052979690e34beca6c486f829a148c4374329829a0ca44e3833290df029488a930a865305341949799130a1a4c0a6886f263e520a437c98506525a2485488439356053407180df00ea01c44e1859f1c6214fc7734547a88e5cd2194c9850652210c07180df0b3e0ccc0a685470d2601d40398071205a3db4737904b10c6202c2dc931f1121210e4c283290a8e053407080df108626ac35e83f3130e0f447e586d12015210e2c3814c8a8f05344bc884306650ca64c2854706520534421c58712b9151e1948fc1029a0ca42a386930b0215d40c08843043205342c086a50d8a20ec3d085870d2621c4b8b886e90e31a4c1e7886f910a4cbc49e48438d4a475a2a3c329029a161c47c4329829a261435280e301be1b1441c906729c2581435f859f065251344ba43298d4a1b14b53978d1086202c2dc86bf06ae20e4833869101c2034400c802710b241a41ea83cf07a619942a388af11aa21fc4379319065221c246ac693265e2542457c0e101a2006401388af1282235498c832984de0ca41438f128a8f1b14421880b10721f9441d87f70af6147497e90530b6e151c04784dd22d55a9e35286c51086202c2dc86950d2621d442c83cf079623ac1e0932f076a5a9c47e56058d4a1b1441c90672df65814a6288e6ac0b053435286c51086202cb7d85b9130a1a4cb02578d908a1ee410d83fe8a4304542908546ac0b01c4037931f215221e40bb83372c095bee4c286a50d2601c403788ef12360cdc98f90a9223a4f6aa70c98529c21a94362883920ce2574a628922a9c31afca7089a4aad7195c15d9302a5e70f041da4ce789da091c0ef49bf896a19524c2d79b2ad65bec4df80e301be167c349979d222a038c06f859f029a1b0c352807300e201bc05286c520d221644c2883b1072210c18783cb0af6147497e87f70fca202cbc692f320a6151c2a285b70d82247c304835b0e0a339abcfc0a512fd5e7603a80731eda40b49f489a50d7e248cbca8858af3726fc0a697998a9e1a4c2a99797a22a25faab5c14d137e55ac2a7855312a611444bf556b81c6037c2cf96fb137e55ac05288590d265e5488a891eaf2b01cc0388f6d06b639baab5d78f2ad52546a268950af270f2c42c57918f425c5abc7c0df00e201bc012838b2f1a0f740d18233028a05d2ab5c0e301be167cab5578d80e601c4a6f5719830e472ab8bc33907355bee0a689c7814a271c98556f7867e0d72a2dc6091c654fa63059068a70321641ad93e90815412e35286ef0dd60d6c30589350d7e275a7e0c14d0b0e16144cc49bf829a3f04199904b0de6161c3498585133226fc2ba530b8b0e25fa7e0c0a5132a271e34991149387161c4d549bf81be009498786e7078a068a4c3c587124523564a0931911a9251e9c086c6925301cc03886990d220e12481c3390d1d23663c783392a5a1a3a459c6671ccd05360a688b28b7b0cfc1e6835c8b1f01d403980710d7e5da434c8388829b240c2c780a5130e05344e1863d137e09dc32f85bd2bde271a0a6c5bd138e))) (q (ReplayFast.packedGroup 6 0x33228b4d169298945be2c1916eafeb0ef4ba850f9a1f215a2bf9c02f08f9508e04d809928455fc634a86990c5d5fbe3309082aacf15fcab353d386624f4abf6c3412ea133a604c80970682434264bcce9192e0b6466a57eb87ae1c32bf4c1b1043d5f9e8b98468afcb026404b920c8e97026404b874aa41b0ef41db485390a64834a0c57e386620beaa80c2772a02467abf0c03500660d2a435c45910d55f7e01985292fbb15e49cb857294834e54520555f8dee167c35e955eafb70efc17483150772082c07557d98dc25e3a518ca31181a15fc5174a318afa15ec5184a3d947a15fc2be8c36afaf08cc0a29306afab0efcbe982c92c895f4e01b81a12c695f4625d85930ae55f3e04c809b25055f362ef828323495aee1e796bb2e695f2e9d394010cad5f262bf880caf8f197c33e57c585d21c1abe1c4bd09a15f061918656a39f13f492b4831a39e20c2bdfc5810acd5ef62838b78af77204ca22d4450d1617cabdcc56f21615ede08a8152853f091c158829ea3071ab48c155e5951e2e5c1398af2ab735794adc8b40a0ef197c83b473f8e7e2b32bdac68b069d5ece3e387eaaf63066cab657af8cbe57ba909d213115d5eb61669308af571f1c3de57a983f65cfabd3c5d327515e9607b883690df012c43757a38d7e0e22bd0c6b307ae44a2bcec5e10cad5e6e13b93beaceb1adcb3a51a3a3465c9ab7cd6f9006d5e662bc94890ae55e4634e863904ba5e42bcbc2c921a15e563328de2af27199433d5791863e0dcc153578f84ee57babc6c5d92f0b1164300574d84ca4692b81c4590a5d5bf62819784acef59dc2fb56fb8a0613ec97156f7841a5d32ad9d71b2b655a9e14b96f6ac6333f47a082b11e292c869ca8b20ac0b00d40168027003e0f04b2255f58a464d3aaa6c58528f95366355858321bd495608a81ef24a9509e21184b7284e1102a45c05f0a5d4fa61eb833f073139de35686c69b034fa473b8d80a8e7199c35790e0a7d306e46c05375837206bc6b54bf38d265c0a5decbf307ae2ef2973c25106f24dd237dc4ed0df54ace207873ca50307c407c872c8b7b1adc14b85bca43313cc23d51bda0ae0f348855169a88e4fc288cc5c7021a172a73fd2810ced39f69398021011136066c081af1add39de0d98e769bcb06e40d98e7c9a572b8c54a827d150133be1378273173d251e4a38682997b32f45ab826f160d32f613b827315cd10b6330934a880300fc03e42238446536473f8d2b014a017c32d842d0bd204fca454375855a0aa41b7825c844748e437a86e7042e03c4973837529b237941fb85a304461d7c65e8eb90b961c4c98794892232017c0be840119dd44669eb817c9d731bd483f4cbd997a085c37a84750b9d3a7e08d81509a570dd465e8de5042e53649738d2b02fa05141c88a4e9a5704cc0be838b028a287450586ad0dea1b1c41d878f261e466c5164cbd87ee168c1ba80f104461d7c3f687131bca085c37a85cf25ce11fc250849529c232f469c93811a5539fe10b86f50992173a702c25725e933be078907b23b233bc71a8f071cfe46f477e4cef81e238146778cbf196246f466f4e05808a538403d916924b6122c79f4de98cea0b3c32b4de58dea085ca6c85cb0b9e14b402f8071023e08440b28de5013610a4ba085e9251a5c6c34e837d082a5d1c90c4de58dea172c10880710a5a3794bbd857911be0ef40ea4de58dea173c2e5821123f933261e281e499834e8c16a4ca184160ebc96749cb8aa21aac36291192c210dd61ba94d8882f15740d243758dea4c3c37a93e906ea4b9c0d681b1082e085c2e59489211e10044428cc1036238142458e9e88331b0c326441786ea4fa497382170dea106420b83bd29b2172c0d6948908fe06c410b847502fa08444e590631d3e51cc66444198dea085c2e5837508fe4fa40dc81b1035a4b9c20c853108ea4b5c6f28ca1091637a220cc6f5042e06b49598419077a522475c553786b60552a45d3c5006d3ae69f4837508fe4b9c0d884f5089611641c8864d199243247594cc99d72122c66453818a7e155274ed48b2351389e24a847486eb1bd407892e70362085ca6c85cb035a4c3ca4486e707ee168ca9b94e10e2a1d8411081eb03e207bc7138e9d0dea172c296805f027e05f4038928d06ea0df49c091d10d3a17a401b4e05835a3812713c40102ca389aa9bc6f525ce06c410b94d90b9606b498794892a6e32faaa4c42509ca11a2a9bd3d71981538601d807ca9b34b9c10b9482a95b198432f8b2aa9171ab43558bc0a9071bd40bf85cb02ee14c41c594498422503a9f4c2170dea173a9edc33f07354e5e10681a2a70303749de85a0a6170de41b68414a5fb02440478d6c993f0c1464f52fb806a00ccb7e520b83de482c0a752e7842e1bd4969d08d0b9d1f167a4835b1f891c863e28720a523014c300828ca4d70f1ca9452658de2173a92cc0f924d53b66b188ed8a20f176488351d784b20c641535163820e46d28a4c4f9085e11f286dc49d011142a6a249394a0d30c5c8fb90929d2b121c9484c9f993e3a5228fd15f0dfe147cb9f4ea586420ab2702c1b903623814a448ea48e8f16440c787471001412e33095f4a0671afc2f086309f8308ac7b1c3e5082939e640b88609cdf131c2b94e318f2e465a4e3d39523024e124e1c38b046610524dfc57d101926e603097409333) (q (ReplayFast.packedGroup 6 0x623430485e11aba2354317493d841a34fc6a68aab1a8d1f8631080e5054e475c12d98451a8e35443f08d3d1aae14fc49e8213041a353469f8aab87760e5c555493d8c42475c07282a704b6034c00f98451aa21f8469e80891aae14fcc1d8d411ab216b4566987f0b911f866a3820f041208446a68d3f077635646ab83970a762aaa310c7e11a7a608431047e1927a1f8431058638e861f44236493d81ca0a9c01a8621127a48b6c318d5a927b0394156982f1aa20394153801f01a6188404491d71a8e02440f58d5d09da0c246ad847f307635042538d571aaa14fc07c98128fc31f843048d5b0c3a188c6ae8d5111ab034c84c8d4f06ae60ec6a080e511aa35546a5922d1a912356276842101f21204c4084691a9a1f341058213218a4dcc43a8d588fc3034c07282a9055a007c01a83570112356cc1d8d412132618c2538d571a9e35446aa9819218e2352310c1eb01ca325431093a1274e0ab46a198871a8e0d5c3f08d5d01220c246a48d3d1a9662441b392b9127a35546a0986701ee08049b987028c43356c64a806703d6034c07286090c3a188c3108d5d1aa213b4c498d3d041e08241018d4d1a7e3504187808f01ea38cc3928d4f22fa625415ec2a723ae09146a382bd05ae0cb46a4589581be036415287e106ee05743ed8d42b127034c0728d49066262466a58d49081e101449e8d40b11f431c0aa588d81ca60bc15458879ab6621c6a4588b886214d2c44c54308d960961ab91d71a8e0c2404880e5054e09446a1801f055a07ac06998250112611423f8d511aae13b429f981301f23554c3fc4a71ab5609664a90cb1ab613b43118d50927b356c64a80f51a9a07ac0728067127a0d5ca5e91d7055a350c6a386230c3a35446ae84ed30ae1c4cc128400927b356c64a80f51a9a039cc3f8d491a96621c6ae98811aa2188c49e588781a6039430e92a706624e9cc42c3c305fd62060f5830f09da62042a18d59041a34fc9b99883811e1c0ac40d16d075a02440078d4708de18249d3587f9ab6325407a80e504a250849d08d510c1218746ae84ed1c664dbc6a7587d85ce0cb2c3dc357054d61e63118d5ab0b7616c6aa58779a7a61d629f8d56a457041c189922b1a9561ce128936cb0e30c4c9d282ad0fc2350ac37c37730db416c34e586b89ba108c25b43a987520552c34c1fb00d20d6c933917923121da400882a0a4cf002c0069266a82f0c0c18983151a8a3534125835b05424514a0b429d84920c14158829ca27f44fc03f586789ba137cc32cd5322923542a05c405281560be30e8d5aa4c3084c3289260b03f004c00a8151228a0a72a9bd08d1a9e0424044982f1aa2607c6a58d490f9a4b0c86295371a9960be6a48d4b020e05cc6a08d5b004260bc8438d54b05f60bc26e809301f2127c84c80891a9e0084a2e8d5d30c63514035830d1a9605ac6ab8d3d0b6a12340f79094b0c7127c311931508ed618600d809b019e354c6ad8089094e355424f83791aa1617e037810701d561766a0808506ae019c03b80ed02fe0db41c583691a8a353418581f10fa652640488d431a8e0b9c195585781220c1c8bc4085810a6174b90c1691a95481e1828d49240e351a042c167010a615c6aa40878866421a042c16b00e2137c26e84e31aa2354c6ae809b085e452485b80870d7e18b40429720b0bb136c0bf837106ca615c6aa8d5b09be138c6a88d5d0c3659bac2bd85730b7043c6a4585782b601c4c10817f06e20d94c2b8d51086649ccc2cc49b1ab5615e26d84e509da354c6ae809b01d6615618b8d48a6d710bc843408789b6026c26f84e109c635446ac8d5d085e432404392968fc30ac46a5836d1a891f6e8e8936a86f3613c6a480f9084a1374037810730aa35643ed81f103de07b46a68d3d1a7e025c6ab92971d2a35743ef917308d2182c8b083791a891f6e0838d5701f201b426e80930b6a3a543ed87e10fa61d841819143a2860882c2ac0f909ba16bc28487df22e66132c29c6771ab9614606a80d70ced613e2438d56b09b22bc29d8d56b09710146a5584982be34f2c23c4e31ab96116c22801f308e0222c22c0d7308a611e24f8d5ab08b00d48645843a85a42346a75841a37260fe2078d4ab07b03dc03f583b82e6352ac1cc36d1a95563eac78088b06f0d9c6a55835a2a234fac19c4992ff91bee24486fab063186c6ad582fa16e354a3b6c76d1a7960b61e081e8b057608c6a5582982d6609e64a98258916355ac11c1691a8207b48b08d3eb04305ac6a5581f8c161084276846eb03b4cdcb8b46138c32184ac0dc49728b94c361e380ab03d13b1e1fc930d2c21347e7638d1f09124062763c481090a34ba75fc5b50b563afa6f0c5af1d8d36066c08de0a9e353c46214bbd977a2eec1eb8bf0977b0f441e78bac975f2ef41e883cf175d5d2eba58afd07ae2c325dccbb907ae2fbac06c3bf3019588e28096230c5a00d423e581983de14fc0aa5817822a1c0a9d9c0ef276560569d393a505fd604e3e5916d3023004c233580f9e423d4c1588d0cb01b434410583b2b01708b42e45809845a172ac03c3cf07a22eaac02c3d72f1116762ce93c101d55cae1e8972a950f2a1c5398abab00714742a256598d625962c00c38f06fd5ffe08397fd80aa0222bfdc65109a942ae44790aaaff3026c04c809707761a6c2bc48b9af9e22e2bfbc095012e) (ReplayFast.packedGroup 6 0x354c27f8d5909b6356c24f84971aae32546a785ab08460a6485048378cca091401a801f0c121794a1083570d7e0a943188d45108e0c341508c95229a1c3ca2d8d55039620dc6a78497216e1352a2dc49b24e55086018801102bd4e761a195c52bb94e66271830f22f14dce0358d4701221c3c3e98d4b256735340fd8d3d03e24a8e0b48d408fc30c443f051778cce16bc10b85811aa2137c2828d5b1aae172429d866f133e45da256cd4f1aa2108426f806d013611fc0e5801109f64a8c6ae92b31a8212b4037810730be480c90283151a8a351c6a6860b03e25f9cc2b44ad81364a8c6ae8d511a9e141464a84ad26e6182430597cb1a894dce26f81cb1c654ace6a884df1a9e072c008983b021632549018d450c1638ca951cd511a9e0c5c95198411a814a8e00884fb062e617c64a84df0396516c26f806d039619449438d471a9a02440f883070c4148b61a2812b2ead458e2808011062e617c00d88471ab5215ec1d8d41094e043c008806f30c2463c6ae80890042458c6a2885724e6354242bd83b1a82215c6ac81f3304234f42a19536a2c7043c25391632b1e0e2c6a5518f862e463a8f8c0f500f9425e3328d4b212e0c44bce51cda39a07fc0f98d4d1a82612c95151cd8912072c276806d0612024406687d30e5a431438787d123e247343058d45274a52c46a18357007e01fcc388d3d0a86604443a51cd81220c24276806d03961cb43e887d30e1e12248e651f180da072c39687d10fa61c3c2448609239b47c441a5177839601b4c1d92d51a82353c0f9848122ed46462b69790a2db0c2415f51398c1244e46a2831306620cb48a0c3c3302944e6304860b1aba140c84948579aae042427a829b1aa260ec6a0806f00223524c3080eb24064a6418b8d451a9a35740f898211a7a14fca9b4671a2da119a14dd27b0042356c853842f084e134a0eec0110606617c6a4415da2765042008c15d192a004423f829b1aaa034c6ab97fd091a353a0aec011053635542498d56810720dc6a740119aae05746a2829b1aaa00442708d59042635341088d3d06b6081c6a0820d26e6072c2da88572415004614d8d5503d607746a080111a9a083c10582131a7a4dcc6ac85af1aae14f41b7815080230a6c6aa81cb010619c40ee8d4102ba351403581eb061603343b080111a7a08446ac85af0442215e06980e507ee0cc46a4401182ba3514035829b1aaa072c33881eb061645e43b4835b054200443814671853635540e5815d1a8a023c0618d3f0412082c1068d3d1a9a356433898688c4345e412dc713106d077614d8d55039605746a281eb0406080410288571a79072e07b80f904b5020e30481dd1aa20a6c6aa8083192a60ec6a081cb0932353c6ab85b503ba35448a4829b1aaa354c2118509053338543ee41cb83ba3544073847a810718840ae8d4506160a6414a8d4d0106072a310c60903ba354407386211a9e4adc6ad4621853635540ae8d4500d607ac02088370c421c3c14b82750fa6023c0058d3f029e082469e4aab80fa001c23441dd95560772654c481251d077614d8d5503ba34f41018d41042235642d78d570b92121c29d8c4895570a6c6aa84df03ba34f41048d3f011e07ac0ae8d4500d6080c6a080f9041e3534185917922e608446ac80e701ca11fc6ab853b08da4e74553c60930a5215e6a68d3f26e60c2c1ad988283bb355c14d8d5509be05746a2853f03ba3504c1d8201040a325469f8d4d01ee215a0eec53f0536355424385b503ba0dbe3a187ad0aa90a6e14d8d5a83bb05746a2981903ba0dba14dc29b192a352425380e701a60394654429b853635346a592c31a910a6e6ad815d1a8a07ac072830b053634f41048211040634fc6ac8d41011e03d46a48aab22721d6c553513982ba351403581eb27321f4c6a984ef09d635746a8849b085e5172555c3f725712a9e11085ad1aad0a6e0ae8d4506b607ac14d91cd02aa34fc10688d59ab219c629e8d56853705746a2835b03d6039c0728741218a44ec14d82b11a8635246a592cd212e0b9c6a08d4701ea024412594110ce218248498d5c853705746a2835b01ca0a6c89c8d431a8e35243f0c2e72599020e8a080828edb19446a3462182ba351403581eb22ae023c69f820904161db46a6436f86b6353215ec6511aa5096e6a0983b192907760f5820f0416084c69e937303ba35620e5c20f041660d469e415d8396057464a98390fc105760ae81cb0406350407a82091a7e083c6a6862101a6039403d870f0eee0af4c1c81ca82bb072c07280df01b200fc0208d431a9e094415482a70d7e0ddc0ae87da8397188469e825b1aba0dbc46a9825039524f631182a891ab34f431081eb01ca32540e580f51aae23540aa90c50e2a020c03d848b007e356c6a894211a85096e1b7948701a635046a592b31a91072e6a082051a9a081c6ac81cb311a08ae3748d5c839735041028d4d040234fc31080e701ca037c06c825b04b2351c1dd8397045a548c1158aaf13c62a9c2bf81cb0eae1edc1ff48d5992a18840728d570a7a14fc6ac8d51041a081cb118d3f1a82356c6ae80f5284260948c8803f1a850dbe3f0983b02f20d8c1b788d5086648b246ad83b02f2355c69e87e106ae35043108d510a7e60643a187d111aa356427585ad3086602c56648d59aa21f841b7836306ce188449e8259274e))))) (q (q (q (ReplayFast.packedGroup 6 0x425a237c4fb2f7100060418d51091204bc6ac81311a7e004404980011aa601f427d856f0e3216643f1837b8b461422115c12f1ab207dc0418d51025234f4012802b0022355490b84f51a8203ac0f78109192a61d40418d51025234f419381130f961c8c04984851aa613246a741f7804a00ac00880ed039603ac27a8d54825f00c430f8d4503ee0c7cc3d861f1a8a07dc18f81291a7a07f40418d510a8604c469f812f025a0c9c089803110ea1d0c3e8822b23120244049800f1a8e354c2378609055e194c1bd869c845700c439641f78c3e351401881f704563524189872da28a1824154422b9a9a020c6a88113025234f40fb81fd0a860c9c8c482bd045507de30f8d4503ee352230fc1291a7a187c1ad88531a99187e6a480831aa21cb46ae860b0c3e04a469e81fd0a860c9c089914524ce4622429cd49010635443968d5d0c16187c008835712a2352a30fc0831aa204a469e811306220c546a38d4d06b6187c43a474db0d235346a5840523711cb66a481291a7a07f40418d510a860c9c08983170e9a1f2c15ec09101260af46a341319a92214c6ae81311a8a04a469e81f5011e020c6a88327022600940158011062e1d3439680eb021e355426f8d4b2e6e1c0c6ac835706b6502c6a6472d90a635740948d3d03ea023c0418d5100d20c9c26d84fd0a0613dc3968d531ab235543e884250a86613c23348539a92214c0418d510262351430581291a7a0c446a39875282d214e0418d510262351430581291a7a044c012802b002246ac87580ed039645140758d551a920d6c27a84f11a9a352c6ac8d53080a493c42950eb9a9204a469e81311a8a43ac6a5835b1a9a46ac0088950a357020c6a884ed0262351430581291a7a07d4047832702260d5c3819145810635440948d3d02260094015801101da072c0758d5509ea13c46ac92eb1aa504c6018813126763522098c03102620c7c84bd837054d04c60948181026200c46ad9097039635546a491ab0626215c95c83450706325420780f51a81425e6ad861d1aba185c84b90eb8106354427681291a7a023c0fa8113064e1c0a84bc35723ae195a287c4f31aa9020e0948d3d0106143c6a28d4b06b635341ab801111aa35244a8c40507e5235618a8d488a1f61e4287462b825234f4012802b002218aa287c0330a1e11f2315d299021e3534901835b1a89143e0948d3d064e044c26d84ff09f213cc6ac8d531aaa07f404981cb0f9604a469e84ff11a9020e04184ff1ab204a469e84db03fa13cc6aa81cb02260c9c27c8d5301261c0a041c033010643220c8c07d0193001415040838a1e325406490c50e2a020c6a480bf0321143e24e8d551a9206448b198468107356c24d849701063552064c50f019206446a4450f825234f4089814e832304a469e8069064e00cc2878313062a0c446a28d4d1a8e07ec048819122f2072c6aa98592191187e8a294108a1f04a469e8327022600cc012802b002203acc2f80ed021632546a081ef029e1c0c862808f00021c5469f807d025a04bc23f90c31ab507de189803130f506463b4924d282104a60c8812930aa3572094c1f70322049c69f808f025604a41938d49062618ac2879821192a356c4a8861f1aa125466a2806b09da1c9407a90971a81143e31581911a920c4c6a2806b024e34fc0fb808f064e143c39298211a96325407a92a28c57049c69f81911a920c546a683111a8e0e5c1898d4504960c9c87541f7832203a40938d3f004a00ac0f681f71a8235349c98d48832300ac01280110c5603ac0c88d4d1a92352c1b484052d99216e1b48d4a8fb34b0c6a5462b81ae06446a68d4930960cc20c8c62b1a8a01ac0938d3f011e0c9c0fb81910e9a254426d85010a0613f43968d511ab2354c3ec856110b525460c8812b025225443098d5aa1d745f416049518cee06423a6c0250056004407681cb01d613dc6aa4191804a00ac0088d5d032203b40e580eb1aaa13d44a841919aba06443a689518dd235623a6c50f00664a146a88d4b0c563514305806b024e34fc047832703ee45e4389917302d660a45558c948a1f13b42749864832335743158d4500d6049c0198025005600440c884db09de138c2768d591aaa35442cf850f24e506466ae8d3f03ee023c19380cd22a61d843748d592df607dc08980250056004407585a10b3e15742d1823d032235041e782208c5760e431543278e9a3574193982f064e0c0c01882a88e9b0c9c1818031054e0c3c6a69837064d18ae01882a686fb189c31543279a8a0c146a3830b1a9a0c9c1d7837d061a3574008874d1ab2498429585a08e9b35141828d47061a35743288d530616353419383af1a7e0e546a4801100560c0c1be985f192a00949c98d410196044c019856128321d243a687130fb212e400384251aa2581c23f91f0864f35146a4801100560c0c1be830b1a9a009407583051a8e00c4875832726790df60128d45240e35541828d471a920c2c6a6830d1aba02f418181130022140c6ac948707ea25441f88357068a35041fb84050c9e16bcb91837d241634f2a43c30d1aba13f46a985011aa210942818d59060a351c1858d4d0196044c1ca83af1a7e1584a0c874d0fb212e2903c30d1aba004427b9206a8bb07fcc1183691a9950860fe81f31a7a5c846a0462180ce13840e58620853300d423e914908f2) (q (ReplayFast.packedGroup 6 0x18c0088d4b02ba48140ab84db09fe13e42808d431ab2354c6ae8247012650ac186913b04b60a3a0aecd4b025e35540e58d4900fe01d40318d5b03ba325403380111a8e024418290910ed244ec0ef815d01d6136c27f872b1ab2096ea2e94151a79057604d815d117d077e6a380910396077464a8067062e0c546ae8d4d25664e620aec6150c3619720abc4ad1a9104be6a480111ab601fc27981571a8a096c03a92051a8e092c24d8519025e3574031832b05ae05743b3917d22d9057619581dd192a0a74a088d4306ae0bc46a595290725055e1898623280501fe12d847100fe35440ee8c9502ae354c2648d4f090a354403f81571aa613246a78421025e3574276806303ba3254033846903be45cc3ec8281066235346a0831101ea0572140cd5100fe04bc6ae84ed1ab60a0403181dd192a0ac43ec832b1a86352c6a682f10b8a146425081691aae353c69e853f08420d6c0fd83a882af354403f812f1aba13b4031842502ae11a43e4917d06620cac18882d71a8e092c8b641df89da077c673824b1a861f846a3415783ba609a03fc2811aa2018c0088d550532354c0ab8d47013248149018d45080e01c469e81dd192a01fc382830b05cd01fe0f781fb00fd055e6a8806303ba32546aa82991aa647cc3e7913b081e055c6a28305282210143828357305634f20abc2bb05320a046ad80112802055c32e440f8532354c6a88d55081e11c68da8d44881f018c0ee8c9523e61f248be824b060a1c1439e8d4b1aba4acc8b6831523c50a666a88d5509be077464a81cb0502019c00080110136480c6a28299080e351c198873d1a960c546ae8d4d2566615c3b4885506ae0d6cc2444078022510c90242998502004404d92031a8a354403182991aba0c5c07580711a7a1db4202c4df03ba32540e580671a9610146a692b306b60c96c2b876928210a6626f81dd192a12240e5806300ce0c3414c82b11a86352c20784051a8235340f884ad1a8e4dccc2b917315550b9ec258d4c8533077464a81cb0df50a06074833104b74f5c6a54129a5121c3a03fc4071a99018e2878d450c12018c39e8d5d0c16354403f886d025235542cd84d68253356c031873d1aba143c6a2860b1aa2182403f886d1aa6077464a8129225a353a094c4e90082123ca1385eb0c8d01fe6ad80630e7a357424d84971a9e18248a48d5509c6072c0ee8c951aa6108c25b825b0fad018e2878d450c12356c0ee8c9500c64a9c1968d5d01d20c0c18a83110c16354495b8d4f008201fc323886d250501fe6ad81dd192a11fc24d8d550396138c9b991f10251018e2878d450c12356c00883250e4e3554140807f1aa201d40318d4701220c1414c8d5909fe5fcc0754299892e353c0ee8c9528421882031cd5b092e01d40ee800100220b9c902806308e20a64860407f850211fc2878d45064a1c9c6aa81cb05ae077464a860b09be44e46ae8d590e2e351c32882e71aa6350c158803f00fe1c3c3e3984c8e2f35640e581dd192a019c04883050496612c6a681ff0ef10a062878d45064a1c9c6aa82d70c12356c0ee8c950c8e17ac3918d510c1612246ae82811a860b9c84984fd25050a061588247007e60f414087630e2d1c8e6ad86090c8e004443687230e5a14046ae472d8cca4d4a391c0750e4603aa393c6091ab600440978d5d0c163544279883f09361c8e01784768a1f182418993a5274e143c6aa92b9310a0cb2287c609274e351c00887231aba0c4ca01850f1aa2077464a91cd22723562391c313254e4504198450f86260af4287462b853e00fc89f4407880e35020eec1dd1ab5187e6a48d43095b0c44c3e4379865a0b5c8b6435989be07bc243853f06b2003cc0941dd83ba35221acc48706b10a6e24f8623262a11ea0eed83b1a82618414d81dd1ab90a6e3158d553076350400891630c3e35441bc8d5283bb60ec6a0986103ba4b543158d553076350424f8d5122ee0de46ac84ad1aa5077696a8d4f304234f46ab81dd0a7e14f46a8829b1ab107763158d551aae1234c1d8d410b6a138c0e598211a7a07bc62485c9053635441bc84210ce2354c27d81dc8c57215c6a4461f89fa0c5cc2f435983de14fc338432789be120492342bd9ab60a6449e41f78bb618120aecd4703e2615a097c12f1a91055e190861d280504c6213981a825f0c5c1ac8d4a825360fc6a04083821e463a012c14b02ed0006008802b004a020c6a881311a7e000427684eb09ca137c6ae8d591aa63554a1a98552d6d000600081291a8100060158025000235740978d592dfa3522094c1570002357415e812f1ab207dc30f81291a7a0c9c08981ef0f9500060978d5902ae07dc30f81311a7e020c6a881291a7a0c9c0898025005600446a492291aaa00046a081ef00063254c2f84fb1aa6024c3e5400182ae04bc6ac8d490c3e04a469e80011a8a07dc19380831aa2182c3a641578c3e00046a280831aa204a469e832702ae1c8c6ae860b30d223546a6415781d2187c0008d45025e35640418d51025234f408980bb039635546a4862b062e0c440ab8d5d1a8e1d04305815c8e47187c0008d45025234f4193811306460c746a68d4703f60d6c90a461f810635440949876845715bc2d0400180020c4c6a440018002325401882a724563522000c1291a7a08ac0978d5903ee0c9c089803100021c9c0fd8d4d0062) (ReplayFast.packedGroup 6 0x42dc23a84d4a21b1a7c3518b94a0270174886501181e25fa274fc1f51d3d349632395510c99347e10593769a371a4ca5046158c2a347c24584870906347230ac6151a3612442468d249a3740442498d1a8c2b18548094e2b9c563f62a07c6f10b8d502e288845309a1500e68491671fc950062c39788a7ff075c26a53eb8b0e4b0a9e7c88f0b714e969ed938f83024c929c1c6671bc50ec61d895572c5d4df609f9330a6e7161cbf551a1a342102a9b7c6bb2a1250eca42832129794cee18682a0a62b034c2cf52eb8fa20c9a961c21922d14ade9d383b2a5670a9413143db8d7211941ed5065a98a419443052a3846a49924cec667133a513294dc6b1079e4704a2386eea513503c9468530a4c31124297524f8afa061cb31524da7061b1a923c1332d1948ee85b84d0a45717648d252178cce0fba90ac6a724171b1c42292078f725b0a901c5d32ce947ce33087008c2b185481251e38c7e42b28e6c63b075546d634d83410686068cbb951ab97022dac85c8b4ea31f173c8b8d08d02ed236665684372aea20ec46c8838a28b09f4a34513f897e113426b513989ee146273cc5d3289a39e46664deb8cb619543bcc31d0ced171633385c48bf302443bc45bd82662bb42fc8aff1bd644e48b88b1923361e343cc8a7515da16f4596913f04ee45128b8c8bd0d4a1aec59683d714ea466c8b896a6a27344e459251898f62470289ccdeb0bf22bb40998aff299a2c6435c919b0f1a1e641e6833706be419c1ca94c52a4a0fb42c0853d2e3937ae5878a751bd61e3c3d885f915fe44e4b618b18a27344e457694a7165609dc1c88f20a2732bb42fc8aff227244fc13b91452bee2c628bbc2d304c54516acf8aeca27317e432385eb2bee44e458c4deb95da17e4adf8afe8bf317e48878b188bf317e48a29063165205144fd857f22ee37ac8d294aca2ef0e3c1fb832b1f2142ee9e793848bf30e3c35e86db0ba21a5c85d85f90a5d42ee8318b29228a2caca56852f263e10dc4fd85ef0afe42ea8b7c277279e42ca8b6c57f13f50e5e79b83971e89327e1258c9ea2c7160499251458d462bb28a0d10506b944fe31d863f165544e689c8b2b15fe0f4431d90a9165944e6320863f168a42e458350eb9026595a85cc3d12151425e10c9210a1230a5c79c4deba69620342da92e09abb09dc6ab4d5b8d061c2c3c94721808e10fc39080a29aaf1a8c39786e310061e5c6ab4d598cc609f4409878f1aaf5ed42f84d558ba21a1c6f586569aa70b9c34b934e9aa309dc53b4d4f879e469c3658859108a16a43dc97349a9b5e3c5544d4b8422167a6a4c3cf2331350e0f481e107825d9a1d4cd43078a140c84783a89a870c8c1098d430a060fc40cd85a09a8f0fbc8e9400389be000a6a2c1ef043d350e0f28cc928d9350619c94509a7f15ec2a6916e9a7b148c26197990a690af62ed82e703ee4fec02c82ed0579349e30e8ea499cf068c0d4820d0ae510ce21990c8992b1bd49874aab89d616b429d84672f661552553c7c90e22119c05f807c8b23139c2d685908e67045c399495189ce4df249ec1e500ae078a46ac05d00b2079a45fc1210349216e09082010349215e5d38bb490ab5ef45c348538cb6133417f4837806a0b5418e94288fc317a417347d98cc2199ca4d94b28eff0b341df82fe8edb204c3c793ff0be11d9e35190828ec71af436d474d88b614d239ec3c703c51cb632f978e8e5759e433e4727aff60bea391c09b09f64e3a0eec1dd1b551c5e28884d88e0b319c2c38c788df70d04baf4621ae22195a30fc4650c21185668f848f1a4d171632f85d30cf64fac2f7401180e600422cdd23b069d143e1a0840689d3199434744ada17257f2203c3c1080d106e1af853d2211063e9f49193057e106c0c74471af3a199433e440fa1025f5c37b4407a65e5b54b7b963a880b199425a93528753084c2cf4379859a196a1b2d3fb08960c9601b85e905a60b9e261865a857b02e408190e2853b0344b1f810d1372135214cc4d109ae0a0608180b884b702cc22d84d683bf1a64348838083bb3dec16c8f14839719dc27e865a810b02541e0808482bb0404174938a810b02ccbae4063897a4b8a000c00103ba05dc031810b1a9100e606a82a6802309443ed40019a920004008815f0072216c6a6403980c600e46a880010022057c042835701ae03540ae8d450396182c55341cb80c603b40ee8c95061652646a1810b1a8207c40338e331a9e356ca4a83251a8d057600080113072057a01cc06330b60004008815f00c6035c0ee80391aba3524085817f06e20d94c18966e807335240ee8c951aae124c000801102be018c07680d701a2033c085817f06e20d94c2e966f08661c3c41b8037007201f20abc47f216d04be2e0846e80ff09449b740639a92356c03f812f1aaa018c6a283130c460af2031c12f1aaa352403f80750022077c03184e309ba35746a98317013603aa031c1df1a9201fc03a801100c6357418b93c501d5018e6a4806302ae351c182812f1aaa072c0ee8c9500ce096c04891790ed25044395877f0496057418a82c107ae353212dcd4b1a924a6c95941df82ae351c125830503ba32546a5812f1aaa072c6a4807f00ce03a426d84ff0a0235646ae815d28ba07f469e415d81221cac3bf837882af077464a81570562187a0abc12f1aaa072c6a4807f00ea))) (q (ReplayFast.packedGroup 6 0xaa404481092049110606580530552013c1288039011203549d08e1730e60d5c084974f08821d747768dcd1c360a1c16b92e88ebb01dc0b894028883032c03f80530552022406a93a10c1203b484d974f009e11021b9c37330ca488a21ac327086a1f242f5871d244a0b5c96844419f7a3b346d38fa903de0234240914e81970aa484d80cb1c8d10d6023848102ab108419397ab0881032e154909b02d63e4203fc2a9213601fc7d682a9213601fc029808901aa4e8403780cf04a200e470b86170d7e042406b80d32e9e09940aa92270c76031c32a80cb30da5c6c26385a10b9210d41878f98886b40aca2b903482ab0aa403f8053011203549d0806f019e094401c8e170c2e1afc32a80cb30da0ddc733830f1cb1032e1288053055200e404480d527421afcba792e722aa0dcc21a8178818f033c1a0986c80ff461c02982a9011203549d082510072385c30481092e9e1d7403f80c71df20aa4027805301120424128803905ae410406a93a10c12032c0b88fee81970d5c14685ff01964ba44248dbb25d61d0a065c0011c224bc419340c78196031c1ab853f02aa1d0c3e8846d285a121c9b6901e80ff1d7402982a9011203549d082510072385c063860906ae042484d8dfb0a7e5384243848300fe3e9a6fdc2a9213638fc02982a90112033c128806f01aa4e8401c8e170c2e1afc6fd4e3f861e3e7a3aec2a92136614c187875d1c7e4b9c7cf4e3f80a60aa404480d5274201bc06782510072385c30b86bf213638fc6fdd05b2f211d76c29830f00a60aa404480d52742094401c8e1705ae185c35f909b2e9e1d7471f915506e605e421a86548ebb0c3c06382a900a60224084909b2e9e013c973816325da3e747648dfb0b6a010c0dc875cb0a70aa484d8e4d02d63e5ac09c53f29c3614c0aa467183fa150cc4794e0801f604c0078670adf307bc0fd8ed69aeb02340498d74a2d7023c8b5443581361a7421a96f89da33b447de586381f23b2ac2fd86302a1615e52f858d14b161560c39696ae2313b4236446ba05611ac80f54578a7a16ac5c38c6f277e3012948cf9f0a7e3e628a7c42122e93b46c2b8ed09f5f14fc29e8faea02b40542a1853d1ff940567ff853f20110aa6c2a8251229e4054c2e825100a601bca5582a902b20a3406d9331252140568a7985504a2515ca55973b202a05c4b885015a29e0944c2a901525215c46bb79290a8af453cc2f517580da13b48ba514f84a2014c8a7945704a25c449d3868f0c8900a6037816302b200a401b58678096110a8a7c053229d619634e98618a5614a401b585fb0aa0944c2ec053051a1764948514f84a2453ac2dc1ef029d616629f8fc49c2f094470b828cb0af0d647d9585580a6094422b828cb0a713b4c31584f85ae461ac26c0530519612e0098442b0934ae40749824b08f173c10385c6b08b176cc21d6fb1bd561062ed8deab07f0de427e9318b07b016414642bf84960c1415f531581ae4c52c1dc5e90596195ac1cc3bf059a0bf2978d2f125a1530604c94c0b06f14f474f583581a6039c28c58318ba609dc2f9582f8b1a2e1ac15c5e70bd254da778d82b1de216acb23403980720222b7cc06f00a25be2c15c5ad2c8d60a606e84c50aee15e494b86970cb9609e8638e9eb04b043c28c5823859a1a3a8f3d1e7272952262b694890a61608629d853d1cb1606e34a86990c61605626a92ef09a15fae13b8d4091230f1c44897eb14d1602e26192e2afe710cc31c57eb878e285c1df8a350786290c4f8937d9eca22563c7918891230f1c44888952f9a4df4142905b2e054df61e38459112222548d2869726f95fa6b818697234915060c08540a6fb14d4302814726f95f9e16585e904c55f7e2e994a8af97529cbdec4530c955ee635785850ddd45068a083faa43b1a8490e57b396de28240c38b5c8a2f1e843fb839b0d1a145a0d3c20d034d1e7e1e6879f2cdd5dceba392b8aebf1ab4732575d949215f4628548f8d3e523ababc4270a5d5d3e0829220ae6f0f3ca2a45418a820feab96c45303ed1df63be94c4ae47025417d5455a8aa0feab90c2bb2f395c7632f8d5cadf719d49715699830e5a648cd56a7ad4e1d7ab47c6c3072547b6b4791ecad4f457c74f568f879e0f5c50d527781de49da996c3fb0f621ecc3c7883d26595a361e883cf169559f65ae9193169959e660c857f146959be1e693daacaf0864b9a563fae220e22b1dc3cf2151588e5cb8a1304322dca9e7d3cf298957fe329869cabbb0c2c1838f36ab8b06bcb9a55bf825a06a22a2c51d0b1a1512ad9c3d72331563e1eb9108aa7f15eca9f558d8af6448a8d9c57b236555ce56a85871595555e21b8534aa6f04fc0a38036a9eb0564ad9501183da4042a77c6610cf95386275988886b303e41ac54bf83de0552a50c6b12b19526e25f97dea8e7197ca395483847e520aa4cc3c529e9514634b9450a273043c89c54958dea55ca3b1c38f0ec532a626f8ca8a553043c9544de98bca37a27e0c0ef29c123ae29d88ea90ff06bc43f485b87163f0200dc02f003507360e6885aa5fb023497e41ab841206aaa43c4fb2e9d51b61e0975ca8d319846f1545d8d7653baa28c5292e59511e351968ea887198cb3e542b8cc652faa13c6632bfd008e33094a28037006c011542186865772120c6f504815066213988aa82f311c2c38c50a82b) (q (ReplayFast.packedGroup 6 0xe3c8e980a50c961afc459834f0f2e2114b6b86c6916701cc03883350d125192235c923014a11ac4ca891f11ea02944548019004e25fc4598265051a55bc4b48793131e1dcc82648b3814a22a445280e101a201d40398071066225bc13b898b12d222cc4c7496f80e601c471a927106b63bf24aad0151cbd24d62a791a09247248c06f83932d720532496c3372ebd248e06f816f134d246e1e3936491df150c72348e7817601f2459c2971c723cf429f8f3e8f8b038c070807500e2199c33b88ee88d75a3c06fc7c501be0344038806f08d605f40a282428f8b25bc03980710f8a346c88a47c58f8a23e4037807102fa11ac10b8133114a559449147c58f8a01bc038817d042e229448d80731166239c1bf83cb28a91f1648d86ab00de01c44b7817d046a085c235813300ea24d46b2892d0f8a5dda496c07500e23944729853b1ca91f16452821712aa01c4039837f12de01d403787c50a7e14f46828f491fba4a842558fd908ae03dc4969501273d255603a8071265a61647274935914a0f2c8d7491b923601c4037846b02fa04cc10b89ab1236244c45288b32f1624d44ba895492f3182ca8b497580e601c41bf957f0796479c4eb48b3914a038406f835707a20fcc459496f914a0294039807112de0dfc68d83cb12f236144c582170a6204cc47a83fb0f621e3c4ba83549b0b25bc03880731a365c0a4bcc07100de05f24bac2772e2525be052891f114a01c4037896f079605ec0be88f50266085ca85496f814a25fc45283d111651f16459807500e61f141ad89298a7e3d3a459c0711166393c29f8fca923701cc038891b1a3624a4ad496ec92b344c4a9248b380ea01cc03888b29237256448d956892631aec36c491b923618fc07080e30cee034419889591262199c7cb4959914a038406f83f301a20cc41e88f8691df39347d9853f1f7922ce3e28e58914b256445980e101a201cc0378019004e23bc4bc891b0c822294198828d2881246e86a814c91df25bc4ba88b301c20344039807100de22941989575288220ec41c82650f1e419c477891b06fe0f2c9ca48efaade23ba671c505128d25be4b788b301c203441988f9492df03840688019004e18f44528331051a22cc039806f2881258e2e9965092bb51ec34b8566916705344ae88b312c625e407180e100ea01c4671896f0c12199c33b90310a8639ca4b7c6a712ea25bc3328d8492df01d4038896f1ce2150c817496f92ea1b14420870b12b218f4be3896e9b0b256403a80730c6618f44b7865f2c1a160407080df00ea01cc03886e90bc218e435f83f31abf405472e4ce39166258c4bc86a70d8a20e48338d8692c7256407180e100ea01c489089750cee199c4ae90311ce6150c67190489167256407180e100ea01c44ae896312f244846af89750cee14ec29e88b292c725746c286b10d8e20e48338d870b1a258c888932912a605bc26485c89b0f1b0c03a80732a2e513433289750bc24eac31c4d8592b2359607180df222e16826afc95d12b2038c070912112ea19dc333807500e2338c81b853f1ce9338e320899d12dd210e11b96ea8ecb1a6cc30875d85a60ee238dc05f2cbd19c61669349076e1a641a08213231a4c62313c52320bd185e34c86950d3618d4b3697f08bbb193431a446b80de38f2220c6550cb60c74660443588b245ea1d6d0b726a50dce35e906086b30414154d7fd0a6d0a6e2ee912b23d107b62ef82510c05032e0288088818f56e4af2407f94b616345294053812e5392023d639305e2e3a01ccefb0b6a410a014c05304a20aa404480d501ae4e84014829b24ba6172014c06f00a6094415480390112033c06a93a10d7e00a4313861d051a61b4bba971a8053094402982a90072022406a93a10c12042407680d701a6426cba7804f00de385c30b807f30e6011c01480cb018e07b472084351abd07b626f848706ae0d6429f867108da45cc3ef85090b46338c6c384351dc1031e35f860906ae03b40f68e2f1dbe3614779853f0842120c04684ed0ce245d4a318eef2df239ecbc880c70ad907b635f860906ae03b406b80d308820dcc06381ed0a7e60643a187d108d613b4a3f83ac88d7407c241846a83db18247368d651cc60234241914f03e207b472d91911c510dce2e483730a7613ac624899f09060eb4731444186ae168c2d68ce306e739ac8228dcf0a7e13b404683ac8197014c15480890212032c84d8faa81970aa4027909b1b46014c154808901aa4e8412880391c2e011c014909b2e9e032c71683730b6a1102014c0530552094401c808930e6033c01444419c86058c8f08dfc86e7032c154909b06e607c472192e71f310dce02982a9011203549d0806f019e094401c8e170c2e1afcba7986f1c59032e154909b2e9e3b2c02982a904a200e41ab8843019638640b88fe081970aa4029808901da094401c835700fe426c42181ef00d2023427187d30e3637f402982a904a200e404480d52742385cc398171230e0b5c9688fd0808f110402381711fb5011e22082a9009e37043ae8441019601fc02982a9011203549d0806f019e094401c8e170c2e1afc1ab80ed2e9e02340238def1dd60454271870303f607f476a83731dcd011e3ae8441019601a402982a904a200e404480d52742385cc39807f06ae03b40f788431c3238342718047309e1d923aec44100a6) (ReplayFast.packedGroup 6 0x46d2913c0b72055489615d8d54a40b197c9a051e1969e5e6c54d51d3b0162dea8dac84b230a464a8d7d54b18a546865e5945517654646339867501d5461eb958bb32e560f5c5f4517b8ce6507c27c92e29317262c97151759eca2b228b2c57f235123662e986a90d3e23628aac43728713a7632f8e9ca29f44446294a478af6291a898c9a50a61449e98d94aca23b1744a54509f8a0a5e4a830ca370afe309282eca1d0afe2f1282dca2d0afe2fea826ca1d0afa2f0a822ca2d0afa2fe281ac0d5213d40c60d988509c5f0654717502ba22214c429397089fc33f84544502589864b1a80ad6bf28e9404e9e681331f0d3f8613e8a749f7b2df48258b289f4f15eca6c4f9f8af6355a7cecb290af62c9a7c3d577260d3db65be857b16f53cc662d857b18a93bbe1e380b72e113bae165865a9da33b445c1491f878e247a4b7cbfd18c2309c4b78bc69dcf48c417c4ee1afc210ca76ac6970d365fca768c27d165d3b2610596368ecb5d640a282350a6e133c2e7401980321d92299c0190a6539d600c94c080a700640294e7380326192737c01930c139b600c982a9cd700648094e67803254da72fc0193051397600c94f49cb700648da4d1f8032347a1d8c01907611c8e00c87229cab0064a33408580320212729c01922c91f6e00c87da937300644dc40838032020a728c0192fb5393e00c97d4977f00645df4e3f80325f4a71ec0192661167600c859c9c6f0064b224e2f80325e1a4c2c019130938b600c96fc9c530064a364e198032548a70bc0192e810f8600c83e09c230064b854e0d80325ada6fdc0192e3537be00c952a9b9f0064b174dbb803257ea6c3c01928dd361600c92049acb00649c84d4780324dda650c0192725237e00c88de93af006497c4239803208e24e8c019252d273600c92989357006491440eb803203aa01bc019006d269600c905a9343006482e499584320ffa4c7c4e92631262e85b863892ff4b3c2bb4979803202dc98394752a7626140f349758ba251ea4b7c3cd12d31ab4ad1494d84ee174c19b95872a0524ee2f0978090b70394069832d10b5248e15d8656923f02dc17f49138cbe4c4a338c3bf0ce12436225845b0649241e16695c306f123e622c82bc91eb117ca04853486cb00641b2845b27f5230e29180190782066cb6a941b098e170c49e963491775d1c8ea48b791660ebc9a748b389860b9c32c85e1250d1a962b393270d2e1a92454c19b269d2296281859e90d30f040cd83b68f8b2094a7746a589860b9c65085768c7b0064c308e6f006d0c9600c934f03420c922c7c69d09d3006491e44af87fe59aca77446b857613a2233c36723ad053600c8095006e416cb6840e1803260e416683790cb21a64c06808280e3042ca6d406f854a5b1200cc06f00320e44038814c814b04cc732406f81c2474c070979f01c21aac0a6801900de01c4a41838b0266029447a939b123d0cee7988d3705623db2070c0e10299038e14b940481c3006406fc6f5047e2732038c01900e201bc11f817c81a30ac471c4075a5ba4392039c3c127b1019626f8466804f10dca54401981be01d4037846b071e019419d80e30032230c45b88bb0cbe19142578cac8033009c00c80df08d6038c146833b071e0384068807300de0cc4322963081c71f142c780e10676038c33b80d106621a94452807500e21b1c42088450e161ee431e89a52b460ffc33383d3042e1a047688e4c8c7b1f142c786a5114a1b1c42287b910761e3c0328691067601c4037863d121a0ffc10b817702660d5413294ea8f8b037c235833b071e275c4d5863d8676038406883310f89163e032846b114a01cc038863d0f1e1ec42c7463d8c7a21a419d80df08d60e3c4eb88a500e601c419a838911430f2c854486980ca037c235838f0c7a244c1a88133269918f619d846b114a01c4037863d121a22cc434883b108a1ee41ff82170f1e44741a848698d8e1aac4d2463d914a55d442287b900ca11ac03980710b1f0fe41e583890d36449a19dc06508d61afc19d863d28790cee06f846b06760e3c452858f13a2568c35589a08b1f163c06f846b06760e3c4528869122609dc1fc87b110eb204c3c797b5216521a6452858f0676197cbc796c711f1163e06f846b071e230c19d86bf00ea01cc2f0906c867711ac452807300e20f2cbd1834106760f3c450433b80e611ac35f807500e20f2cbd186990c721994032858f0c7a037c1c788691226241c47c865f067521a6039846b00ea01c41e597a3004e006406f80650b1e18f414680e101a20cc41a08335071e22944348277069e3c2c71a8f110f2e14fc422919f135521a61e7894c86771aac926406581be11ac1c780a5114a01d40398071115223d4032827713160cec35f85d90c7219946a383cb2f460d041e7893a8677037c235838f23a6029445488f500ca192c052827713160994452807300e2180ca4286990d22263c1c486a92bd5019606f846b11ea0e3c8e980a506ae0064013892312d2263caba86a910762104409878f102e0d3c8cb868b066a0cec19e893b00ca529c14388750c1a21a430748758cca608a434c0a5131e182c6a386fd87963ca2032c0a5115223d4434807500e601c403780650032009c4c5828d30623cac66e8f011c6e010421089790dfa1cec43a496980ea01cc2f097689247229406f846b11ea)))) (q (q (ReplayFast.packedGroup 6 0x8161028a0aacab5f3cb28d7cd259e5c0ab22d149095558de1df9635868e0b241dc980d117d58ce372962f87821d92afdc235260d57ae15d93e8abcb09dcab755c384ca48aaaccc265026621aaacbc5070045561e48d8071123d56160a481411c7955fe43591a502920504be78e3caad351d470b970494e729cc543827315d5557e2328fdea4cf10c429749038d46240a421c3c3108515163588544a2af030c9334fa78a9e3e9a727c0f91c9d000e07a800288934ef4224406f8bca01ba483c3bf120d35d60478d748a3f1494b55441b8d62106a08ec11d0a3d396e35087009ca3019c8ab429d815a0a721d8c3451cb50e9e1d383b08e8f025472841f983f21d1a9b7c63b26dd16460f98590a4cf0304933554b861661a2315c2b10c550d969de8364aa8b084caaf4e3faff238fa74ac6a32b0d393e26f8e94802f024c00b474b8e96393a71bd6331c6d3b563498ed4aa7b14b434e55378a32134aa98c57b0afe2972a95ca250afa2f62a91ca3f0afa30e2a88c9f70afa2c42582c9f50afe2c12a85cd850765540e635857f14a9540637282f8a49f14742c6924ea3631bd48d854ff97be15fc51254f584164632a72c45109b1538634d8695283a606a930c53124c2399a9bbd53d26ed536e0cb8036833f067ca6d85770d365bdaa6dc19f0af1536635695848e0b1c142c294fea9835eccb3e49a1acaa2682a45c26f157d00663618018a8ff0974b04546fa65e4442a36c4cf0a5d519e35386ec9993060404e8cc8a8cb39bc0ce8578825704ac1c1546387160e02a2bc05900ba07a2a1ece1903d150ee2ec943b084e5822a0bc44f282d50b67378572a83f269494c437786c60ddc0bd54178bb2117c97554058a06171aa01cb63079e2dc26e9cdd31d6e06c477a4621a74e18829ecc4572bd14ade37292b687cb0e2c1f2815b06fd486e105921aa757116495653a58bbe399a9d0c31306e9090e06b80e704854e6e1e79544889344442248952a72710a47335391ae4a2b5a9c7c3c52b314ddeacb8c76a6db05841bf426184c219629b2c17902fa4d360289530a66306cc75b532f8a465e62996d5c915194be6291869ca5e305dc1b4817ea5db48f401b52eb934a2efa90fd21f07014b9e1f383e901d54b762139606a5a34b3c298852f0896399a967c525134a399c22d85368bc717942f152a18b3e08342bc4a2d945a08645fd45e38d2e178c94cce670a614a5e2929756a50f0be4c1e82fca47b522c29850df8d4e15ec2c290dea46313cc2195229824206a28f0c58d223546be1a083dd2a2255b28d0c51d0afa5a628bac57d30a911262248e66a2c722548cb515b842e05fa7dec2a52ed13db62f08bbe964f4ccc0a0803688230f940754293877e0a4a102c57f16f9006610294ad082200640c78b2722c64d042bf8c951f792c9e9a08b272096456c8128f6c964f456c7de857b204a2c9a8b1ca0b209627ea8adc23b0dea1a9c67185ce9da3131c1bc4205840a467c41d8411031e006434f865f101a21043858ed122b6293464a857f18b5456e0c691278cca5f1a768c8410e16199cbe34205831e006464a83bd04660514bfb88ad03c607a4624819701620814a8b4e9da4723162208cbc7031e00648cf883b0f1e2dfc2089671165510465bf919f10761e3c5e38337069e09943538e65026625dc5258bc7059a1dfca06804f290631642bf93dd224e102420884132eda48324bbc2cd123d0816332898e80333a7400c8ed1233e20ec3c7865f242a28dc5b593cd27ba04cc2be9111184500668ad8e9d031e467c00c883b0fee48546118b6b20962c6410283cb07820b3448383b7096a06049ad8c208033066c1e0919f00322dac8258b19040a0f2c16683b6840b467c41c906707de4e54332818d1851006641c90670336006c1e094c50b024cbc34d96ad12ee081449e8018a2b73a74768d215184d3a765e3818f169e467c825884115fe1c2cbe386650cce06345e4422387ae5e0c2c281870a2e21720e2c1c504460722624d4170b0a1634624433f878e0c1605b81e4831f063c6308bcb18021a8432f8e9d149e46d462b9109109615fc62e8305179630ac884878d067e35340dd835117053a760c78c610cbe2f2c74e8b8318023b4462b91090f1a45d2884c3d720ce4614884858127493b4660086a107ae1acc36b8c5d0dea1d9274ec18f1d3a264462b4e9d831e30ac5c18c0118c22f2c1eb86b3028a313c2c686ef2d0a219476887b91f0d1b5e2c286d69a9b45a43cf8581271d25a62c29168860b148ca4a9489269d063e18289691a9a3a741eb94930b02467c41d87a127b60604992878f067e1a7c32f818f268226fc0da835116f53a764b48d4d169e3a74a8e873d209935365e38b7f07ae456ca49818122c646ba4b4cbfd174a2d7c35683371d3a3994822873d82664442182c1ad060a1cf44b491e1031f0f5c19f86ad233e4f24a49883b107219bc2c087a10f324fa48c9835f06ba06040fc811b0496063a4b7d72124f125a61e28bc716fe0f5c8ad951d030204cc11981e28e7b2ff45af865f1a990c160d6918712de467c41d88390f421e644b4873d0d5a0cfc9ed839906be0d740c0830503ea046c12594930b02063e992949327b6197c9a0855f16f6412c0c7473da33e20ec3d08b4f2342412ca8e9717042e2bfc09981810e7925a68c38ba512d22fa28dac1870afa) (q (ReplayFast.packedGroup 6 0x1b842f784371a7a135c29a83bd00ae38fa584d19f1072419cbdf904b289a2c2246cd239233e20ec350865f101a1e3c46c85e1192a629c2be98ad28ca62bc9e6904b02665442c57d8a916c162b6c55904b31522c0ac55cb533153148cb8358a7b1525194c535707a8f6159c3329706b14f27dc8258a06a8cb467c41d87a127924fa4491c665124523668cf883b0d42197c40686f50f421e3c64a98a70afa2364a3293cd209604cc0da91932a234444a885465a33e20e4a328b9322122d9aa32d19f1072419c420870b28c923668cf883920ce5efc8258b0911b22beabdfcb5316b2513429197beb14f62a42f598ab2096629ac55ca1529a6281ac54c9f520962812c53c9f513e628048c158a5859a063433a97b2b147161c52858a1896a4fd2c4fc58d2d2e06bc8b4589d868e45da20dd0670f32106ac4dc83b108a1e3c3d087b92b8962664329524b12f19a430744498a46508422456c185765b02c4ac69f101a1ec2c49c73d2a396246ab18f28a1ef43dc1e79224b11f396c8aa948ea407199c90153a985765bfa72dc69f1cb61a1c9d4576986824be2b6bc66513155196b05944d0a0a16042e348c391864c9a8bbc5e922ed50f622c96d6929b00744a64979878e25e2959c5e525654f962f39768a6e71ac49b9411d80d204729e5d3cb2879489e1e39226829b015c0a6494d81b2519245bc6a3129918f69f2863c8d4b22dc352516b83ea45aac22c0e930890d660b68358afd7197cbf554018d62500272fc0d71cbd3bc62c08ef0874f025c1d3474782021d1a9d0d3a10711623613b9182b11362148d84a97866e0ce454b5499a81a1dfca4c8095016238bc1f0983f0d3213a40cb93489c5f0b34483920d052613f471757dbafb646a2aced19f2b3a20eac43c689104a1e3cb085885a11a620e0b88536b1034ef42918bbea85b199449d4e179c2e50b2715ce2b0b9d4e9634e93a50a6161fe1528388ab0b1a5cac28534b0f74c24ab693a730f561f600e81492e1161eea87837eb0f3432431c587785924baa959c34325650a8e15196eab0eb4f24c38c46b27d1437e28390deac7b1604a4a5277b0e2154cb1e497f898651ec1bc8deb0a06039c4bf4853877e0b344294831906249dac39c857230e11945d75871970e15445be420382fe05ec101815eb0df5ff40828178b0a3130ca3d8deb30a213dcc0a57bda94e07dc36197bcaafb0a94959957d17e6056c99e586d94b2302c1118bd4b0d308b4c048211231d61961658852a7a713a406793d2b0c3618434e57e38132025406780db2fc5275e706981b13ae173ac30c26313494b4e0b992d2a84b21b4a128658a4b7496c679498b8bc2262ac2ec4bd01d56166330924cb0a760340d2584f889a181ac1ec4b5250560c634f93b8b05f198432f8a7cb05709ccaac49dd93ba15fc53d57cb8d2e1952b35d7cb03ed12a68a484a885570aacb8581ecaa6354c4b354b418cbe2d02c14c0d50a315cc62838d3ea8f319849dc4d39ae6234e4a3c581b9c1a1352c03c2cd2fa95fe6534857f19094cd62e89334afe71aac3548c70afb71a1caac566f8a0637aab22d64509a1415eb3797db20ad2d063308b40afe3198432f8b1e9773601c5dc57e18cc61b5ab4ad695186d5f6e15d81811aa55f561dc820b117d5f4e226803692bb1604332895caf6b178432b907b0c615ece1d983f304170ecc10583b8af571bdc11c81e4a49721b49258654af47149c0d442af81d20ababcfc0b5006d5e46330865f168d5ac629886932d6137366e68c9caedb080c9444ba78bd22e9ab8fd71f2f225db2b8fcff51a1e122c7fc54f9ae3e53e2bc8c49109063442aa9d55309ad2e9e2748ba7013251aabc3d3e51cde15d2bc0c19b0a52131c2bc554181d25502860c5e7106e5da25d3c4e90c9e036c860485790ae0f5c5d38beaaef3345c7ff8489200d0b5632d82d50ca955663509558aeef11dca12886d01d20982bb6cd15090a3ff29b6c61d0cad10569b68414a183179ca3590c10ced5da6260865aaebf5df42744efb8b6a3beab2ed65d0ae95d662609282aa6f025404d80cf01ba54dababd3b709d15c4e8ff98249b9b5c4c6e65755862650722dfc5bf2ef15d46436942526a534e624784891f49348669c8d21092212346994d219a42124c80e574180322b22b8dc5871585408e05685189a73408c81f848f1a715c4e24984891b815c2e8eb8d270d1d5bb6b768ce0adaf14bcbe789a492631bcc49856c58b2e5b5a468c8d12d895bf685b96070cb95be60108478addb3d242448f4cadd7072c32b56d798923faa16ac31d05a951ae32b8659013613a278ecf3f28d63c4278dcf1b09123c72b6ac5ff0961520677f8d8f05b23cdaa3cccf1090233ca416c507105916fe2df94789c5713d42e549a18d2e1a4c4d044b19c5612c4a408d06ada334347f484891fbd5b16b628fd4896312c42408d02905b20b434156c78136134ab62cd09090a3f6ab5bc14926b11fce3f986c6a447488c2e456ad847224f2afdc1452bf5298e531857d18f15aae4f6857d15a95a669b18e55177d5716baa95c523355a3e13282e29447288c2be8bd69cb71b1c41e8e5aa1eb026404a90f4acfb21ac22c97cd050a14cab38c04f19c159b61329182846308c4986566b98ee15f4530540baa26114ca0585110e2e452438384aaacbf1b0c3255635828a0efcba896351ccd) (ReplayFast.packedGroup 6 0x57e49af564988aa5adaafcd34f03322e9aaf1c4c12a75561e350865f0d6955eeb698e1108b6052429b53e3a7c653baa7dc3c50466050aa49c3411e51408e282957a84c34fec130902321c539e62c38e788d6b1ad43339492850301641405415a16e505426b54e98bc24304b045181a3025f7a220c4c30881524e2c39652a91b50c4297535f8ace51ec173934f262a083473a4f2f8d424d7cbd38b489d7f3afc79754658a4659729f8c56709862c829afc6a126be5e9c5d053df920a15ec48053dd8986438c9fd82d5003e0a0253bca7b0a9e29da520c27d14814e1e26182d494831a84520535f8cc657e29abc4c321c6142c6f58697269e159c106862894e717ac53952cfa322195a930c04f2442042426c5247b0de05ea842c2c92c0908ae106822a895312a426844d3a10a134a902c0b130f93d8e1178f628463051411851f981d20c8cc3c42eda7ca112c26082ed09ad44bebbd97d101d5447604c97229ebb0f04ae7895d089613042684ec9816653a272bc0b3291938be165891e9c0f0b4cbd94ba3a322018a5a5c19707712c86b378654961b130401b4b09816e0f1cac3891f12364c1c0f282c705964ae4090833109aa504c26c48a9832e51aa053c027015a06b436185eb072622a416b83c7016e0514b3981e722c2193472b8db11c0e4e1c08a91f9014d22a62f580ad0d860e4c01396730c9a0cac7ca419f878222a434b819e906334344188db08c7b5ba431e4afd8cca195a57dc513223d290638095e32ab1098607484bd0bba0982515c1972dc1229616996ea8bbb12f427b84d0815b009cbeb8027046602b437a802728361d92056c027078a050cbfb80ad0bba257429296b28bbb009c1e286c30bd6430445281e9148217845158451099a4b8c32d960720f62bec34985dc95f71784b4484409483009c1e288a503c607a48cf883b10261b0c3608a2b086e133488e84411bd6039cbb34a2b8a6e22960a2802687eb26942c740ad804e5fdc1e281452ce64e3c0a181e31d9202b451583f5032e5d5c45243f5804e0f140a28ec903c64e3c1fa97670a6a1334b7d4a2b804e0f140a281e3232a050cb398a2b032e0f7cbab96ea9457009c1e2814503c64654764938f07ea5d9c1918535099a1962502ca051cd5286e7179838943350a432b82d3006d22968c888a48287050cb4948a58cae1954168985c833f130ca3d9327033e2292502c03529f527e68cd92472e2d25769ab8e2890fb130ca3743658cc660aa0d0c1a1028e0a041b247998a464ef41de91170ace4d3c847890d0342428c08183648ef744bc4ae88588e8f40043058f5c86bf4b3c93042bfa0ae51ec3d486653131060e28f85230e9a0c9208ec3c90dcd009e013811d03060afc35680270d8e412c42287b9230624b413281330abe0d7c32f93dd0afa06ec9f891111639157e1df82cd281a1dfc9f28095016a373c71b95410e8d0d7e82586ad0d8e21143dc96c313f10afe35686c7108a1ee415f86ad0d8e21143dc883920ce197c9a0857d2d862dbc261852326525c1c2c085e1289a2dd215fd6c31411060e013811d0306412c15f835f0d42467c41d8845107a1e3c3dc855f0ef6197c38081bb07fd1dee1a883353121157e902857d160662b426185230ae617842c08b0886bf2bf435286a70cbe4f7c5db42bf804e412c50d89f510fa197c166919f2bde4f9442282650f7262ca0c1c6a10d4e2814363865f107220f438090670afa62ac2f097be823b009c57d82d71696157c356892d0d8e21143dc8a19023a2c849f8411d8d5a1b1c41d88390f3224b4099918304da09fc3508a2b0f42530c19b86ad07ae51949f491932c920d7c2e882bf030620cc08e877a9457197cc47857d22222fb250cc0270d5a1b1c42287b923da5b0c35686c71072419c51594c11481157e5a5935f161a629c2af8a193136467a50ccba90cbe1a9c9ef455fb14e1e8401391ed143228845d194932e2e197c2af9894b14f204c2918d3d2e0e10dc88e4ba3961a009c8f683f8961b009c3508ba31436467ca8e865f1076211409989bf0f1e1e843dc9111314d2bee01386a70d8e20ec41c88450f1e1e8483387b91696412cba58afb2d862c32590c1bb24092c365868b2129831784a324afb93ea2bf4ae28afa9697009c35386c7108a1ee441d87a110722d2cc5a96c3298162d6b61910916b92d2e5a691c1169562ce3bf9891016a373ac58d52512ba5312c53d8a7176d62be16697b2b14f2ea4ae28a20a6af0b4c71b490d8a4624348714b058bc21a9458284c329365bec97182e7059600dc4a691911bde4d5ab55c2d32fa9571e15d839eaa9b572c350880ca7eb0b140754b05816a11549fd4a238cca0632438d54d10e24fd2352c4c306f2241c34b86a493db0b34794983f262e0f8246cca230afe629a013c8d9233e20ec3c7802713da4814ae595e5144f5aac2bf95c693ff289c2bd857d13fd289e59c857f13f927b601388d9233e2104385883b0f421e3c3508b050cbe2034ae597d91c7e289c23882bb059a28c48cd9303036a27b4c53c57b144138fe32f9666944f298c2bf8a26960b4814582904b2b95009e8cf883920ce20ec40986a7098638fc29193292e0e16042e886ef2a2e0f2c3328293004e34f271fce3f2a231784c544e3f8986467c41c90671076204c35398510d2e17442f385e90ace160437783cb240a))) (q (ReplayFast.packedGroup 6 0x1e4c3c687970f0e1c2c83382e50d661bb437586e30cfe0f640ff84e10b4e03cc84a484f9782213c31d8c4f1cee20ec3c7922b04ca55bc5bc484f978217643d586030c025d8c1328b792306313c35d964f28751eae3d58c4f16f2213c5928ba32096312a5d1cb79109e2c9434782bb17461afc4c58abf052209bc82797270ee21e125d1cb79109e2c945e08ba310761e3cafe8abe97471eac6278e771781213e3d58c4f2f3a063415d8bf7109e2f0473b883b0f424fa2427c7ab189e213c0c68bf730762de45d18265277d2e8e4c1941703ed213e10187ab96f20eb46258abf04ee1eac592818d17ee458c3a98c208f572afc5bc83ad18965c84394c277209e1e1487888152c221a2c8594727af3a19768eb898a875b0eb4a844203989e312c00c864d233e210438597c70cca199c62685e10d7e18bc85b92e28023269c291865d0b2e149c3949761002263c410b85250d361a5c34987ab244e090c81a84332a1a5bd45d1820302d205cc3939377177a5de4c7b47278486543442782d71b9a099417d91d70e4e51726e6c2432a1a213c2cb8dcd008e312432f86151aae10dc6a08a309b9b40d4b7a8f132e9e3734bbc8e0b1a2e36dc8188eaa9b9b461c8f68bb910ae15346ef93311b992e8e1c782308f57148c32e85970e52004414487ab07da5fec5d18fe1230e31247924ba38cba63c4815810d2a1a60d45d157fb87da0cac2cb9377177a3e82815c7ab04060044144865d0e5263c4292869b0d2e1a4c81586e50daa4b4426a84bd2ff540ae0b9869b0d2640ac121843307461b4c37347ab80220a2439498f10d361a5c1c7957d25a11ca632e801131e2148c394838f23c60d64118853731f2149c34b845b0f562862c7cc32b0b2e31247c947298e5263c4703c5270d2e14dc22d8a188e5363c4008869b25a2381c37283bf0e52585a703c6751c0d63de5e39169184d45de35086a316fd1eae292847f2c0e1a6c968847f0cea19cc8dc950d30720e8c394c2890c3a45da101c52706b2080a32ec52331e214dcc7b908b0d261bc483186970f5613eca02872923ae1972c7bc22d281e1324b7d8e0cb1eb197c5de587f8d361a4cc3f57fbaff6187412c8656aff75174bfd8262b1e73354785848b1e210046c7885250d261a5c982863b2c12149c34d85370022441ac78c09b01321a5c32d41db83b60f22c77c105213157163dc87970f525712c76c3bf059a4a7abb8d77116d563ae1428283006d5dbe2c3929aa7431a4434c93a12edd0eee6e783ba950f39247d6412d8d3a095c09689b886fb2af41e78ab286eb0c841ba837d0c3a0d8c30b4a7394e62a1c5b9826f163d63a617f83010622207ab49c6e5065646ec6c282fe9fc35a4c7f058e7812a026c26a58e5a6663db2c28c7f90ee20aca95fcc8117ba0a5c56d45bf9a424afc2df55558a9e55528c0d18128995bde4bf98508b435bdc2d058e38cc2248ea3c892320e963869a4869906f1637e14182ed1cce59f29d4c68b27523552c6ec8651a91611694198452711328e351826f194557ce83395f2a27f0ac468292d51f152c9e05b913f0a4659f4be68b26b1b70efc2ed9823059a539c9f28e371b9e0c8cc5758d984ca4f1a770cee12191635e3518ca2b1ab0514b19823503d1634e41d88390fee419c43846218c364e32151d3a705461882130c4c3057a067ca9d8260b1a35d348cb5643a3ae590ac67c4dd214160863dd9460b02309d43e3854309d660441274faf9f7239267d78e490a76390a068d25b0a7e38d40688cb092ab60844aa58cd858e0bfac65c53f10ad47de07491f6b19349747ed58c789ee19dac62c52d09551ca62818728b18753c4c2a8c1cb1831604b4458bfb17262dc297407185fe01c4180573ba74e5cec1d958a38b0a628ac5ec285317711740fb46078c820eaa22fc28508be181ac5cc5df05061812c5bc69729ce2692c5ac6a72246141c3708682a1bb5344b01854f0cf24372c56c58121c104ae095869cb157051491dc4590a6d34e691d8d38917f189c45f8530b14f452490c912d09a1626635e96b2b12315f488b8c7eb11f09940fb560bac16169ca26587d8cc22be2c3dc5db2dd55f7626197dcb0ef61dc2ef9784b0f30164ac95877aeea399c21a5601896a4142ad7c5232b5e5802c37c2d91ee961762ed947ab057198433393b8a74b19043b1488f8b0e223a227c52312a648f42278dfb2749223e2db888f289960561288620b00f148c2ed92f9293623d46fd536d8bc241ec9b657bf8b0a314a768c44d08ba37ea2f3c5e71da2601abd3c6451e295c8e1959722aef709dc57257238c9a3c52ab5c2cd1e520ff41e588652331207619c86b10afe061c28e937f2e3219943fc87ff103a1ea42e8956aa0e341c4bb356e195be15fc4f856cfb0f61afc8d756b7a22e5742b59c6f10db15a4e13b827315d9491e48f891b086e0c4495c947484630dcc35e86db0c8e178c9c986e5117a14c429b869b0a4e1494923815b2d26007c152838123f20fc4c3b929f04620cc49f956938a4e1a6c4d287db00b6015418082ff00e205faae4c5eb018e15ec2bf932d1322280253fca7f15ed4e4e2f1852312a6444498f94212b524e4cbcc532da65a57241398af099931e4c3c68787230a0b9466497169e5f17acbc884371e5d5a26b6786eeacdf05042c7471b82921c6c29a565d81ae12f42869814abf3) (q (ReplayFast.packedGroup 6 0x2e8453595c510ca0e64204c89523350e660998c752d1216348888c8083bf0f3c05b91c10f621e3c3d0919b2a425c5a0e2c1c50732307c0ef83a787863ca41668293120e4f941db84fd21260e9a1efcdef1cae55a20efc399183e07141ef81df19120b34c3d41df8732307c1ef8ba1038a276c2f582cd2ef65bac34b85d10d321a442f490d103be199432c84092932065c4dc8a050a69102632f81c5078629ac6ef955883bf17440ef8be70d660f2c5d086ed10ba204c8598ae48733102453581c507320f0c0ef8be70bb625fc64082231b9910260e2839903be2f9c1eb8eb90dae318c643850713b631d42a6840928011b5e9ec839888132c9c2bd8c808733322432f839919021a840e281df17ce190c91c8c868733071464486a103be2f9c91c8c870cbe0e642048a6a8733071429192390731190e35983d70dad10262bf82231096442464043538cc2270a0e2c1c5081229ac64381df17ce190c6448ba1066e5b2c3508b490cc215fc797870121e20d4c0999359134e31d4640973118c5190e22c8b49038a10245358c870afe176c0fb826531c61a8c5d0441d95ca198464482732ab21744c7141c5992a307c6648c892d96077c5f38ba1066e1024535841d1902061c32195d50389190e37a8a6b0266269c11f85cf292a14dc26794890c8637946be41c58afa0d4c3c687950fea1d5c2b481c9038a12d404e84d69993325460f841d190210245358c750afa40ac5d049c3abfa09bc3c9878705c9107664a887d08133ae45a484090cc22e843518c87078a077c5f389db0d6610744258c1f20ce067c64097830b0a0f2cb298665285253ec4ae441da6e631d2204cc870af632042918399a66657e20efc371183e0e645d0823315ca077c4e183cb08122d2419f81810ed6099448d4409867209bcb0886611991077e20e838b081240c418b83130622077c32b503187324e3c080815d235a247c196441d87320e2c11983c5083a40c4b398c8718c6192c2838fe921025c4a818c39906e21d92705c5830af621349bd87fd042e5aa26a9d71d15c90e661cc83c31742382c6448a6b06e2307c32f8ddf2ef64f1a1ccc371183e2e8419c8e0b191229ac5a496cb0cc6465c3c691851aa60aec83d94f3073206040c383cb19024d3c349869b28c5354e1b88c1f206232043f08d5305ce130c0c092d90d321a4432c876b079658fa818c371183e29ac2be93c69c1729ac1b88c1f1742382c1e18ddf18ea40ae22c8a6b03ee0af41328c81232e061c28e878d29e61fd4792c2bb307a15a2705c37116922b945358c1f13b62e8413797250f1a461470582bb274e53cc93c8181030e320415e934f1da21a4c1e594629c172b945a48ba12e4a1e343fa85db25060b9c25a8c810afa061caea85689c0f09bc8274ddf8afe37368478c869abf03d48a34bb19762029c5de4d2ba5264642677c3d115352ed65da81ff186503460688f1c92ab25546af4c4f8b0e550ca5049638d52258caba4c47a2ca28525f9c55d0b2d07e62b081f8961b08dc0754371988e0ef498482d306825cec1ee94df188e4c2416983412fea55b41ee8127189e1a4c348837127e25b3c5f994fb1619313e62383bd26120b4c1a0973b2b49312e6258d2a964b62ec5924bf387ba0ef498482d30682311cb9d838b03be2fccbd68b211bd615cc8ff89c32d9d311e98483dd0d7e311c1c591af138605749c74c4d82922692610d5d91841312e6108cef2bb22be2623c5e10d7e5da2610cae319de2d1a5fbc6c3309d2f0670385309747084c6a34b798d76587a592ce3d23d238a255fc66507dd29168eb868e930743fc8cd49818bb6539c1df86a5059a4c641bc97591c6e373c8e7934913da6034c52905f1ed925f635d8646926714742c692bc91431b64b0f92b690a7161c0de463d8bb6214c0fb45478bb218ec35d9609297a03a419090c92a11117e2a38d488407199c63141bd837a2de20ffc297234657f20dec1bd1842117cb45845f037a30841018c4b03fe313462795190b022284592864b2ec64ab4a53923900c218f462448a183fe3134333965930b1117e52281ff189a199c1018c4b0d46117c59294790afa311c3e2c45912a5117e0ff8c4d037a30841018c4b13061f1437986f5189e192c22f95192ec626942c0856718911f160de90cd184106f60ff8c4d0cce07fc62688a1126644045e087c517ee0d043518f29164a1984a7784af28f220943c1904f05ca0aec0de83b307822912499c1ff2cb2584c1e88bc107961f145fb948b29262c923e2c1ff2cb20f3c3e286ed10ca1ee48e047c583fe199c626420384062fdc19c81ff189a0ccc55f4203840630840ff8c4d157e09dc85487d92b3e0f2c592949317811eae1e5949284072afc13b85eb03fe313410189330c8e0a5c1d58bc083ff07fc610897d0ea61f120ffc1ff18961eac5fb8b7926fa2afa3d5c98117821eac3329525240e21924c0c981079607fc625865f0f561994395498186823ca43e2497d83fe080a427c6630cf91f165928b7903fe312c33187ab0cca356433fc8250cf90f666ac87c483ff07fc35f85d90f5619944c18b792f1a187431d8621157e313c1ec8b2529ce467c836883b07961e3ca498bf7232e09943028ed1089a0e241c097e7245a00da1ecc66130b2621c33e41ff8f5619944c0897d1782213c5928661157e2de4351826f2bfa) (ReplayFast.packedGroup 6 0x1f7c38987ed1ea610042ad8eff0d8617fc228864c83eb03dc7a7848709be0dec08d41139e923d3c2439057037a12947a940079e9e109c0038ce10932058c71d855902263d344c481bc8227001c6708427210d001e0038e271e99001e0038d8f022605467a784931f821c643f187150ec203bc0a2811b0b46142427084dd1ea23d2ca63809b1d063ce48088e2d1d81001e7a784cf099a3d347a584dd02a2338407b849317421f7c3ee87130faa01f400384b682a3017c01d84990111044e2138f4f0076044c08f81211c763a0c0fa89b71b1e32bc2ac81510e861f8c5d097fd19c12e862678f4d1e9e046c2d180f70926028a4dbc427195e047c71d81211d0607d4092812302263d3c08d85a30ab205448af90c50ebe1c548088ec102da33847e0849313333d347a984f321851eb608d85a32f4a47ac8504599a11a3382051c4cd0146142221ec49924f90ec67e080ef255d070618180ea810333840408fc11f2a603c8bf8d8e8197032c670411b8266046c7a68f4f0b320ec47a487ad1c7626244cc8ce101ee10f421389b7028a05f45be8a49042e15642aa87eb0fde09d438a8e9f1f82100487981c08ab314f42ac49b787623d2421e842702363d347a785990b56156693d8f50887b2664670811b1e9a3d3c2cc83b11e923d1c4a985592f4a1c643f198cf087926662cc803b0195262601d848d09263d1c670805f01111eb67a7811b1e9a1eb4249816319c11eb67a7811b1e9a16641d88f4913123d442d58145216e1eb24c4d27d12a6433a3d6cf4b1ea24ca4628950f13310ec67a7811b1e9a121c2cc81bd0a7614fc7a88e3b028e04fc0a2816104224a3476085b51312165c4a9852307625a6462d859f0a0626da2cccf4f02363d347a984511e8e254c3d68f490956415c2cc47ad893e3384bd287190fc61564c678f4b2292186c7aa84e32141166622889531e8e3d4c23f8f4f02363d342cc8f49093e3384bd287150fde15642aa459988a23d1c23f8f4f02363d342308ca909561f343f785550b6a395a2acc5b50b563b0486b8f50887b42dc7a5437f8a7606f208dc11b1e925b4ca2d8f5282375b4c7a78f591d822e847a38953090610845558f2f1ea2142c2cc81eb04260834108837f1d0638ec08d853f02a21cec3a187bf0f5a10f4053855897433d647608f4f09923d2c212909302c633842458aab17423d42836c48b20d9424e7ac8f5302fa422696a8f389eb33d3c7ac84cf0992363c7a5816d02c2338471d848b0a7e41b69098fc09eb33d3c7a38953211607340b08f511d0638ec29e982711d53cbe9398f49090606f429f853b1c763d4410890889da314fc0de4e739c4e3d2272bc16d1d8119ae3358f549c5b138c2708f551c5a3d426b2d1b72995000e29f8002807700ec7ac4caf892e3d4a01dc0cf01ae3b4406a803b1d82359479c40a389ba3d2a01dce7319c200ec7a78ed11e5e395c7a685b523e21c4438c871d0fc63cbc72b8f4d01da034c65a80a30a1237d426e8caea0af14fc0b18e3a9da33b447a88e571e9a16bc760810b1e7140d63898fc0a057633c3ee87d530d53b467ac8f511da2395c7a684e11e5e03b493f902aa0631f8c284502b9e5e3f027accd8f02023ce2797ce571e9a035c23f8f4f091a121c7a3925d1e9132be6578f4a9da33384739c1071e71395e0878f389c5f18847a941318922122c7a38f5302623d22657c1ad03623a0c0908cae9c17531c74141ed83da593a6f2c6a12641377e3c196c10cad373633283ac9aa70f3488590569993130ca3d8b211bd615dc27b93ff0dcd322664494a695cb18ec5724c8989866112643d3ed2965193e34c86910bd2193c3ed891e935702dc9fd8199098651ecc1d86590d2e1a6434882c7269e26ac3ed83009903079c15d952e98eb467c1e787088b6316cc2d88f5898c70f342a04199833214ac9a74c458d7a5bca60fc2772b3d2f9e2f885ef04ca491a5d0c2110c51117615e85db05ce0b2c99c845d1cdd2d261448b2786563c52572c6bd1ece544c2ec845d1da21a7473981ed28a129ae13786e1104a20bc3c1878f0f720b94b08835507fe0cf47614a058f622094b5249db8d761b524e1c4bd246a4d4a4d5d705135615ca226c795028211342ed94e72f9e63ac7178036889b1134af14795af9e59f22fac1f10fa50c162ed97850bb6539cbe783c70bea4c1c18281210f2a247c0fb82cb2fa51e56be785ff2bc663aa2fac40d046e089c48d93f30bfe0b1ca9d8e5328e90e66b6c8980838b0e640e289db2ca11076c5b9702873307143ca8a6b0732307c3528c810afa32246a98ba0838b1e54535841d0afa320429186e1169207146228ba113863224b6585f50f0a1eccac149c38f2a29ac20e857d0f8a32024dcc4e927e110760e28c450f2a29ac5a489b907fe08646438ba10d46276c968841d0bbe5e14a05864a93732d245d086a327c21ec24bfd253290e196244ac54d1c151e561cc8c1f0782071462289db0f2a0f2c1e88be706820ecc169957a8f2b071462283f90f5e419c1cc8c1f0f2a320463a858d2d111e56c6093268ce3066c33893268a831504099926f2335150605b83c7260e079c10b85408daf466cacc919687330e645d045178a465f7227ec585030e145a1ccc1c5188a0f3c1fc91630f621e3c3d0919b24f204cc15d82650732247cb65886b19110e660e28c45079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d6033836e82db05847a38f4f1ea211fc0fa8ce1091605b20fac0a31b1e055c0038df501e205847a380531e8a0c3c0f88f51001e3d2c04988851e9201b43928f530e3a459c24c92e4814705847a38f51014605ec0fa40a380a63d1418781f1001e3d2c04980071bea028c6708067007a03d41b7d13723e1028e0b08f4700a63d141878f4f1ea210f47a4806d014607d62678f4c8147003c7a5809301f216d40519280834f003c7a58423000e37d4025843f0f7a1f0c3dd8737097204ec2ae81ad035e543c7414161800e5a82050c067092203d489b81f480a7085c003817f000e37d47a8803b00a63d5469189d11b1e025c76181171d05014e0038df501423d1c0258f51042600ec02984f51a8e3cdc10b83091e72273404b80951d0607846c08d8f10ce4562050c0530b32014c7a780a1091639ca050c0f5000e37d401e805323e21c4438e84cf1b1e06e405082d71e720c5496640539e9e003c7a580071bea3d340ab80f90b6a363c0298ce1007a40ac24991f11e8e1c64051c7e30145014e0ab8d8f1e9e3d347a880071bea069c7a481611e8e014c43741619ea612940ab8160834f00ec04a821309fe03ac18a8f3882f73d3c23f848d090e3d1c0b6d27d1e9105860278d8e82af001c6fa81b9076104be3ea8bf328c1049695085968247093c2a187430fa24a3a077c01d06924d2405c40538f821f7c727400f801e363c00395de801f001c6fa809d0086003c76080f1037204947a880531d0603bc71d92550b4650d2077c56f06de21e2029c00f1d8204947a880071bea06e41d881510422058439a816c801f3d3c0038df500a63384077800f1d0606cc39981230761003e02984b50bea3d442b7908b096a014c2fa8f510ade33847a7812f1e92122c27d80ef1e9a0ec40d688792162003c71d412f896a014c2fa8f5119c2001c0ab8e83025e0ec40d6887902f5055e0038df50366055c1cb4053834e10bc84381a7074a13e404e8f4f000e37d47a683b103663a0c0b38e3b216e014c7a8856f0e2e42c2029c0f309c214f402943a5807660ca0d3cf4f1e920e947a384c91e9a121c0d343a59e923d3c23781671c76001c6fa8483074a069c26fd0a51ea111be003847f0ad6069a1d2c8fd218e23aa0d3cf491e9e001c6fa8f4d076203cc0d681b31d06059c71d800f08de3d442d5871e801f14fc26f803b0b461c7c7a8856f0e46170c0d38303001e07ec37383a51e891c7e26f98112411049625a85f5000e37d47a780f103e606e42d683b1043e13243af8f4722e623ac09245f599c203bc7a78f4b000e37d4670803d0bea3d3424985ab09c2189693f807c8beb001c2b5c4c90a6d15660038df5007a13c42798f4b1e92122c29d84a3a42601f21d8cf390ab20ec425182d70ad611fcb76842723fe43222b5c559072e33822acc3b10ab200ec9218f528ab33d4c2ac90890761156624c84a399c23d3442884931e9d126616b809d00763ce49c5948087633d347a383b1091a3d3a1d8cf4d1e8e001c6fa94cb0e3e1cd4079937900261c821cbc0071bea0dee02183b080a702340038df5007604540fe87cb2e7e0c0c39d80530e3a32d4760436fb05a06aa0e6c0071bea04540dc80430e7245720b6c0071bea06bc08b93790245058601d8e5309e2001c6fa8749247e3ce46c28315072d054610b800702f104969b58f48824713247a3411f91d659949bc411b8a763d3a065c0071bea0844103820d1c763b0474181af1a89020604984dd2129001e08d8007023e3d240408e3b0196254c0b085c9042241aa065c11f1e9213cc06590c9023e3d2400392668197047c7a4808789363d4a040c11f1e92001c7a38f4f028a046c0438033024604940908e8301960544670804102da3d340e680810e1e09d474f85110ab10736279849b218505b60a88ce1010e047c7a480071e8e1eb427186251ea90546043811f1e9205441b7811f1e92046c0b685c909fe4a2a0a8c0870066047c8438f48819704940918033023e3d240038f471e9e11fc2468998810f001c7a38f4f0076021c23f84910195021e0a5811f1e92001c08d8151039a338429786930d36021c2e484ff08660dbe24f8f52839b01dc0be4151800e3d1c0a2811b007607347a885c3040e17047a6816d19c205443d68d8f09c657b47aa82f71cea52340a641cd839a3a0c7a7811b0b4614f41b79836839b001c1bd895303990dee1bd8f511e9e14f408f8f49000e3d1c08d85a300763b042e4849919c207d438a87ef0aa9126602890da86f7001c0a292d70a5d07d602091f0823f001c7a38f4f028a046c2d184830a5e049408f8e3b0a7e4e043f587c704ea60444578e9f1ea2382c7a5411f800e3d1c7a7848302c23b040b18ce1008203d4a2f807c82275a9c80840079e9e051408d85a30076001c7a4806d02263d342678d8f011a047c7a584e503ea0dec6708fc101de41b438787150a7614fc3b08f511c7613d42e082111d8253e48088e83012e15ac07592e7060617d47a2437b83ea001c7a481131e9a3d3c25181631da238ea0fac0071e92044c7a68f4f0916166208fc1131e9a001c7a48f4f211a338424581131e9a423467084cf1b1e001c7a48fc10e2a1d843f78f4f028a046c2d193810aaa38ec29d811f02c23d44a6381f48227001c08941f59d06404476041139e923d3c243811b0b46044c67080f703ea) (q (ReplayFast.packedGroup 6 0x1c7a7853b1ea200ec7a69111211500ee7a48f4f002e0024760816719c2122c0078f4b000e37d401e80f700fa1c3c3dd92ba805f001c6fa803d01ee189200bcf491c7624a40078f4b1e9210942728053001e3d2c7a48e3b005e22bc23f842509ca005c0038df5022a01b4049803b2f6e3a7cbd483571d063d149108eff009212dc3eb86ff0492465479b402f801e3d2c21284e51d2d005e71d8f49001e3d2c0038df519c200f4017804b002e22ba025c0071bea38ec08a800f1e963d2421284e508fe5bb40258f51049e014e70a873a809700248528ec0805f00bc6708e3b1e92002476085431ea2012c23f90a52dd9012e0038df5007a003c7a58f49084a13940258f4d01ee04a403e404b9e920024760800f1e96422c2ae84cf2992363c81a87d6805f001c6fa8ce11c76003c7a58f4909ca3d1c9f7892900964a3c00bc7cd0fa2431438c88e72e7d002600b81571b1e00bc00480672ce1002600480171e9a16bc07c800f1e96139c0f98093000e37d404191790e4a451c8af917d035a06bc741806500a63d1c00480071bea109c0438e3b11fa3d3a043c03b002e055c6c780531e8e016c05c82d7012a049ca8792d9006e1d2c1ca83af048a471479b408380a63d1c01780831c76028c03292dd1eaa028479c4065802e3d347a48065090e3d3a032c00f1e9610948b980171e9a021c03240a3802e055c6c780531e8e016c04a80091e9a16bc07c81f30b02003c0038df500761d7c10f81ad035e02e47418f3905d20bcc093950f1c2e50c42b940838606005c0048f4d0b5e03e40f9803b1e7202847aa808322be1d7c8a14083800e37d408a80531e8e00bc041800881430c0c00b81571b1e00ec18783091e8a3cdc1748403065d020e12792dd1e91014e017801702ae363c0048f4d0b5e003c7a5902b2ce100be00480171e9a16bc07c800f1e96139c0038df508fe00bc7a3804b084632e2017c02f195e3d22017c47f001e3d2c2128009002e3d342d780f909ce14243ef808722e6019200bcf4f00a63d1c0078f4b000e37d4004802f1d06024c27381f3002e0284670815101061574a8781ab1ea60f0410b949703d1020e0078f4b0126014c7a3800909ce07cc00b8f4f014233842d680a30fd602f423f80830aa902f67a780071bea003c7a5800900a63d1c0178e8309ce108c0a880bd0b2220043ea84b8817b08242c0800f0a7645847a484f324e611ec21893630ae61bea051c00f1e96014c7a3800909ce108c3dd84b8805f045c0d7856126f24da443f4017801200ec00b802f19c2020c0438e7d1e91021e08d800881071274041402f802e002401780870107046c7a4402f80a6001c7a38009005e3d24c459272805f02f4181800f1e96139c7198609318e19aa00bc0bd000e37d40298f470096003c7a580a31c76005c6708083005e3d249f784a2805f0c0c01d84f324e611ec01792b51ea63d1430d830f1ea9020e0038df500a63d1c025800908fe01f438a87ef1e9e16b42aa4017801e3d2c0298f470846002400b847f093a3d245558f4e802f028c71d8f390606014c7a380071bea005c08b8e83012e082441f8f49037a120c7a74017814638ec79c909b1dfe031405e80531e8e00240f9800f1e96001c6fa803b01063cdcaee830904923d147aa8017248244e43b08097012a168c9ba821e8107028c71d8f390606014c7a38009000e37d404c80831eaa0c3c7a2820f107e3d24065811f1e9d032e0038df5035a06e4be28d8e8107003c7a5800909ce001c6fa8083227208242d18e83035e07e2051c0531e8e001c6fa800922ba028c67081cd1b1e013c0038df5022a003c7a584e708fe12740918f488147431438a915f0ebe02f418180071bea014c7a3804b001207cc01d807700fa4fbc23f84f30a32168c065822080a700240f980071bea014c0668e3b02da45748af875f01460c0c05e8130814700240668e3b02da001c6fa8115014611fc0078f4b09ce07cc04987cb01ea3ce4bff8ce082db150c73940cd80a6423467080cd1d06025c1048f4f01ea019c0078f4b0012139c0f98093007616b42ac81c11abd033667080f5000e37d40338053001e3d2c00484e703e6024c2b0887f22a61d14066875b060604c610e80cb87ee4ae479c40a39e9e014c00481f3000e37d42d68599007a47c48c594b880a7001c6fa81b9099e363a004c00f1e963d4400484e509ba3d247a68161110a3d1a004cf510012014c0bd8f4c80a7028c7aa8f4f001204c46708053211a3d1a029c0a31eaa3d3c004847f090638bc7a4400981463d540298f4503e23d3c7a8800f1e96024c0038df500760024670803d01ea47c40fa87110e2a577438e87611cea05b4065820d1b1e16d47418f4d035e1ccc2678f468013028c7aa80531e8a3d4410b800700760ec4004836f2bba084473a40099ea201a4004806d1c763d2421e81a71e8d0ec67a88217000e03e40788f4d1b1e3ce404a8083042308440bc436f9ea2028c7aa850300a63d140f88f4f001e3d2c04980071bea00ec39287d30e3a1d6c0b68d8f012a0dbc0d78e83041a03ac18b8f38872f21bc7a3436f83e2003c7a580930e4a1c743e9875b02da363c92c8f4d292e3d4a0b6c1f1000e37d40dc815725ca087416b8f3907ee4aa2051c0531e8a07c40078f4b0126001c6fa830f02c23d1c0518d8f008603c40ab816d0b32) (ReplayFast.packedGroup 6 0x1444063406988fe00fc0b2860900d201ec0408cb119fe33cc30e98190a7e337c3a08743048e44ec3e894a50541020630491f10c561c3c13a80810c3a3eccc0c8e4c810338e4c0c8f3c80f7182430d862319fe18ac7a1406988fe00fc0b2860900f632c40f7981319e607bc034821708fe126c311847319ee337c2da84e3061a031c040916b0b9233d41158cbe80f7059423f860923e218ac38787110e2609d43df807b010e020c31184451e75021e27698191c663902041d1f10e221efc38782751f4a390cc25985a80f709d4304847f0c56019c0b284a1092e01ec79e8fab1c860d9c0f794bf30b64a44005939880f709d43e386650c125524c0c8e45013610a49ce8e66807f085c30482891e0a05f40bf8ced007e03d48f8862b0e1e001c3e3861d0c463e5c7c5971109da11a4aa4853b1c66107c7c68f931f12026c0a394f90a5a3972032c21705120d5c35683930d8e3c140bf8ced10822114539813300ce00fc07a91f10e161ee4496871307f22bd448481f10cc249349cc9058809b014c326847f0c8a1824144832b094a129c24f80651e0a3e247c78f8b009a0552032c0530c9a1294c414053807600bc144832b1e2a3e54539839306ae014c041807b010e392c04f817100ca380a04fc2891f2a021c7258f1504e233f4b188363054a03d41ab809f00fa1c3c13a91511d36025c968409f8d7e11fc249848b1f6e48c47d8408786da05acb18406584e2085c30492df0296045442481770e761d0403b913d2276021c04f86c700ca210457a877304ce568c15b830b0541027e30486ab013e1984599409f8dc6420c9a598310eea138c07c954b056d01ee1ab8f9505123c5453e8a91305e09ec03d8cfd02e205ac7018e4b022a212439d913d159e1aac8d48087837604ea03dc21706ae3e5403b80f5009601ec0bb8e4b0e1e04cc0f78275297e053c355833d1cc9020e1958f9507260d5c1448f1514e600bc1ff8ecf0f661ed40b7816902e620f43858e031c9633f43638049022a1aac0a990c50e2a020c53e807b01ee4162041c32b1f2a3b3c0b48e4b072600bc01d82891e2a29cc029860906ae05cc67e83ff0f6620f436386ab02de380c08a81530e8244ec14f8f4106ce3e8c0fd915f00d21ed43858b3304de12bc82c890901ee4e62029c2891e2a014c1ff87b3107a1b1c3548b452cfe2e72029c3571f2a014c67e817102d6380c725884903de457c3af808315c260bc35491a9128e06ec92c408385123c540418b4504de2e72041cf9519fa05c4701816b1c96212439d913d022a0a2478a86a900ca4ba46d589a7009d01963308139037646a2029c2171f2a0a2478a807700ce00fc07a804b02ee392c09981ef00a60a441b393a71f463dec048830700ca020c57a8b9d0cc21aa492689470cd2124c0fa4083849209bc5a286a92aea399442085f90d16205cc4b406595c260bc86586a90cd24932029c0772c623d04570939f0d52568a025c35706da0da47a0962d1f4500ee195803b0c8a3eea01dc32b1f2200bc01d8a7306560e4c025864d1f75012e67d83cb2526269c96884510a5e0594c3f403b85120cac788402f86560a2462597232f4e5e4496f802f00960cac02980650076355c54a403b8b4611fc6ab8b771222245401d406595f23574540405386563c141c9835708fe18240298af915022c8c47188e110ea1dbc3d8882505720acc1ff83f90cfa1a0c07a830b03e219b49cc81f50ed20322029c32b1e0a0e4c1ab847f0c12014c55e8b771ab201943b78825229a0ae4341870f01ee5e94b8a945880a7168c23f805311822a544628d5907b21ec441283ff07f24164337866d00db03e4818928080a73c442d1835708fe1824029857d0ab61fc489d806508922e52032cd590e521dbca0882b280a7168c0328d590e521dbc15c809100ce014a032d673142d014e6ac83d90e521dbc3d8882506120ae41ff83f920b203dc0f884e3228d012e1448c4b06565c8c01785a308fe5e4496f8b4715c6274c4e78c4300766244b398a6880771b8c83a908328f24d2c3dc87750f160c1c271850507fe0ae41728ee303e2357c04f81f4805f0a24625972308fe5e4496f804b0dc600bc01d87b90eea1e2c3cb8b47173e2b8c64283ff05720b941aa821906f5012eb3996b68077312cbc892df0dc61cbc85e8d57005e1ee43ba878b0e162a5457c8b9b07fe0ae4172905904324ac201cc645246500be55e8b772e3a310a00bca9706a1003e04a8099275a077447240099de200e4b234007800e005c0b08caf1e8d001e0048ec100963d34003800f09bd001e0178f47000e33842488f4e801f012c7a6801700764324010800719c20024760800f1f82363c79c92c1070e564a007c00f1e96139c00b803b219200cc0178f4708460024760870f0f7612e44a8855d1d0608040d282351891012e0078f4b005e3d1c0038ce12f4a40ac38787110b461eec09794610b0a3d4201dc02f1e8e001c6708017001e3d2c27984ff1e9a3d4424797a5205606f43878583304100be0038ce1002e109c71390c91e9a136c27f8f511e9e124c2d5802e800f005c1d280070a6d005e01d80171e920024760800f1e96001c6fa804b1e9a059c67096ed007a03dc251404b807600247608017001e3d2c7a48425000e37d40b38ce1007a3d3c836848b1b1e2a9c26787bf072d00ee0048ec11e92))) (q (ReplayFast.packedGroup 6 0x5f45fd416796c6059c557417d8aa230120acc159183230545b186a7155e197cbec91a882b3056445e83910d261a54348909d215d05ee13b82b910ea1dba0accc1516c605640bd894b155e197c1c786bd1aba4e4c96896d30bc628c400f834328420a940a28c45070a55f48388231041e47e48ec929c82f730545b18aaf04ee305ca7b865f21d50566557815382b2054a0a8c5d902a246920b6c6c302ce305c5d585d902d359b48d24167983205a40568167182905a660c8bab052e18241c99183000e09dc1558c1482cf30645d586092cda5ef20b0c153155d05660aa8157982a2eac5f78bb92b362d8a0aacbab17de18eca5382652b3e2d8a0a9cc1716c65bc4199415184ca55bc5b1414fa1521bcc5dc40f381e635920a5c52f0a6e1a6c29296ab1ccd04f613e93c68273199462741318c2a254c835412f911e1b84b0d41298a0a62b2091ccc92ded047e31d89da82371b8c9a587b90a0a0ffc10b926482330dc40564117ae8e48ba07cd7430c0503de1c988d0819b071456984651591032e97395a0819332f45418a6f04fa2a8a062ca01018e086453940bfada64bb205ed191031902eebc284592f9e5612051c57120bd0286291819931524ccc274409f8a2a447a043c6ab1f4e555428284b521d1020e2c6851d2c1e10142b14081852e001a03ec6970bfa14d203dc58d187101b61e380b71902247a034c6a90fe6183a032c0b105f9014e4149360809b0994883404b8cbe12442499676807f1c248cf403d8d4612b201dc6610d4609bca3c846b20e900561e896128027125c896400386560a2401d803d005e000c8258f0507260d5cb91847f1e2a5e9c32f9589002617dc7849077293a59dc40c8497094a1aac27187751e163354545846d01ee0acc3e787d1061a44ec38c81908027412c32f80130bae41e42f886ab10321dd43c58a8b0566092c82740139e0a0e4c1ab8f150cbe005434386ab0be220644098775104a5f1c3418013007d0056782839306ae3c5432f86c7249a251c420801500261dcc01fc2b9151500f6144802f0006197c01d9589007a0e4cbd78af72e4659cc22489f315e215f4bed403d851200ec1958f04807700ec001802f007e412c6a8403b94e6000c32f802f0d561b1c9268947107620e442284e30a0a204c3c787e50f72019401d8133007a412c136827f279a09dc1ff95a31132225ca478e65042e03e40f8830f2b921a2c346833d22961724a5487030b0210842a5403d80ca00bc35580030cbe251c539803d14da01342d894d0807b019401786ab0656000c01d865f128e29cc144827300a63eec7c88645072605c401e8f1d018e188c0254053800609cc01786ab0d8e21143dc8a730a9e014c1fc4065805e000c195806480a700bc001832b00a601963268fe10aa23eea029c0030cbe00bc355924d061e1b1c42287b9128e138c23f8a73118e2324029404d94e611fc32f8273113a226c026803f0d561b1c92695a3108a138c18787b900a701b41ff404d8cbe0132025c65f009601364a386ab007d012e282804b004e2b9c73b883920ce5c042c094c4809729b432f86bf009601dc8cf960d108219943b985e12d3e0ada025c50514da231c46484ab086e1afc134860908fe197c8cf960d10762104422866509c619bc40987730f721784a5491c10c72175414882b701ee100438787770f8e1f4c160846907aa3dd47c584671f3100f61ab85050cbe16c4025803d0955012e2d1847f08c2014c2a7803f209609dc53b403f951609cc577403d886e396a01dc02f0d8e21143dc80030cbe20f44a392df05120cac01d86452f4e3e54701803d072500ee32f8947249a4b7c1448015014e1b1c42287b90cbe20f44a3803b1f2a380c01ec049007e05cc0b58ecf1f76392c2da80f9007900fe7ca8cfd01ee012c026403b86ae1824363883b0cbe251c41e803b007e118435f86c7108a1ee441d88130cbe251c282924d0cca01342558159086e52a42e8863928460ddc15291d108aa00da01fc6090d8e21143dc847f009a00fc1ab8cf31f1603dc1b6862b1e79014e3048cf91f5a03dc311862b1e7d0136539957702ed00ee32f84a5093e00ec6fe8f8b1f5a01240b9816b0a9e3b2cc318e43007b49540dd8700807700ec7c48fa902d614fc720403b8bda0c9c3e487cd227a431401d804d02d63e4401e8df8809b391c6ed803d8a7220cc08c834d027900ee29f8e011f2221240b98ecc802b1b1c41d88131e0a3c542fb90790726175c1ab801319aa127c0b58f111e1614fc71a40138c12138c07b8e332f4a3c2c3878623229a4cec77e4003805e0a24195803b00a619143268609000600541c9835700263aec0b7816902e637cc71a8cd5007a14fc785803f892e14da01ec115007a11fcbdb90c50e2a01f405d80bf1dc6617c24d8f0a802700bc029864d0006004a00ac28906563c14009ca7307fe1ec43d9878f107a1b1c34486ab134e04cc1a88b888007014c326847f0c8a182401d802f05120cac0268065007e0e4c0348cd5000647c438787110f8e45343df80131c6a0db40b283691dfa37cc783830b05420054c338f090942125c78788351e15004e23f91f10e221efc387827530b660640098f0b092e110c7844003808200f47848df30942125c0b28f0f1e16000c71a406994e601a41388a7d04f62a42034c9a700d203e407a821b19ee) (q (ReplayFast.packedGroup 6 0x5e743328958834f08745cc8b71120a069c10f8b9b046219941248b8f15ca093a124c1a7046219945b8804b120a09240a88399049f2e5c32f872a849308c4332824916e2012c1fc96130f6a1a2438597490cfa061c32f8a11089a2e5a124d10b16e108c610e8b990bc22dc4025818d3076195ca3d815105762e3c885821d17321afc5b8804b120a0e74b7f8181030e0cd4508869d078e088605b8c4d03cd087e01f8b70843b2dc410f8b9b233e20e442290670f7208745aa95250cca08848e081508443012cc1180a7172d087e5b8821d16aa329442f881b043e2df49828b9724062a3a10fc85f1036199c5c383db151d08765b881a7215107362e9865f0cce217442f88611026206c38597df199a120433d41a780960f2ca49940281030efcc57404b80962e6404085db172e2bcc3ec8a8e8103012c5cc808116fa07345cd8af3151e1f649828b96810302045b8804b173207345cd8af30d5e199c9f1821d29de0f2ca018b55104e0d04622881b0522187c5c34081951e012c0d38b7d01024e9c10f8ea50cad087e040829100962e6457981cd1736181c5cb80c7190d02060e68b9b0102443c5aa4081843e012c0408b98834f07345cd83910462088406394a70096069c151970a834f001c1188221018e012c23f81f72496529c5cc81a7227d08c623f804b173207345cd828922565d44c0a82312e26426c10f8007052e2d54b6a83aa846307345cd839100962e640e68b9b221e42445aa422188fe012c0e68b9b04923c54118864704425c2a124c47f009607345cd9713043e093c1d5864703ee492cbff8248849f11fcb89804b17322d54a588297049e3c04bff81f70c8d093e23f804b301e191c302924b04933c6c66b423180962e640e68b9b1dfa0a5c5aa8221871a3c12025c1cd17360884118804b04922df2025c24f046208842f08b9715e62a3c19580c705123c4402582b91bbe1dba127c23104422dc42f081cd17361aec579866529de208c41790670f7254945aa91c102a20d0497c832b018e0a24125c597008e3c4a124c63f0656031c1448f14846307345cd822b8c764eaa110c1cd2d222e6a10fc1cd07222e6a10ec3d127c5086e363883b10821e0c3858211a09e11aca7741cd839a2e643548af30cce6162106c1cd015a0dc40e041cd841a2e5c0e68b55015a1ab49058b70839b08343618af3172e198c0e68002841b2bcc33084590d4e083435f81f727ce099454791c3249a083e14896d6841b2d5422c86a715e619840fb82651cee493441d86650f060b74347420982a208248cf883920ce20ec3fb85d9120a1b8422694e708ba28445c78187041a50a433280472a2d08362ec8bbf0a36011c2b24209a33e20ec2ec869f120a113450889bf171e62f4a4d97cd25d507e6363883920ce2e640fc944c83f71a7c4df98a9171d07e62ed83052dee011a0e0cb99233e20ec420870b0cbe1b0c0e084370d3e07e450889bf1a7a2e3a0fcd5890d86070421b90150bd6031a0f8c6c30cbe07348cf883920ce1b0c1e28905023217840f88b8f240a2e1cb0781f58cca50a4c1d92ea83e307c45cd41f38986602c84f970483e338fc0f941cd973617ac0e681f103e754445cc41f1972e2e6c063958883bb148c9ac93fb1a7a074c9a741cd973604640e68b99008e54620e6cb8f120a17848cf93411072572c83390c131ca2e1cb0786650cae018c83d96731da9070632f8cad1735069e2328b8683231bcc9d8417d8d461984426416d87ae5a5a0b3c1670cc609f417286a302da0d540dc81bf2d0d05b63cb878f0dc61ec4ac0416784fa198c35187850f161e1c87887b506aa0ffc0dd86e282c31144288852f09b2148caf682792445055e973950a82ab47dc8dd810f25723614ada4153955e01bc0ab8aaf17de2d8c0378bab02da30640aa90b9182d0546557815102a630520a8c07902a24c1460c415180de05445b1415380de01e40b38c1902c258740a9416780de2eacc468b6280df01e403781598266269a037c159183201e40379305182901be5b1865f02b2306403c894b222e2abc13b876d1aae42ec4128a31182e19f4abd863f0cca01ba0accb6300f205642288c050d561b1c41d88410f1e1c2c1aa82652fd23054825865f1626523c80a91171461056609989a700f105460b68aae80f3056403c814f84ca5fa203cc14f1832059c0ac97bd00f205644a598de80f32d8c0a78c1917f62abc0be815102ce305c35486c510761e3c58996110d1a1a2c1aa88390fca210440b877306ae252415982b9052a01e46028465222618342a484ef03fa605a0b3c14f183205f4365883b0f1e2d8c0a78c1902fa1b2c41d8783029e30640ac85d9234a09940a886bf0d3e252c41e8167069e0d5419a813325f228c48f9967d1625059e0a78c1902b217648d2826502fa11642268b130cc2408ca514151829e30640be815917561ab4362883b0f1e059c0a88c1682cf059c0a7c17d02b22fec0a78bef221e06441c894cd182e301423286671fb618847f7414f829e1af40d381591296113a0a7c3f702b2055460b814f08b214dc0a296550239069e0ac817d07ee0e3c5bc8f910b2e46ec83491c72e5d05f60ac894b02fa30640d386bd221e30141c78b79182e113c3338c0d0b2e16347c990691fe5069e5b1817d183205645578191182e2eac0ff965516250646b48815482fb) (ReplayFast.packedGroup 6 0x99cc55823104ce05148888ac12d162ad411d8ac31512064455481bd0d4600fc9138a750d620f3cbf0423b83222aa40de8a8904ce1ac4138821704762ad41e7978b2e6a04cc3d7906722221bbc2c68ac084e308c437886e704621bc413885810b9509c60c88aa904ce0f1455a929b037906461338231078254a456181bd04f206448cc885d0f1e2a2454d971b04ce0a1455a9169279a085c09988ad158215ec138428584ce5a2c118419184ce0f0411883cb19de2ad41c8819084f306f4b8d82670462443c1c782850b2e09e414ac32b1f2509e65618267037a1ac4b8d8285158215ec22680b704f21dfa142c5230a1d09c654486a311565fbc53a876704db197c1cc803e84cf099c3518a8884cf09c454d826d1586099c55a89e7043206f422f8aa9068215fcb4386612ad629d2138c1bd13ce09b45618267156a5c6c961426d9512099c55a823120c633bc54d86f104da55949e682170f1a172c83393ba84db08c48318a9b04ce2ad467789e70266444456081bd0afa627a133c231072222f43498695215e1a4484e97e904e208c4133838f1535099e4f38a8904ca55bc3c988030f2e1a8c1188267007e197c9c286e3158e15f435d8ac12222148c702426795120994ab7878d20ce0d5c1188267158e09b40de427f8cbe00fa138c23104e206f44f39899158615fc54486a30d625c6c13c827f14ea198435a96531b9a2b1a13fc9e7151209c41189899158615fc45581bd0d625c6c13c826505060a144d2827f1552465c3c687f52e32176c9af8ac084ff279c138823131322b0c2bf88ab037a1ac4b8d8279050a0a0c4d285db2b5109e654486a304ca00fc144865f0e1a4f1c1e59493155109c65448265153655bc3c69067037a2a6c118826d158e1aec1338931215a1b6455a90d32bce2b0a136cca5289a2ad42c094952e3509a61e793a8846309b45648a89046222ac226967d02662604a8e8aa8846329d454486611592412c01f823115864d042bd845912a62b02118c23115122b24825803f192a2aa4544951d2b324efa118cac90462279c134919f10821c2c41e8a750d3e53bc33091f32cce19942be8ac730162b02134ca891592467c55a823113ce626c554826d11560e62118c231089a09b2118ca75159208c401f8661156a1a9c455919f128e583413488450a0a199455487b929c650a41e0956312b909b601f82318bd62b2432f93410c9a5d04455826d13ce15f4b338ac1158e148ca10823129364a62118cac9115608c2136d19f1072419c45581bd01422b04b0786650cce50a456386bf0bc245eca6a426998ea2ad2133c63b294e18ecbba8546849f465c48182650ba2469210fc661089a2cba104cc5d1802293c61581fb8432117a0d2c03f034a248401f98ab03f618ec5e4866704122bfc3a98bb32152636cb9542098d4651e43e2904c83f762ac5e5864b233e176441d883d0f1e5d3449086a306aa04cc22c967d12a62bfc82691f283f31a9c10d41a5924261da0b6c6a323e609bca824073a95e069201fc03f00e62f1c5bf81bd0d6205b463086c71072419c0fc8c590412624c5fe41f9ac065984332980b18bd00fe629816d18c21a9c0398bc70d8e20e4833883b0fee00fc61381bd2c1e1474332866718be0dc42f086bf25c642dc4388e9d127505b60398bc7007e443c613407380e6160401f8c27292a214c62c4073807e309c1ab801918c201ccafb8bfc80e72dfc0398a4b07ae563c42e878f0f42466c9ed8133030e453a039c03f184e0d5c00c968b18c100fe01f8c5900e62f1c429944a807f2dfc039801918c21bc45e383d1007e0cdc5628ec726362caa039c16d20c601ca0b6c03f18c20824039403f97fa0f3c01f816d20c6093a0b6cbfd02da092462c416d97fa063c0b686f10ec905b65e3816d149658ec62f86bb03f631640fc90e483f74b0c10c8d4d2f7d05b637081fb149658ec62f85e1057e314c0c3816d037907eea56926b18b2512c6a997be807f00fc630407396fe263462c80730dc252b410f8bfd079e07ec2a08c611496595c10c87b123ce13f462f939318a5087e1a086a529264d2462983cb03025a5c0de407398b245dc1fb824f0682099c426821f0ffa09a410c8a4b00e64bcc6298181239606f2134d1772d0d099e1a08c59131a15ec2bf8c53149601cc0cd93270a464b1c1e0941b2a8a4ccc25f83b927463842127cc5917fa0926bb781bc843f0f2c3b38b7e84130d04353821f049208248d442498d4e1b1c41c90670d3e0f2c1ee83ef272a309c3328c5f2fde0634595421f8d4e1b1c42287b90682092410f83cb07ba0fe46134249931a292c2be8c530463148cb838e6d0305087e4c683c125e606541d98f5d05a23832104cf29295907ee35383ef0d8e1994333883b18be1e844b741f9879e07e45958ac52e662dfa0fcc64d24d6292c1ca9177037a493c43e8c5283e3087c0d38b9b038202b45cb8b550096241473b883b0f420e640a881a7015a2e5cc3a8b5483832e6c0d3804b2f5a07045cc85e10412467c5cb883b0cbe07ec0f88a108383069c02586090d5207040fc8b96843f069c3a9804a843b061c87c9354834f08745cc8b71009624140d38b550d66087c5cb85d92d8600543d886650f420e6432b95eb02a1087e10e8b990bc2197c0d38b5516e2012c10f82bb059a05449f482bf0f522194023958e843f)))) (q (q (ReplayFast.packedGroup 6 0x5a3a194d08f065111e691c832888e750acad3878488df530c48a44698a3a26b2194c32908d20e4448a89bb011e024c9a185850ff21ffc3fe90f10f52218ca61895706e224dc35997830dd60f2c332829311c611b6afe88c488d74cdca61446987222722194c3910652224c812846913a624541948893078a0234048895729861e943c3942b11c6022c29181dd033226ac327935e88d30ca4449844d0652224c48a88e3118a023c046809104de0d4c49b97b129e6255a194c915139215fc047808d0d4611a4471846b0dc61d643c581c908ce0ca2235c66111c511a64e4857f011e024435281dd12ae1164989865f13a5119e0468091285611644e94461859a241cc7094f50cb1115e2f584118d86000a106c5870d4e56320d4c411233e20ec40986630352148c08c81dd266a5c1a0d4d04b0352467c41d86632a9906a635386632352115c20880ad20960b5c1068371233e20e483388410e16198c2bd93df2182582c5c986bf31ca146cb1c81a9170a545c3f4866508c224ea22bd3c1014110462088457209656740d388f30af602845b744578d4e1b1c42287b910821c2c33191a920965a940f8441188ae1a9c20886632096467c8d4883920ce28240f88a071a9e169488d445d886e077222bc6a70822198c22b904b233e2104422870b0f7228240f896a52351115e361964088ab0f0429197810336101c38d8dce8823198c825845504e610440f894d11515115682586632fb610462bf81f087c70f8c208444f8cc22bd20d9c1b303e10c9602f832509865e62224c0b72aa651d2222c10f2aa5110e2f49864887f4774180443d806e373cbcb4431ab5a0a32217cce50b6a332a214c6e321fa1e5c19c8355156609bc58b43658ba60d9202ac53700aa44c212ac25504a6614c86c44258b5a3afa200c40124f5108e24b927a8843148c8fe441fa3ae52c417c440189fe4a1431f90b487bb5b745b3439f9d4a0e7a1d2c3d701c50e8e1d1912d1a410e461c886f30db21a4cb8183a50de61b6434886950d261b74228909c87b75b9ca7743a58de652da1cfd0550cad0abe23c847b006a0aba1c6c66100790e163499702863331ccc618c7e860f1afc4c54209847a14542e741fb807e154cadd803e8367466c0a841a98aa6153cb3981bc825f0c1c550412ba32e0542091c12f0246161c09581a9063207ec88b81b310ba563c104431983f604ac0d4863f0d764a4c2f081230afe06b41ca831909862c14c0582e720f64f7433282bb0c6a1254a5086d509aa2174379809d0f064874bf882e1163d0c6609581a90c7e1aec03185e1024615fc2c385a30b2e0e140c3971926fe1ffc3fa86650f5250a432b945d05760c641cf868510961b5433c86f31f7e4ae482143858c7e1d8c1c2961d18710e162bf86a10cbe4dccb0e8bb6835304ac2bf85870d6206a41c286bb071a1a8432f921d249e1c34b298807079e199439383a50b6e141c5bd83b1ae3a06421d2c54d221e308a1c6c12b03520e1435d80630bc2048c2bf83950b0e00fc283854d2802313c2db83cf0cca201ca1486570caa51743fb90c928664db4b8c875318710e1609781230b0e06cc42e958f1a92082610486a10cbe493c61d910f17b50826620910f17c506ce09781230afe1fdc90e971918f906a60d6839510f904ae0978123070e168c0e285e103520c241c3857f0b0e1ac42d185970366201c42e86ef2b1e04ac350865f249e0e1462b41a9825e0e1c0e285e1024615fc2c386b10b46445c2cb81b310ba1bbcac7812b0d42197c9278adb2e3a2e52095c3cb035a0e5463f94f117ca061c35f838b1d4e06a4adf812a83670e1c2bf87f7243a5c6463f412f824615fcb309587025e217401f878f0fee5c6488b89a70266466c5c8412382464c14091951308a60e1c2d181c50cce598442e88610fee1c2cb8c93572caa53bc59f4123874a0f3c1eb83870afe161c2d181230a0e04bc2a68c4f0b6e1994403878f0f421fdcb8c82090762176cc2e865726a60eb42cb82bb17b62e4c981838d233606cc7f384cb1b5d0ec63c781c5072a61749a98b9517ba42dc8cd86bf12760eae099879484131994104985d18790826332985d075a30ea091c3a5079e0f5c1c381ad072a161c35885a302462174b3086eb0cca0eac10483ad18510eae33285db30ba195c9a982bb216e0eac0c397190ffe1ea49818b832a122e021d5cbc318ae473462a41238f1e1b5c3fb9719074a0e1c1ca81232ee10e961c3857f0b0e1ac48cc885d10c61e3c3d084fd10160e942dc9401121e141c1d58b6b02470e545c18b7b0de61d4c09143abae2e06bc8cd43a5a332217427e878f0a9a5fa422c826512a6465c5bd43978a9a5d6a1c3c57f0b0e43721c2c5070a9a16da097c54d025d0dee86a897d2d6500ae018802b25a10dde31385308247176c644863b02450dbe226845c86db1ab498843678ba6579413b93d086c743c441e93fd069d0cf61eb964a865f204c13b9444861f215cb8f81bc861714142c0940e8613148c9af412f8a0e1ac42c3812e860f2a6410c89e080e301c47b94065878e0192182c6ad30b107b669381ec8607115cc5f42f3a77a4e4a16ec3c724090b061e08a2a857f17947de429f80622532031c67300c50a1633082e084f317845d3427189ee5012133d8ab000508ee86a906324ca172ca7c84a7214e4d9400e94ce8323) (q (ReplayFast.packedGroup 6 0x236c49581f107a20cdc76388b48183002c0c981d30012030446b892711fe030c19b8ec7116103060a480c0839f198483940c18af6023c04988cb018223a20a4c3d1011e024c9a1919d2f05030e1e889268013002406182d306821af404581491c2200cc1fa41498292016caf441498012052406182d10782024c04681e903ce0e3c6d689852b9d052600480c305a60d0435e808b189a0524b3740c38012074c1c7834107820ee4049808d01223df46ca9487039e3e0404880931efa02346ca84cb0186136c4d741d38012022c22a41938012064c8128964832725ac00588cf11e203862bd808f012603060be87fd2685002606086bd0012002c049809101c20f2c1c78f7d20f60e0412f97451f190386047809301c20e3c75040e18126024407091c92a6a3dda070c093071e3f1a060c0090016024c046809107da0304070891907a23e0c6da8f9b06224752070c00b0182023c04893550f522194070892b1a922492070c08f01224d543d488650f4a1e1c25188db2bce234a060c08f127225ac48e91930f522194ad9895e8013023c00485810182038449c891d232646fcac740e1801600242c080c10326038424c4193811e024424e88cc818300242c0800b03a603040c941d38016233c49c808f01220762060c00b018241ec00484fb04261ec40e983f88427023404887830509074e1e58d4b30010306005808f0122030446781d9127103060049435011e024406081d307da24641e88e8883a7023c048838f1d0d03062c0808f01225c3c1e786af0d661ac474483ed04260fc418f8e871d020da48ab8e248013024400480c103a624e415083ed12320f447c242a1871e3e020e9c00b018202440c9808f03a61ac4b8781d991e253cc0ebc26f114d074e4af800b0182064c070c3cf01c1064e0478091119e2334b8786b111a5030600580c111b6161c46940c1818204060a88587127d030606080e1811e02441ce87a50f0e023414240c18016137c2c380c0818737847bf4071923a0f3c48c400980e2002c328907b0ca6002406180e1020206ac0e191491edd0406ade81c310da3dba070c1d70dce194432986d301c1030e0058009011a0cac6d440098ca6002c328907b00e2030c0048101032660d40d581d18cce070a0d5c6bb29d9064e27886530ca241eca2781930d7618c431f98291981064e32995350ca251ec0d586e922921112080c00900160cac00580c1011a04042d58da6820302346d240098ca6002c328807103ae073c26586e701820384369800881c3073c0e9817928f606aa061c071011a002c06086510186322c0708505020236242d4858728d2234a080c00b0182030c07084f10ca6194483d808d03a25d946dc883728f651740d5914909c10386328808d1ba216ac6eb40c38016030432881cf0996030c2d785ad2081030e77985ab1df101c6038865100e2002c047808d0ca6030c6bd88bb1d31030e06180e10996023c0468d7c81c3023c0468101099635a46bc85ad01c1040600584f10996543431f84a68187023c04680c31aee03840808e7b03b2577a080c08f0b5a3ad2070c00b0181030e0388653001603042d780e101861614a3d896481c351ec2c288d681870234048846880e3002c047808d01224bf474884cb1d1a3a3c2d580708183023c046809100e325ac0a988db092a4d52006c08b01d6023c04892fd02023a12005c317016e064c6ba808d012602446cc8071001636d492f8d1e8017024c0c9808d016e002c6e580e10dd23722005c0b7011a024c0c980711aea486c6da8317132206ac6b180e11b92137c2a18dbd0016023404980910ef23662005c08d0126003400580c1018618243168d9106b64b141504317932201c405b819301c2023404980e91aea06ac6b18dc92a6636d418b850109ca36f218bc093011a37243748dca832701c44c880b7032612b41e392fd062e4fcc8dd84e289cb150c26f44e3a24a04848dc9306862f0c5c17e44ad816e4bf403883c7095a472417e44ad811a02dc0488d9d01c2366c3748d96832703840388991016e023432881930d7a1aec1f681c32292415427284ad0356138a0c9c071132219440c9933d09ca4dc4a2795fe89cb038405b808f011a13920c9c0e100e2194405b83c7011e0234bb2819309cb35ec6bf86e91ae1064e1e39429307602dc0458201032607a401b805d1611138e22284e189be02343748dc70a86359a222c08d1b6e36cc6b08543133e16144cd40e19322165a038c0b700e2023c0468091032a0b346b64071816e0f1c038833f03ce023c046816f1add01c605b8071075e4fcc27096c880e3421403882d127e60c5c1494071832e02dc1e3941b01c251d4ab48ec900be01c2070c08b032e0f7c07084c9088a60e2070c08b01c21352270c08d01220e3c6ca44df92be0f3c49f420783ca4c94103946489bb24e4a6188f089b716344cf44b9811e02448c284b912ca4d544a144b98fea023c0499342896f09e41bc44ad9b2637643058dc2894f070c047808d012235b46ba907b0ca235ac6bf860b1ae6126c6be44a1894254a2252c2172d7e173a251c08d01220a12250c6f12c5d127646586b32e1d126649c944b123112563d284798f0e0a12234c2852d360ffa194c3910651119e23485688653245423c88e3011a024419483bd12ae530c3d287872856274c23381f70cc2) (ReplayFast.packedGroup 6 0x197c41c906710821c2c3fb808f012648e447d81f126b6598447f81f30385030e005883b00e2197c3d080c106e2030c43b921d0afe48e40f840c38012530cbc788a28183002408c88cd29862322038c83b01821e0c046809100e2030c070c2851191030e41d883920ce1fdc004808b011e024c91c81f126860dbc47f4071907603041b887a129861e0c45180c3119a198413780708187030c33381c30d7e1e84a6187f70116023c049844d2472601c0a893431285030e3d094c300120a2ca8b88cd24720402060c7a11212530c1b8894e80e3023404882de801723c400588cf0cc20234048807110761e0c0eb82e28017002c00480711072419c060949307960fbc9ca81d2818301c441d87a109b901c600486c70d56257a005c8f1123a0024046809100e2233c005866112e2176c1b687852e9a0b8a038c91d0012022c038897106da1e8cc6d84dc80e3029c004400b811a0244239400980160ca4453800b065223c4004891d00e2233c046835280130304070832900e2002c047808d20c625ac2bf80c3039204cc0e38217071e0024888817902fe165cb0c950f0e0e35ea061c0e10652002c060906312d615fc4788757065201c4005817d119d002e038800b11920384038800b0186236c97f87570f6e2652061c0c10de2002c03890631196226400580710182567c85c82770386047c46e400b81c2023404881930186073c10b8219116a002c23c87548017227c06086f101c20024047808d0b96160444e81d11162002c2be95c083a34444099877c839f0384970808f011a02443a88783038e1b8417040c38186099413782732fd22422061c0e10186023404882db0f0e1ed40c996c311d1064e07080710182023404882850f121d5c97f8193039e030c0a441cf80e2030413781488327418c45a40c38d46023404882850f0e1ed41ff878521e20d540dd80c28293418c02540e1801221dc00480e111120234038887301220a143c087f503cd0386004808d00e221cc04882850f024614a6188810f0a43c40608523222204cc9e6887b2b52509c2ed888c80e305240ec808f012601c44d780e10e9e1fd40c940e1829201c40ec81cf135e15f4194896b011e03840a983cf2d2e267a0c9d35b133d03860a48071039e023c04681d9135e15f40e48133077e0024045825480e3073c0ec832900e203844b2857d065207644b280c10de2023c12f937f023e0742070c0c100e2073c0478093011a0244114857d01c2064c9aa821d0f4e146c3ab81c9026614c20c9c0c10de2064a114c1d901821bc498d811f128658ec0e1407183b20ca4047809100e225944d98229077e23fc4a193550f4643c47b288b080e301c40e7419385421b9a070c08f01264d6c3fe88630b1a14742be8091043a5314b4b937f0796199414980e080e30304194808f012601c4a9483bf0326257c3d387fd26b501c62be80c10652023c04883110ffe1ff43d4886326aa08a41df82a10b1a5a5c83194c500e10c46047809301224d6c11482a111f6244c4d142a1877e24fa12fc32912bd073e004814911160764004888903ce1ff40e741e7811e024c9ad8886839f030437887a72636073a0a4c1d901820024194808f012602442d1825f110622240f393430b0a05243ff887b0f52073c1a082cd1e5225fc150425f83b2023c049832904be4bfc3a787f5268615fc25c875903b200240458981042626ca12fc1e70afe076400483290116023c049808d11e225949a187ff0eb21ea40e494c3026624e412ad2d10a6e00c412a8442845354a406042138d4253720f3c0090dca0efc10981e71102073c44387a931b9079e0608329011e024497f874f20ce46149aa893f2332579c0f3421381820ca4478893912be530c3d48865233256cc0f3c37300e10766352800910f9073e0048329011e024444093551105064e19484dc81c3418c48c40c18182064c47140c181820384370808b011a024414287810f164614417846f12ae5afc48640e181820024449808f011a02440c988e3050a1e243ab80e083270304194897b0d4a255c23787a12311038639e81c881830024449832912f6023c04689bb0afa03040e481330116024c0488531135a146c10e937f12ae19945e040c18012224c2be808f01261d3c3fa84668017173c29b8531099e13242e592d71ae900260048093011e03843c087f5001603044dd400b81c21e1c3da8781230a0ca4004897b0016023c048935512ae558c46140e18012038425188e281c3064c00481ad1122002c05b844d13a6073c4dd80e10ff21fec40a870b0efe099432f93850cfa074e51181c2839f02dc045819b21de0cfc6ba92fd045212ec9fa41938012255c004846f0f4e1ff4070899113750386004808f012603069ad89ac801700244e4891501c226ec0c987ff0f52002ca618956801700244e480e11376030447181ad1122002c49b808d01220d042c282cd292625fc05b8d9a8327023c8e589ac81c30ca400480c111c60384338895681c30ca4004897b122a030447194c308d61e8409987b11f0d030600489150012272406080e11375030e0468091039d0306004808f012224540cf895729e609bc462400b8012245400489c90016238c00480c112ae0ca44bd8671029226ea060c0090652318c4bd400b80120234048846d08f21e4a004c329094200240c9800b0182))) (q (ReplayFast.packedGroup 6 0x11a6b99823088cf5ccc0c8445bab3255ba10fc65f043e00fa227d71d046111163c795e5032109b64cb826c88871adc1fc910521f50d36a6c834d04362b9c14b8a6c85c7176c36197bd0c960b8a04cc0990136196a216c3470eb9107e93c815081c303846cf43fb878a08dc9fb90ec825704ac0f843f180a25b421d0cb9500762b6a1ced0ab2f7109564aa81930e8e403a03fd8a300fd07f60fe825486db07c48cb8152834b06945a7434d83e20d342bf857b142a2e4c22c95e0869b0aa457b4193869a31c40c989a92ca10d361a681c517161cb4568434d869a17ac8318c6d0ec62b443238b8b2e3a15ec88b8c66869b2f4c1b68c331716064c1a68c6d014e0714378931b1812318c52b95c510ca53142c085cb042e5e2c3cf81b504250d365e98b8b069a0db4619819310ba21943c787b9202656c452b434d86da30cc1e898b12f06319a0c9cb8b06da30cc59a819318e2412c0e2834d0de231b41b7cd59140a071a1a6c19318e22cd413e836d1866458c60481672836295a0c9c36d18662cd40c9834d20c62f4c5688b8b04de567a0c9cb3503260d361a681c4832731b459a836f14ae0e745e9836d18662b443308b8b0d4657f4137833721e249c4b71819325560f2c60482bb10d2319a1cecb3506da30cc56893a5037a2e2c1c0c6a30a0e58ac535842c86df0db46198c6d04322b441ff87b50e160dbc5e993a52c5606f21b7c36d186631b410c836917150db61c8836d18e207141b7919f10761e3c5c587950266466c0618c0886df2cd41a6c34d17150db60e28b8b014e467c41d878f15a209dc8cb837118110da6a1f95fc814b0cdc356918304ca0294435436388b20a3c0fb434d851e5ef2194c3c112b9071e13e81c6863f1aec87243178bb229143184311a01a16b476e42ed8cc209bc9e342e381f24762170c2650dc20d54c2284b50cc22bc42b489f3030e2ba216fc65f089d0aa6330934080d31e3c03442838106467c41d878f0bb2469413281f986aa04cc91d4083aa2617648d286bf233e20e43f288410ee6020c141832b08b209940fc8aef15da29b415485510a8a4b6c15c42838bb2539c141943c81070b7c91c85d9234a1afc8cf883920ce20ec3fb883d0d3e0b84380866115de020c15442e18dc217648d282df0dea1afc8cf883920ce21043858371308a3ae485b893b0cca19eca3e85050b025d4cc3c85cc85bf17648d297cf05be539cbe682ed25d50b7e93b81f10bb2469435f919f10761a7cad782db0cc220342bd959716f50b6e577808705510b66c6f91a4855356bc57842a195662ac40d48a70851f09941b18785104e0842004c00924c5097e0048d5e84b70024728425580121f2a114c0090df10876004828e83e709dc0c841e788b626920ecc57d230a1fd40c38f252605075ea55841e811b09dc2e9971d22de4e140dd808c83a75e740e241d18d46141c21641cf944607120e4c5850b1a2f3a0e3c6631aad070ebf58ada8327166c827417fa65a2d220bccc7d224231da080c3c12a5101c6330821900e103867b882d91e09014602881071f29014604480510551030621f984c812728a44f881ff140502465ea8ad303fe2cda047cbdd15b607fc59f408da41e2062045c4c3222e0664291825b2eae4d7a039c13300d901c6be492e080cf1784173400d8a8606f2005c06b00ce0ada004c009001620ec060400b80160304004400b80e201cc006883920ce0b34005800911f61aac08083cb07a2524c4744073801a1e84005808f01224d544764071801a1e0c046809101c100363d08783011a0244a61800d00e20a144664071801a1e84045826500e65fa40384073801a022c3d094c300e5022e3d094c300121fdc3c78813011e024c1aa834f02661a2c34686890f2a01c42f99079086e1b840ee8569128501ce13b88a2801b01cc006808b08b20a22045c78f001a0994034d43906a9015e25e85dd0ca90036039878f0116003400f845b03ee54b402b84c32af61fdc3c1808f01260234048806880af1e3c22d952d0fee1e0c0478093011a024412d84d700ae4d64034c1792856235c034887282f3023c04989b3111a01a62be8568801b5b4c039817f02f20cdc345808b0326071c00692fd024213a401b91a500d2070a0e3c08b011e024c0488e8b0cb60484274400d811612f426681f7038601a401b8141024202e489a80d50019070e0e3800883270cdc3458009011621ac0c981c3099a14cc03481c7814e24ba0e1c09301223c0c1a68df6832702340488d8b069a0002034c009011600c4c4e85e92566286414881c30cca01a20bfc073001600243c783f70d860d44099886b000505e6169808b283d01ce00588450f721e3c04582cd27ca62cc1df86a50016030c166826506aa0d3c099833526923ca410583cb07f6085c9838072818718f413283ab06a9002e004800b01831b1c353800880e32424a61894e8017002c038883b0182002405687a1018624bc0bf8179129d04063769395020105fe0478091074105e641d87f7011e024c91c89c10d4a4d0c4d941018cca5e740e140c38182022cb2840c1801202b406088dd1196176c8d2883b0f1e0994ab788c88183198441d878326a101c641d87830016023404880710cbe0b8441d800b00e21e8406080c306e220ec00487f70f42022c04780930202530c49f935b0142250a080c83b00e2) (q (ReplayFast.packedGroup 6 0x46aa029c05303220034b8e4053840e04f400c803f00a6087c83182318322461c07181a480a7199c006805303e1081e09e8753003104f60068609027a0fdc10386af0cce0cacc15823129de4e344118c8d20ce323c1bf86ea846351e41958c92840f081c09e80190cce0fdc30490a906560f2c1e883cf15fe2c3c35e838f29763e5c9d3832130f5081e006803f03220d94576800d076200fa09ec13d040b0e4400c41bb8cce487433f413d96d62c6400686a33055003600c8391027a06ec5a7800d15da06fe5b590a90796524cbb841bb832206ec01f86e10cce480c40d88270cf906ee0df813d001a2bb45af844d040d04f609e81bb037f0e940c841bb827a0cdc0068019037e2c3cafb8b1907a2329433391e710ba440410b878f04ca0d442de81bb13f60f04a9488ad1f3906fe09e8205027a081c370844d037d081e00c83bf2a5257dc83083d101c60642102c357003206440718753230d06fe01f8367032104f60068019037e2bfc09e8b19040a418c2204205ad16006209ec00d027a06fcb1d8b0e837f04f40df9081040a081c5d28a1d016248e45d94207a0c60062102d05d040a5d742bf8a46840b06f482d80190ea6081a0dfc13d00321bc437981bf20ba06f4102905b040f41849db80190d7a199c35780b12d7629242d98587300e51cc01f4205947a4114bae80b1148d06fe00c86f1089a022c01f8c4928e6549c8c0413d801a0064afb813d16324c6c1df86f1184a15fc2bd8a37184602dc0cd8206827b04f40c841498cce1b84395413d8cce1abc3708019215219f41e583d507a620944138823105e204c3c787711036419c3dc89c5289a0ffc0d2834102920d44345813d0c1d05262d4800b0376052430882b709d6097a0a4c341027a0062006c6af003200343338149040a06fc1ec81a52c260d040c883cb29de209c3b8813d2e4d06fe00c82052bee0524333800d0dc22ecc1a0819129de09bc412882307b61e0c8338e0705ca4e5415d81bf07960ecc1e08a36840b052400682050322199c00c87d929de09bc0d28825104e208c3c7877120ce5c941a79727272a2fa419a82910796562a102c1490cce06440b4ca6b29dd05260a48667001a1abc00c8b4f16be5dfc8878b6a82930064afb8b6b001a199c16b8019169e53bc41184af20ce51342d48148827b0a44622400d83221abc14b866729de209c411879d1036419cb3a8611289a1a2c006836081635bbcae28864815702ac058949306824b9c9a4983f032e13a200cc13d02d200fc8cf883b243a006411888f703e208142bd80a116f5006609e81690032467c420870b007e197c227811903221934bc78e3f17021afc91c8aed29de1994bda444f827a113c2348b6b18ea2d7a234c13d02d2467c01f883b04624872182d737042e0c1222dc4c3265d113e0b4844f278a04f400c834100060b349a483bf301a22fc313911112a6179c192444f82d257ec0014231afb208c2220d16d16510cf60a293ca860b0f3c4fc42eda33e2104385883b0f065fa4142c265042105a60b4813d04db176c0e7c2830c965e120b4c13d0bd6069473b81cf1072419c41d87a1027a176c0b48aed043e2d7cc38833c843f5f3c1cc41cf8bb60c1473b866510761a3c3c182bb2e9a413a09ec13d1705063e35195aa827b063c527821f027a30ac3518997039e300413686e30f721e2c176844d165e5fbc1ff83cb042e0a1409998d704de08c2142c3c103d2078c04e8197050a0b9415d82652c0a2c92176c13d0d4630ac0c78a4f043e09b4371878b0f72073c60083c1007e0bb4597827d07fe635c172821702665ad2176c6a3031e293c10f813d185609b437187970f72073c600876720260f2ca498bca84db063c52781cf180204f4136867104da063c5278c570af657ec62e426d84da04f4017426d827a063c527844d04cd080e32580ba839f063c527813d18560f3c2a08469165d063e0e7813d1856571443296ef038a0e540d68997040615f462b8523293648f4b8185e33102063a101c1cf027a30acae288652dde0714109803f0bb25d348b141cf9802073c59782030afa1a9462b42039802080c227803e8407080c0e7863d165d080e0e78b2f132e637a0e7c1cf17960d0409e8c2b02ce00fc0c8803b0afa29ac62b94ef0a464c7410141cf827a30ac0e78b2f02ce00fc0a7813d2b3e30aa0e7c13d1856595401f83d12b3608c209ec1cf165e19845c1826d18020bb4220813d007d11062ed82ed04da30040e78b2f0cc22e0cc6c91a485db0bb4527857d18ae23e41768a4f0afa315c2918b8304da300419c81cf165e00fc0c79145038a1afc2f0844084db0bb452783bd04da15fc8478c5c84db073c597866117064d843c3826d08d62f2a136c1cf165e2e0c98482bb1c0e06420e7c1cf247231720e7c2ed149e15fc5c186a3037a214c3588123180209b435a81cf2ca50bb61768c0106e22f2c22d803f1d72317410f8b83132e409462b846d165e0b3405b93f30806286a236c6a32ae243c4955445b85da300475c8c5d043e2e0c351837117960cdc8128c570af64aac87e90f108b50bb60c88b831d720bb4237846d232d11be13b844d007d11b675c8c5d043e2e0c35190f12556022c62b42ed98ba265c597972505da1e4c2bd878718ae148c703819926660aec03389b881e7213c17286830cda03ca235c03d0461) (ReplayFast.packedGroup 6 0x2f740478c7f0cbe06dc59f81852ba2569c3804185836e06140b0800c836f08ac1c88c6917ba1acc0478c7f0cbe297c886923918f65744b9e86b50246594c0e28a23182506160c283910456023c63f865f221a48e463d95d10a0e0e5c6344185872208ac0478c7f172a2cfc0e383910456023c63f8b3f172a09f45ee86b30cbe0cdc52f95d10dea4c3c60983d7138e35646a0876b0f3610ec21c81b7036a06141ae8353193e509a047c39104562e545ee8249167e2b6c04795fd06a607143c9809d0bb21e1c3858e070576097eba9850515fa1a02124c39104562f741d586b3072208ac5ca8bdd066e26f41cc8c1307ae092415d868f0cca54541a8424987ae260c5ca422b8492595411542498456092412f80a5141e07c413fc3871709097e3538a2117ae2c0c330916484930584006824916a62c0c64a8bcd17520ce44e58a9e849308ac0528c95170a2d842a883d72c7a2162115c02717222f641158b3b2b22460a118c38718c908ae1e18a5d18ca0e1c8478c76841f1914254416182c2269a102c5670b02448a0dec357242a009c51f8c3112e64b440de86e503e62fc45de887d1872548cc2a41f38bd200c41698347085a0b9caad41bda42a0d5c013897325a217a437381ab0cca06f41df82d32fe20b9ca919340837b48541ab802727922fc20d5c5e90062007cc1d8a190791069635381a503560efc5838661235106ae0d58b07059a4d241db869907962afc98c41ab85520696afa952a83230c64534413d8bc2018ca1496430cad03ce2f081ab0177475cbce4079891a0032026c50124d100fe163974705f900ee1e791ee803302dc25f844709ad003600c8391009a006401d80f3001a28dc0808be8801b003403c8019009a1bc40c8811f027a02ec01f40f3801a03cc0c88079027a458a079c00d00321aec02690e5001a01e40c8813d232e1e4c3858787007628dc00c804d0de2168c31d803f0cbe350484080f3163100ee0d2803b001a006403c804d0de2064409e91970f261e344019067230a418c08f9187007e49e491290b2834b00ec026801920c601e40068191027a2fa4acf8ba48077064401d8079001a013400c813d034a55bc8318bb2834b00ec03c8019001a0134378879321e2200c0d2857d2636308c58c8953023e10dc7ad803e834b256c03c86a32e3a1c04330803f07322c6201dc019009a418c01d413d8032099413b9107007d00ee006801900f20134378813d007e4c6c01d83d12b36064201dc16715fd00360068c29009a0064006803b02022ffc0d2926b165906961e7846700f100ee0068993149a00ec2be8c5502af444429189532da60c9201dc019009a1bc403c800d007600fc0e38b2d26362ffcae28212807701e400681910076595459640bb8cbe21d43d88825094a0ffa03cc1bd01762d3c00c800d170201343788391023e2dac01f865f00f2085c2e585cf0b02141483240bb8032418c026407996d600640068b81009a1bc408f803f00f22d7c94d830b242101e65b5800d1702006402686f102024c6c5058aed00a612bc2be866523a5013600c804d06e606f403c804d017600642c386e5040a2dac47b800d17020e3c17996c50b2e3e4cbb791f7309246ec5af8fe7068216d40ab810b1da502ee00681a5003202ec1c88c28834b02ec0f9803f034a01e432f822b041e08ac0c880bb00f207cc01f971d0afe022c51b422b8032443c026420f9f3e308a0f9c019040e013205dc20f007e197c107803f009a003405d81f317fe0d0403c86a304564874be48f31149a148c203422b90ba083c01f804d001a02ec0f98bff068201e40de836f23321bf4596420f809a003405d81f317fe0d0400c86bd041e08ac3d883f907960e3c4508c448457003405d8bff00f21a8cbe4880d149a067c798420f801a198410f8b2c83e7013400c81f3040f18ec3b141f3834a064403c803f037f197c43a971d0f622094b518682834b00641329107037d02ee12480798032003462d8079045600fa03cc191003201340f8865f001a316c35e827710ea1dbc41282b3041e19f2026c019072201e40268c250176069401f8a370afe06f42c386a117661acc00c86bb0cbe594c3328726817701e400c81f3007e18ec05d41f3809a2dac3518bb3184a07cc5f489911846197c32141f3878201e40268b6b1766256c6128455184615ec0f99683314907ce3518b192af255c2029c05307fd06fe0f9803e834b01e409ec22b003101360d28019027a07c403c82070f1e06fcab7804d007d081e1e8926c837f069409e844503e104f60d2813d00f21acc1e880190d76512c1fc80150f621ed4332870b037e00fc31d8316837f48742d38682834b2f140c881a5169e4df4b8e8ba520ba15ec0cf8bc2827b04f432f81a4827b01e413f86b307a2006435d863b2c26199418b407980320e4400681bd1792316c61485872895014e90e87b0801b04f4006865f007e113409e800d0cbe00fc103821f0462014c0df8079215106fe00c9063184901e600c83cf20c601e2029c5db037e014c85441bf97d20a5c51b40538b4618241e78a2d07fe5bdc3d795f317f1003600c8053037e1bcc12f800d20fe2d7c5058297824606f2006c1bf0cce1abc09e800d0c12087c1d39177079644a20dfc1bf04bf1a8c029800d0d6a06f20dfc13d0c1206fa029c13d0c12081c02981bf837e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f9a076c0330cbe009c48092d10686020c5b7919f1072419c3539079018601ac1658b61079e3552061c08308ad00ce353803317225fa413286c7107621043c1870b2caa023e1088af080671a9c0198a5d2fd20994363883b0f1e07e2019c0332caa1a9c22c808f233e20ec41c878f2a5a093c1b18b10811f0024041807188b25f3c36197e927564b44a0596d30bb60b4cb7e864b24c2003414180f68067020c3618003006626d49688343233e21140418c3900d65714607406ba5a200c400f96d32c6a0b2421e980d06ed00eea0683bf059a1dfc2af95b5245d00ce04181bd004e2f62004c0330076020c0048bed1476048c616403b8066002401d8a0f16c2048c5c2403b801200cc01d8a2f2ede294201dc03b0d4601c410c806b08be0ce41e7879104ca5fa4632406b96225954607403b843215fc351865f00765c7455640338012020c61b81f102a600cc63b937d15a900ce0f880830012054c61b8a5b00662f5c058989b18f2467c1038c7a80675714058886518f254942ec86650cae0aec8de40098066030c0048ad503e2020c61b806b18ee5a54acd406b83e201acab795fd04ca18f459c406b810630dc3c787b12d2a0fe2004c08f0afe030c0a48083036e002455c971d071a30e410f8b1c80130cdc35186b30afe020c10c83d12b2a01c49f595b1031e4b0c8f391410f2204dc09a87b30f6a1ebc32f85890b1601ac12382650f3a419c81d9525001219bc33c81fd303e03b415880fb013a084c1df82ff06020b1419842139676441c59e41b781062dbc0dac0472895030e0a4808f0066020c5a98bb717ae2a7c4ca87b10f6a1e3c118870b17b24c14061800d2c562c0a0a4c08f0066020c0a48b53176e23645eb8bdd132a009c3d8989517b21e3c33080c31605052604781b5010606f40a480a503e1052673b88450f72020c0a4899516dd05260418148836b06d4041808f187a2e5463d8219132a0da43d88b3f0f1e08c40618c7e836b023c0198083036a2dbc61e8149176d06d654f8adb15aa0f4410c9454811f00cc0418a0f1442023c52f8149814a06f2047c083147600cc5108a0f14b627ac1e8959f036a566c13289fd0c7a2972019c08f0066297c52d8149292627f44f581b5941e020c51d826f037e2974982838100190616982800c82930f2c0198a5b010628ec1fc87af20ce466452840338106023c1a081850292259c51e8b1d29260f2c1f383e926920e64c76905f18720074019921d1eda21749ca8c3a8293023c0c28341036e31ec59c86bd029250bca878212829306dc1248c770cbe023c0c28b39136206d4351808306820f2c1f383e9269263b482f801d00663db463c86af0cce05248944249811e06140db8b3913620e620dbc1b5011e06140db824919d20e62124cb3f043215fc1ff87b710164c140068507246e16ea0dbc57f036e2cecb8e8a7884270e3c1c141b799d20efc10c857f0682020ca499349059a0f2c1f383e907fa4a7c8f3905f042600740198f6d18f906d6047818501060d0448081f115e22dbcae58399059a2e441fe8212830b020c0c28b9503e22dbc10c807107fe1a843da8b910e164c14b15800c830b198404186a3036a061451e857f02ce31dc22c8f6718f227645358a26830b020c35181b50cc2203441281850ec606dc61b8c390c82073e0e8800c836f198403889d92c2a31da0dacc3d00e231ea0c2c0832e3a059c55c408fa33e20f441d80830d861a7c37b808f030a06d411581b7147a27fc0b39530836f48748f98b3a836b020c36196da830b283c52e904b263627f2047c0830d861bdc98d808f167227f41c38b30811f467c42287b910821c2c041808f1476296cb5282a8811f023c8cf883b0d3e1984be4408f8bd6467c420870b0cc227641244083811e0e440c2919f107620e4353878f036e06d404181cf1672412c63b84592a5a093c1b8806e84835e6c58841cf836a0e440c2808f0482176c0b081ce8483023c1b88083036a0e440c2919f10761e3c1208b3b2722303a120c083036a0e440c2932d2f5d08be1b886bf2182597494997b529d2432433286752a2e0fbc2c083cb04824644196822f1ec64c2c10a97a306e9020e0da81b7011e0e440c286a703e22bc414b98590cca199c0b08b930106193435f97b4836b09fcb1e81b484ff06d40db808f072206148cf88410e1620ec3c781f104fe1ba414b81b302661e54be38c76852f0dc4047427fa33e20e4833883b0f42519c9ca866518f25e741b882bb083d06d60478391030a545c33281b7233e20eca8c81b5243a48e4124cc79050631da0dac08f06e206dc1c88185233e20ec3d0878f247207c452d8151036631e419c81b52b8e5e72118c27710e908ae57881a9172106de0478371036e168c1c88185045654749df813304ca08c4370857f10d62974bc78a2684630e440c281b704564efc132951d0266467c41d921d10d608c452e422b8722061451783871805071e141966a836f0e440c2827f141d06160db8185078626f4047838b11bd06de63d81b71826297c0918c68836f0614bd6808e830b2cfc5ca818502c22b6c13781b7038a192c3ec866718fe0f6c0998434836f06140b08b3f15b619845ca808f0d7e0dc460997250f265974860870b219250b433e4185967e19845ca910d011e574438090f115b65c941b88c12811f0e44886822b172a) (q (ReplayFast.packedGroup 6 0xfe41e59493079e303a036c009089a01ae017919f108a1ee441d878f0016000c0368b1d07fe0fe41e5806b0012085c57897cf069e465c19a8b1107820ecc169814305820a1c592406d805e002c001919f10821c2c41d8783042201ae13281c68097002c2f580030016002484086f72bf60022005c02f009638fc017804b001601ac53c904b151901ae017804b02322ab4017919f10761e840048a8d00da5474022c26500e5002e035802f009617ac326808f0d4e002408c92390016099483b843728ea1124c1a83fa8017046416b865f233e210438587730d4e0f1448d80b727ae10346d894072f8e251c0058f21008a07ac337947080d701ac046802f0096023e2f5800902323ae40d4824104550236025802f011a023c480979b1289023e046808f005e012c0568009247217840e082dd2c7207d4a8b408f805e012c353800904ee5a0483b408d805e012c056800919d24c24ab682c9058a065c0ca83de80d700bc0258b932f360464608404b811a012c035808f2a262e4a047c06b005e199c04680850d4e6164578408d811a01ac017804b051e5cb2046c06b005e012cb96808504ca023c588837123062c0a025c08f001201ac75c8085005e012c04f8b1106e22c0c0469182813f01ac004802f233e20ec42087830e160a14abf404b801a012c017408f801201ac75c8085005e027c047800d009749dc025959715e1023e017806b010a027c8cf88410e1620ec3c1972d04ca023a04fc00900d600bc9df808d84ca55fa042c44d001101b60178a8d277e2ab2035c06b181e01b41b88bd916762b5c01786a70d8e20ec3c795fd172101b60358c0f06e22f645c8802f0d4e1b1c41d878f00125584a4c406b97222b5c017806b167609bc9df406b805e0024019d19f2a3a4efc41d813304ca1e84036402f801200cc63f844d167e19844de85db005e53aca89845315b609940e28afb00d6199c33e8825104e1e3c3b882b3257e02cc6099197172900be0198c7f0bb600244de808d0c0a015c1328085182600bc0588c3d0dee027c0598bdd2b3e2e52059c3c106824b9c1d992f305a2065407540b18012021460983c1006631fc006844d167e1984847837118f62f745ca850715b6356cafe4085806631fc04685db0c0a09940068009089a2cfc04283c5211e31ec2838b950cc2356c8cb4085806631fc2ed808d0c0a0994042408d8066116463f4085810a2e52035c50b2f8500ce019806a810b458c61e406b904a197c004806b202a209459f808d167e0aec5ca872915b501ae21b806b1826070c5ca406b904a26f400483c100d60214058809d016602dc2668b3f01724f9432d8dcf169609e205cc4370576510c5ca40b1810a02e40178009078226f426a80c327f203b416880eb032a02c4bd540ed8cbe020c33e40c38efe2cfc260802f137a002406182d30106213a061c3c101861bdc83794db21dd030e1e090ed046e065ca0981e8817310dc32f8505099219ec2e2866525c60712042c0090cbe405459f808d05a653bc33286672852071403196bf010902c61e082272a3d02164de800909b2447c04292e707960f845ee8c3d2be22e52046d4ef0107199433381d280d700241e088250cbe01ac00f801d1d92515c05988d500c2141414e819509ae19ec72986650cce0b440e9406b80120f0441285eb137a01ac59f949127ca373c1dc819728d61994427406b8cbe26f400482cd27ca373c33e93490cca22a2019cb9504622b6a017d41b001300cc0468adb137a4b440588c1300121b940f9401580d6000a004c033011a26f400492d1003e03b456d8083002a082498d80b9167e00bcbf485df07424764535825e816300cc0468a5f002a03b4058937d22c60714ae18c7e811b002483180f7153e03b451086f1002a02345ed811f17b24df40b38ba926362c0a046c00920c603dc54f80ed1442005435180c30cce023433e93b917b229acb2a8b0281f70f443c6878f20ce1ec481c94c481ef03b41e880090de2030c1fc944b0f6a160438596bf0b8d0056076800900662e548318b530de2240404186b3002a199496881ab0dcd03b60418b6f001200cc61e9063176e0cdc076800d224230ec9828c3906662ae2076c08316de00240198c3d20c62edc19b8ab901ee30e419980ed063e30ea07bc0831572020c0048033187a418c5db8b6f0de2047c61d81ff163a0e9498d8bec81db020c55c847f16de00240198c3d20c62edc37889670bd608c432386b310ba54a49688209035619948c886eb0b026022061c0c301da197c3308b3a81db002406180ed20c61bc4041811f0cc22c0c58e90b9167903b60198661167d030e01980090106030c3788c3d172a26f432f8c7f07320eac2048c1281874c6c01980090106030c61e8bed20c62edc32f8c39023e2ae41d28c3a818700cc0618c13006603b40e28b950162297a076c033137a197c63f85d905b1030e00485a320c6595432f8b9114ba2f6460783cd18ca1ae4061817918fa1aecae295390e4d030e004906317b20f345c8844315ad00ce04180330bd61b0c00180830d4e00cc8cf883b018608c43c7883901da466c09985310a36240c55c919f1072419c87b40ed80661a9c013919f1076030c32f80ed25a20d0c0358231155903b667198e6818700cc013890125a203b413280fb172603dc06140fb9c7e00ca07bc343054a) (ReplayFast.packedGroup 6 0x4fc29786970132051c349869b07ea53ac05d82cf059609646f7885b02b6000c1c78d1a81770fd4c3092b305450286b69813f1cce0534b63408f87160f8c20a4039ada6114401c4071814201ec03584590d4e1b1c41d883d0f1e023c05d853708b20af400497cf31be099434f8133104207cc1de92ab06aa01c205dc08f00d61b0c9d597cf0d4e1b1c41d878f00f6637c97b864b0bf6028413280bb026650244108355143207cc30c83bd0cc20b6c038c071034d02ee91d806a811f01ec13280a100d61b0c22c93ab2f9e0af400486a70d8e20ec420870b0fee1e3c32598df011e1984a1c800904ca0d54170851d15dd023e3c1869f137e084404740b9a82a13ccb1340b388b2003487490b70c290286c55806a811f27d4a6089f680f701ac915965f294d01ae05380228087051498f98d5046a57a4b1993af0d2e133402d84cf03c6196c89885c905a615b2011c023008630c4011804317761ab4006806b187e154c3628839037a54fc004819f22122fc2035c02300862dcc006806b163e2eec0de81ad0d5a25b48cf9183125a20e413d826b02661f948888c31001201ec2a885450a4204ec23182290e6101ae0118043177657ec0de404380461044011800d008606f45128b5700d62eb4c4d80b30d9501ae0de8bd1037a1544205883b0fee11840d284b503021a949ad80088087008c00683c700861b2c41d88390f1e1e8483387e5242a2d5c5e88305175a19c4004970d2c1e288c5f14043abf607ea011c06b00464ef40ab402380d6010c01180ad001a023c37a823f0b9e52548fe80b10266028449680b38aa22f42058c6f530d214da050c0ad0d922c1ca958661234d023e056806b0086008c00681fb015a4ddc35395310012023c9809123168101ae11997f71d7201aa047c0ad17a208345ef406b815a07ec361804300460034144864d014200249bb859721be56e479a4043801a010c01192392fae0f0c9ea80ad0d4e46cc004852300d653fc102406b801a154c03586a50ef60f5c519406b801a154c365883910761e3c9e6910902660e1c0c18c0680870034011923907864f540568bdf125a467c099883920ce1f940fd8c6b00d60024b07970d0cca010a035d10903060542021cbdf19060634a608150804702b4006804303e23ae401185511711010e056800d1216154c86f802301420022011c00d015a010c5ab86ad1426008c099948300d5008e05686c30c9a388c04781f10dea46c42828023219a2bd2047c00d21be00243cc845a80d72e240f885870499010e361808f00d6013c20c805102d605cc021408f82e201b6326805080d71b0c3268051015a62240fd404387ee388c77b8e711baa010c0dc80f103de0454900402f8b2a0674bc3400b83da02ea004c06b016201b4006802f0016002404785052546141c61b408f816200bc61c808f086e2dbc01780b11572197c13b967681630e44005409f89620032039c1cd289901b60059305005e002c004806d013e44841c880731875027e0058391013e01b40178c2d186e161c35885970cbe002c01789670012267461d863f01e6411c33286730cea438470c8efa813f01b4017800b07220e3c6168c3723c6161c4ce8c3a80db00bc0058391187100be047802f00da11645c8408fabd20022046c6410c0101b6017865f00da19f44119067011a07c4a508b84811b00bc005865f00da19f441787b923822d84080800880db00bc0368b530016418c005802f0cce2e4c046863f001a199432f85eb07ee07c42838683105e1ee48e08b61031a0cac144932d04950236017800b0cce2e4c33283f700120234935818d03e22d84bb78b84811b17ac0bf406d80da00bc0da406d801601bc004402f801601b4004808d005e01b40478c1f2ae5023ea25806c811b51dc2c0944a80e74a8ca3b85050b0251ca036c00b00e600bc004838f011a002c1c79063001600242cb8ad5159655cc0368feb15b215348f1800c811b08c40bd87b107fe051403b915a80e7002c0178009153e01cc95185050cbe0216118936680e700bc54f8277037e2f5a036d681230100be00495e900da1164017406d8012002c036806fa63e1a6c3789633046a1d94a3b8e2b0b4101b60359377289501aec558008805f00bc5ec404b81561dfa017c02f009601ac042800b030a002c1c78b390b2e2cc491b854d1fd501ae004804b16760f1c4da800b0d7a0fdc05b81df181e2c24c1c82cd292652bc0aa91f723760c54198929d278651d47648ca127a64c34296812c809700bc025806b18fa2b5c33386a302d260aa035c02f00960b5c1fb800906562b5c144826f22c6303c1e0834100c616849bb8f128097012c00693050015012e035806d07965e34025406d80d60b5c00586bd07ee00241958fa3079e01b41e097ed06824bcc1d992ad294e065c16987da80d7002c320863b001a012c1e5806b079e01b60378381155901ae005863b0682176c1518c4480971984b3d872b0a0e199c63c402fa0c6002e005802f009601ac54f9215157101ae017806b0096002c0368bb71cee20ec3c7800b00122dbcafe844d163901b6017806b009600248cf883b108221143c1870b0f7247040368ba92db22c0c108826f16a501b690a802e80d7012c03580a7005d01ae0258bd9005e39dc4228bd90016481c61c404b801601ac025802f233e21143dc806d1872))) (q (ReplayFast.packedGroup 6 0x6284c70407787ee000c0488a69010e01dc004409181220fdc0014091835a0242050c087192a310a049c08b010e310a045ceb9011502464488a6913aa024405b957b260e489c21f82c9254a5812048c14514d1023e75c8c42810b066c1668671241a210c72f83e0807b00f4571407787ee15740d68077183a0b34041808f010a584a043c08707ee1a94001408f87960f44a498be4811b174497c408787ee3074a78808707ee53c41fc40878f621ebc3d090672dde07142f0852322122f9435f92f9066a31cc1cd86b103024d1437740858d6231ca03bc009072a29a42be831880df0034378940f0b9e611c1ac8130808f1854255800c804f001c0068027185e141c0378c3116da197c0428ab6804f01bc618800716da2adc13b82310ede009c144832b057201dc0068f1109261244c798f0f08ea3c22013c0470de24c6c013406f96da176c4b082d9008e2c6c0378c2f0de2047c1b98bb5156d01be0378a390afe011c98281ce80df011c982800d089a2c6c0378101204a30bc004857b03a22db2037cb6d089a2c6c037826f156d01be5f591970f261e1c385844d04222c6a023c06f186230d48cf8047107501be61a800704da01c2026c2830405011e5b68231156d01168cb80452335009e13b8beb2f36465c61a90f1004e28e4bf58437008e077400440478cbe1a842ae92ab00de30ba013c027001215f4b8e402797d61174bf54007800e009c88a8693134e1bc4b2d96b8800f1144af4800680730fb412a885717722ebc2c18f6e800f009c1c891150d26146c4d39117260a00e4228804d0db2478cbbe86e50296023c00481332452001c02393770e0a37942e98e950391001e04785970012023404881f1000e3c7c0eb808681230fb42cb809123ca3f32048c3ed1f9a3c7c13b8bbc811f002446c857b2b9654c451388b714c5023613283ed011a3f34c7a98d6811b52ac003c3ed1f9a3a9c00391ed23ca061c1ee404d804e445c88a869308a2013436a86e52efa052c2288027222a0134bbe835f134e05c42598525246605940b78391222e165c01c83ed245208546f48dee809b009c4d3817102ca05bc1c891170b2e4454982803908a211fc31f86d32efa5914373835f0a0a126c04682d726360fb4914804d042a37bc161808f01224ecc17b82f11b51024634b839f2861023e1f68d371a2e32ecc658d28811b009c1c891150d2e4c1401c828907920e7cc4e408794e603249618a00804f269c0998027011a00e40488093010e5bc4b128e64810f024c01c80270122029c2289673134e051c0508299096a0234297851b0266445c004857b010e023c2b187f921e2553a043c091222e00242bd8093134e02840998039014a021c580816d1539024e04889a7004e07c488b96732b961a7c228814701420a6425a852f0d2e1a4c28d8009008e41f416f866105b64692048c08d2ce6009c88b8009007202440f88a1716d2088c5ad40918122445cb3980272ba211444d3814701420a6425a852f0a3604cc0048c21012653f42b14093804e445cb9e409188a259cc4d3814701420a6425a808d0a5e1a5c28d8133004e445c00480392a2646940e2809104ca024c1aa878d0fea0764829815081431144bbe835f004e00e488b8451317214bc34b851b2ce60b2cc1d865b0cca12d4047800901425af4ae885630ffa218c37540a18012029ca9885630ffa218ca3e4027ace611444d385110142009cc5c8160804f11444d38133011a1444b3985a3007211fc8d883ed041e0e4c3048bb11f923f0c7e580270ab61fac3f787c70e2a0c9cbd28fc51a02127c7e74027804e06f45d6951d16ad023eb9e80a726ed0236b39911708a202344d381610a5e1c5cb1b85270299023688b84512efa02341de84510295023688b808d2e7a165cb6d803907260a52046c451222e00e4053808d26364c3c047951303ee0aac1c9919f04ca001c41d834d0f1e05641aa408f837a54c49bb8a2517be2f445dd82191269023637284512efa07cc1af407f8cbe26fa026c00926ee01fc38286a10afa197c9c1403988a257a44a989a7027e14bcb6980090266051c28d86930d2e1a6c04c83f50072539426884b5097a01348ed865105a60b2c12c94eb0e0e575cb22945d00064b7c1c580df288202ec150808f305e466c0d9963920f9013601c94e5134e051cb6984510a5e04fcaf4946b011a1c1cc62804d096502364d3813f028e114401c94e50a5e1a5c04c86930d360fd4b6989532c6a0234b22817102c60a8c68d40bb944e5744ae597d92a610236057869701321a6c3498de9259e4acc15283e502b60bdc68d8389071e05bcbb585c90ded00e64d3813f08a214bc34b8099028e1a4c34d83f52bd2144c01c95ed09963baa01cc511134e04fc228852f0d2e02640a386930d360fd428d81332da6254caf484d7096a02ec1328251011a63acb1a803907ca056c68d838f01861b84ae895cb2bde54c2061d2df0012023c0d983552c72158c83e865f0ff250dc0c8408f80121e343cb87f5108a158c8cf973c8073269c09f80bb2da61144297869701320234c7581470d261a6c1fa825328d6094426b85131ca634ac1918c45243e00e2046c9a7027e051c228852f0d2e0264349869b07ea094ca3582510a22142c28989532bd20a240469513254e023c061905f01961bdc08e40c381ca631a05dc451134e) (q (ReplayFast.packedGroup 6 0x1c43619293014e018c91c8527000e193421982bf0c5e0fd40f380b52b9a135cbb9865105f6017429b40a7a526178435f869d0a36467c41d87f700e200743618063014e149c00392f908660024057953101760fd40f380c3016a5a7426b40c380e200749bb40bb8c9a0afa057c3c7016e0cf2053c5e10132035407282c7259d01c61418070814b44ac5fb4071aa2601c203ec5bf001901ee003807080db001c0368070808b0114003800d003a01ec8cf88410e162b3c2c398b5008901ee03d919f10761e3cbf4826506aa04cc1a7868d008a116403e935931a6002203dc007008a01ec22c800d0aa6168c86f808f84c2002203dc01d15210136003804c808b01ec022806d800e1b0c136404d8c964eaa022c07b003a2a4456e8045009a0dc4558404da33e20ec3c786c3233604cc003838b00da520a022c045003a27bc548919f108a2aec02695c51561013600e8abb00f61b0c001919f0f561c22022c07b003a1b0c0268a91011e2aec001919f108a1ee441d87a10f1e00740228ab12ac6524a047ceb9011d013603d86c3000e0132047d19f10761e3c00e86c315ba023cb20814f06d9023e00e8add00f607c48cf883b0f1e0dc42ed98d102a101ee047807b15062a14a6994c1152501ee54b800700f60994a8d834e81430074011408f811e32540504023800e008a050c01d03e2029456e408f8142023c00e88b9060601c2052c0a51541028604780a105da29ba050c5db0d5a029453691a504ca086a047c01d1546007490a8aba81170be408b82fe80ff4d8c7b64077a6b2002200ec077014e467c41d808b0bd6007413286372f7604cc21b94af011a01fc04583bf0682046416695b5041625e4c76407f8bd6022c03b801d233e20ec13297bb086e0234a57863702663bbc03f408d81da4fec05a828c80ff00248cf883b00ee0074132878f232e02ba01dd77d0a650076045808f007617ac045808f015a0284053919f1076204c03f851f0176145c291801d1eda030c32f808c8177023c03b80a1233e20e4833883b0f1e1a7c00480af232e09dc32f89bf13d247844f240af80ee467c41d869f0cbe08c44df89e280ff01dc050919f10761e3c34f8133027e18dc8cd851704ee278c03f80088143022c584808f800e1b0c2f5864d011601dc053919f10821c2c047800d05ae0e2c790805104ee20c4174865f0d064f942388505284a0fc2047c0070d8617ac32680a707163e5200cd64900320b2c0cc803680ef029c8cf883d011617ac06f80eb00ee197c05680a101960024076808f01761784295935e815b37b4bf1408f8186022c07684c30cbe467c41d8813014202ec2959799011901de07580df014e022c2f5865f00ee0efc0578ded05d602b43f0808e815f037c0458077077e03ac32f80a7233e20ec34f97e3015a60ec16583430bd2098c076866525660a440048963137e2852056c65f2da6022c05d801d068a02bc295802f09864d3c2b38f6d058e4b6445980c32c7e196203bc65f01d6037c053919f10821c2c04585eb27aa028404780ad016a03b4146807681db0b2c3f040778116467c420870b0bd64f5405080ad016a130ca4d865f017639bc14f802f269e5f447b68077058e610c96c93a1250d02b62f5808b27aa197c0568031295e633401740eb81be467c41d8813011617ac1e380b71612197c1328be70bee174421b803f28ea25e495c805d23bd037e06f97d70115037e045923903e24f148cf88410e16197c3538e3f188e037c582980b001a1994283927481bf20f434f92ab0011023e004919f1072419c41d869f011d032e34f92ab034d030e34896f6815f1a7c8cf883b0cbe028441c9067015d02ee34f919f10765b4c41c906710821c2c01b80b5015a02be004808f937e023c50440ad89865f7426a86970a0a5e4ca3d402f803a130c737802f303602bc89740a1a33e20ec409808b059a0efc1a095b52aba0ee435297d527ca63b482f801d1eda5bac2e895572951022e22b80ad0716022c05d8e3f14fe030c0458457015a38fc53f85eb233e210438586c32f8e199405090328187115c056837120f6467c420870b224e5e7205dc5eb0d860a2479080a1800e1932049c5730011022e1458665233e20ec33187831026022c2f885d10cae0aec827408b8bd6115c332919f107635640d486630d3e09cc71f8a933016002475c808a81234c94004408d8a464ef49ac851f0e9a10dc6fd808d0bdd023e50391e11419022e4df8a0080ef471c99e82f8807b022c01e8077011d00f60488a69007a30745cf86a3012600249278c728127022c03b8c43236200f44a984c928dd024603b8c43011648e4bc8408b990a2e7c351803d183a31cc0458009012220745344091990a31cc045800901222e7c351807718860f140a280072f2222540064091990a31cc01e8c1d00ee310c09197d714d1022e6398c85007a3074049812314d100f663980771886022c01e851d0f320022045c0912f2100f604592df00ee310c1b88be518e61ac401e800901423214bfc85870e02594c3328b9f12ea511a01ec08b14d215f40488b4700ee310c1b88be5007a2e7a045c07718860dc45f28091168e022c5cf97911d72576c01e4091973e4b7c639807718860dc45f283370d4a48e400482cd0d623214aed80870cca196425a93190ba224ca043c51d29424dfc42e81810fee) (ReplayFast.packedGroup 6 0x124400641a58a0e00320d0c4830019067e249800c833b1194006419b8a9a00320ccc55d224900262ba8008832315dc00441838af200220b6c4c300110586262800882b7131c004414f8b2600220a4c5950011050e0cd8008817f14a400440bd8a560022055c21708490266be798de812b0254055408fa52602f2005c00b0555021e2138422810b34e400640678132286202dd7e514350116bfa89ec803300bc04392df0032011403380850bc2053c35284c32936378c08085052f42438c26a80f900b66202042c02f010e4b7c00c880d104a0522033c02f010e4b7c00c8045029e130cb8285051bc5006600a804502860214080808f0cca021c00e802f016e130c9fd9705086e141427b85c502d2019c00c867b104a208c40987a120ce17dc2f7826504d2246c08a92393049023e00a83c7008a050c4d54045828601140478015307655ea047c0450012021c96f802f10961fd405f866702d2023c97140bf805e021c96f93b8808b1994004808725be0074017804502d202fc357965328e64604a938014808b199402281f10012021c96f802f028619cc33a812d0d621634b2986eb002a217443082390fee1c2c19f81810cf64d6c28284b52e090116004808725be00bc2bd8585101a212c42e87f5289a05a402292e3096a414c096414f8cca199cc058168829327640b440bf8b1a04b2047c4b52a8e04b2043c1432ca100be0a180bf035a058432f801d0bb60e64a738087011e00bc0f840bf80f6058432f80bb889a0072047c00902021b8432f8161003a021c22681f100f648e408a83cf30aa04b2017c4c32dee526cb7d802e810f05840a1865f003a0e64080844d010d01ce0f880bb000e02fc0b0865f003a1164039808e817f001c0f880bf08b20984004857b025a001c006854d105902fe0f88007001a141c00e947302d2178405f8309001102fe003800d0a0e4b7c69f812c808b19940224087810e01ea05dc587025901ce226807b00e60404043c123025901ce00a82cd0106021c0964045a94204b200ac015000e01cc949806325a25b4c43e90c9001215f405f816d029e052405d804482931b84ac7885d10c21e8438593e90576020c33e401582923254039929325a20b4c1a38067029e00520abcf0b30de368a039c007001a05a40a7801d00e600242be815680e721f40a7801d02d2056c004857d00960024003800d0b1a01ca0add3bd030639b4b7b415782da01ca076d2e302d100be076802f006d053e0268459245609942ec97cf057a002429b98df0afa04cca04811723b201ec04183da8293053c47c8148829f05240a78523277a1a949a78183034224320a7c01d02921b840a7815b02ae09dc22e8d40831f402c29f8e60831b3e6c74985611f41054e1d1800c81df095c218407da46601f205ac1f1303a054a01dc3bf03e6026c05a84cd006e00ec09080ee830b0e5c006403da64e002200ec01d0079020e00e808282ff0074c36417b803a5ca20bcc01d0851003e00e800e819b0074066416d803a615a0b4c01d0389059e00e8c4a82c700741be4161803a61f20adc01d2dc1056600e95d882af0074adb414f803a59e20a6c01d2f21052e00e95d282930074ae84143803a245a09dc01d0aad04de00e8bd4826b00746054131803a31ba096c01d1719047600e8bf4823300745324117803a280a08ac01d16ed040600e8b6881f300745ad40f7803a2b7a079c01d168503ae00e8b2281bf00745f040cb803a2c5a061c01d1615030600e8a42817f007451a40af803a2cda053c01d15a5029600e8af8811b0074540407b803a285a038c01d152901ae00e8aa48097007452c4045803a28a201fc3af2a6900ceb7480088047148c004401d80460114226804b008a008c038801d078e02dc584803f295e0a34030805d011a5c2200ec071233e20e483380230096011400e8eb900d600cc60d81512cc2301a035c071003a07c45ce9661171100fe2f4983b059600fc0e5404b800e01141e0807100f601ac1b897ed014a0b3402580ab2b6a52bcc1c96eb25723b2413c40a580f601ac1b8841080f701141e080710d86176cb6c80a505c6192cc3d868f01f20c8c71b4045800e01c4361864b275601ec022919f1072419c05380232472007403897f30d86001c0068649314e02bc05f950318d6448c2c0932b26ed02fe00e8465070e320a057c38b1fbd029e011923900e200745338a552cc22982022c01d00e2029c0228c41017e30c2022d19f003a01c402280af3136306c60380bf80e21b0c003800d0c92629c2a88465205d02be00e8c751465029e03d802329260f2c8cf88450f72007403883f9242e3102036c04f21360302022c01d00da284c0388b9d00f6467c42287b90046485c1e59493015e48e40f883871711008e038801d004601b457a96691739008e053801d00da02fc011801d00e201141378b450d8619141b890c1000e0e2c00697772abe2cca05fc071003a4efc8c180bf2cd22c1c1b88b14817f2f8c1b88c1a814f01c4361804d000502862f0809901aa039416892ce80e3029c03880a0815f00745b991c116c9029e2f08099014e0d141a1869b017d029e00385e10d7e01c400e86c3014e07ec97c80c30c9a165c82340a780c61afc21980a70bc201c436180030c9a02bc1b882bf270d02be05380710d86000c3268eb9045d029e2f086bf0d3a)))) (q (q (ReplayFast.packedGroup 6 0x16042c68090808b10fc02a403d8266070201dc0030017002c64a80710bc200ec01e8023009606f201ec00b2472002c64a8045001600f42c680a50dea02c483f80ca808b012c005804506e20054058805d0d4601640bc4045808a017603d800a808b011402cc03d0016163408b4045802a002c058804480973ae40054045994601aa01ec03b015e04b400586f50162198401e8371026a4ed483f8014807b02bc330812d0d4604dc19b803d026a46d475c804a807b04b405890fd0066005201dd239001701dc005803b008a00f40968131026e05fc35186430cc2197c05d80ae807b0114003803b029601dcb5e807100ba016401e80df07ae563c8ba885d02321e848c993e903020aec19f93f30826420202ec1f101f2055c0cd857b3009016603b8045000e00ec0a58071007a037c079958f10ba1e3cafe80f6808b001c01d800b00e2054409a803d834a066c2bd81c32c42199425a92e2807701c4007c0630241002e03880330016001c9db80070bc20b34c1f8379008a4f9498b8dcf00764cfcae6400b80161a443498033007a003c3518072807b0ef4038814d11ea48ac0f98286801f00cc00a8077001e07c401e80f2801f001c0198015001e06940c2400f8066005402c801d025a02bc13e90bf22aa003a02cc00b0d221a4c038922b2756026cad6861900cd003e00e8a4100e5002e019801500ee01c40058059000e5f3c6f6864d001d002e0a686612a26002c0c880af01e6262c0cd813880b300cc00a83bd00ee01c40038059003a059c32690bd014207cc09e8063086e0a9c02e8e7e80b3001c0198015077a01dc03885d92456026c14d80ed006e23d402c9753138601cc00585051daa1a8cbca407780e2001c9db81272456116402e926101320e2c22c8007013e01c491586bf01360a6c42d862900ee052c7ee8fd7036e342a03bc0231cd601da093c0070c9a01c41c580630242052c5f98ff08243008c0b6812501df05b40df40cd833a600a038c00700e1029e292852e80e3192c9d58169003a01c400a865f037501c60ac816900e200640198169003a174c05390b3038a267440c8e3102f5029e0b480a701ee39e400380cc80e300742e98167029a01c42f895591022206400a90670f2e00cc8cb817b289903b60a1802304ad02a6332866701d9023e0b693530bb6196c18e8605032e135c9c4803305010206673818280ff334c66881b9199d018694382512a01017685b80b909a100fe01f808106824d24047877f00c2048402e807e80c3023cc1c82cd077e0204ada877f29260d049a4955d043e00fc030836b23ee4f0c05180ee80c3023cc1c82cd077e0204ada881f00c246e40ba4061811e1dfcc1c808106824d241df82cd2aba00fc093841700fe01840aa819680ff0d049a482cd077e56d4aae93c509d212dcb7580a300fd023e9e2802b059a00fc1df81f327ca5e7a040c03f043e0b349e283bf01021a641a4865b011e0edc0e8803b01a602a420b815b1b9d07461a3869b08621dfa047c2cd01021a6432b983f0cb65b3492b808f007646ecc1c4081859a0204794980d01aa5b2419198390cb200ee260803a839f05b40c1419782da1342035d64d00d506460d280f282af06940f8414380620d1c86c82530416105a062ca73018e03240628968828334b42b08d3081b7067c68240bf9b8206d464e40bd817a32640cf8dbe817b06e40d68c9a812b0254757819f198502560dc8094816f3de464b81ad02ad026e97b922a812b06b4662405b825a1d9c013403d81be0e3407b4033b15600fc021805b003a00f413e803317e6052c00382890c9a3cd2032c09b0305016e021807280af172c71592c8807b00fc1338eb9006600fcb2080f3000e00f40d28181015e066c9a34033828600ca01ed56d078210b401e823303c624f402d8063278a1b040a084e9006e163c215805680b74f1434c8dcf0896015a01ed3c5012a019488140338066026c06780d901b6037400d81911d721672019c3c10dce00cc01e842d00b602dc34d80bd076a0ee401b831b2d5902de1e0805b085a00242e1893d058200da01ec14f007900ce1e086e7012a00cc0b081910306140cbe5409587820b441dc83b70d325f02019c05b078210b404a893d1c52373c01b83b900664c545d140958dee01961138b0c80b702fc0ad8182807f0f0402d8eb9003602dc0ca8197039e00fc4bb806507ce0254c1c91b90662515c4c783a9293d019600d96c9231a01920e7d6d907820b341d996050d3610c44bb40b7a63e1a6c02d8eb900360f0486882c904410196032898e80b70b3405b941b27e61bdc201805a839b07347f14191828606420acd23902d2007405881cf02b242ea0e7c01d02d201c603887d90149045e0588c950cc2032e08b80cb234202ba058d495026646c429880b1084107367f385611d45072e26781e083934a240bb41c78a6208b4c04944902ed071600e82770032059a0e1c19b189d07060118530837b05b416a8183012600c49cb40838b0e066c2dc407b802a006464a810100f600bc0de845903ee04b4c2284b502da061c927954726fe1a143ff80830f52571a0dec019014a3254080807b005e4b7c0e081bd249e04b20e0c01528f106fe0118092837b1994333816902da4b8a006c481001906e6243800c836f121400641b5891200320d6c48b001906a6247800c834f) (q (ReplayFast.packedGroup 6 0x6aa01cc071007105fe038987280071d8c001417d8802000a08fc11f000504be038812e82f708ec001417980e20c3a0bac0712d2500460018071002105b6622800282d301c40ed41678a8e000a0b1c07123ed058603891e482b701c48dd415996f2000a0abc0713091055603890f4829f01c4aa0414d80e22ee20a5c07110ad052603897b280eb01d4001414386e6000a0a0c07123d904f69b780028273503c001413780e22ef209ac0712e9504c60388a72825b43940014129a4ca000a00dc0710035049e038925e824701c4b664121ac2e000a08ed45d0005046eaa880028233541c001411780e2535a08ac0712571044e92280028203439c00140f9a1aa000a07bd0ad000503ce03883c881df1b7400140ed8daa000a075c6d30005038e378800281bf1b4400140cd8d9e000a065c6cd0005030e35e800281831aec00140bb80e20fb2058c07107d502be03883f2815318ec00140a58c7e000a050c0710655027e36d8002813b1b64001409b871e000a04cc07106560a2478740218b0a31aa000c0070006021470f86d31c36008404c8e13035a32acc77804f213205ac6f8800101a6035c6ee853f038214c42e78d430a4e4b2c20b8e1d1bce16b4089409980e2008492e91f71bfd00866ff80711c1e387c70d81a7195606847098847004247dc864408fa60a000a013c071004d0236038968d2dbd0216003800300e2021435d8b790db21b94046804f00da63a4038832b1f1d01b60368288811b01c400180850d761b648568fe51a0e069c0d68fd31fb200ac00c925d010e42dc0e680e7082e4c7c0a2973900223dca042cfe5011a023c0428d06811f023c0838f8e811f0234b7c8088811b3f647f281ad1a0e06847f48fd325aa3e3a042c1a7225a3f4a041c385010901dea94800280df4e8c73582fa803349f400c40539e6633740d68f2a801f000c038800f00a601bc8318b4c80df01c4001800700a6003c03b80830d621bc41ab806f0afa02342e385050a1a023c42e86eb289a19945ba979d0d761972047c0710d621fdc90e809916e6023cc20408d80e2000c04186b10de2023404c87fd0fea218c6f2944d16e6047c5ba408d800601c437886e711e6023407480e72cba09c4c0d82ef0cb1023600180710de25b4c200806f25920394c238505011e2dd459086770cce176c046408f800601c408f92e316e61994a29406f800601c447986f100465c0c2978b7300de26740a7814916ea05b4b7d89d680a7014c03b40838b021634077407780e2000c00786f1004e020c08f8b890d42197c08d857d004614bc0378581289601da041c0710006009c0c990b900ef418c5a8406f80061bc42e38059899206fa029c0030d62003c378800700a61b842be802303825c0c02c837b02de499409485ca80a7000c038800f0de2001c037866500a501be00190630d6201dc36f808308b25c0c03780230a0a5b92041c6df0d4225645ab407780ee000c03886f10dce4f1496881ab0bd209c46f584b502da551c8ce94b480ef000c35886f1023e000ca3c86f10236197cb098af5079e4c6c5b24059800601c4332800f0de2014e37393c500b1003e03881f10afe001c007802700ee0864029866117125954577400f80e207c42bf80070b0e066c047821901064f3c4038809100a1fdc3f3906729421994007809926a6196432a8647274e1a64348809b024247dc1218ece81371ac406696af16b1026625a905102d9003e33281f10b0e15fc9719601001d023e001807103e2066c2c386b10afe0694091888f03865e242db8b5d16ea19941e5880f05260eb42f087b9011e2bac53997f11245023e03886a116e6588c1ff408d8006191c1bd8075206e41240b881ad1a750216b59800280ef01c403b802680f706e492d4077834a425a039c161012501c61c8800280d705046624069a02e1584756406583262f3c0718acc80c7018c0328d11034e3ff2032c1a1036e3452031cff91a1e06b47fa405d8656063202dcf0d1be63c446c68f0b19aa41b40b28e48809b1a5484e403f93de2aec56e8aa32b2a2a4201dc17102a500be813903d035a34c200ac0030daa1aec0a9400b8046060c264852e8007000cb2a800b005e03ac330800308b204543518027007e00540be884b0ffa419c038808e8067025c032402f805e000c22c808e805f00cc33080030066116401780af0b1a07dc1329685018600eca5a806910b900ee001845903ee099405780070dc2199433380a902d212d41839547011a0a44c2840338076002c001800708b200cc00a805b014a4d84385804d24560cac93086830a0a021202dc03b00b60172026c04d0005016e0018459311e016a02ec8610066005400197cf00161cbc351812d25a252d402e81f280b7000c3c3870b05ca416404e85052ea500ee0018063007604d408086b10a3a16343519653080a41f201dc00b079e016c9cd86a30075018e00a803fb156000a01dc12d0b1a4a6a00ec023263d006685b81be80070064001806a8033006401d4003800600ec005803f00c60072038c51d0b1a158c25a80a9296901ae0778003001600ec01f948900d6008c0e7406b8006002c01d803f003a0064031c65f00d60054b8e806280d70074350800b004e0304927811c80c7002c01f801502c61d9a02ec665035501660d592d08007002c001840f2bf600ea025c6b10dde) (ReplayFast.packedGroup 6 0x14094859f0122068c6e78171004603540148e3d02b22292014c031005a007c3238e552139007600e8003801203f408497530012011c0b8804701ae00d4004810901fa1354002812901a64b2c86485310d26350c02681210dca07cc01482590ca250cc001816b007100a6026800901fa0014069801f006a14c46a180d7021204843728107087e04a4349802d006213a486480d528d65bac73f82bf005203140c6404d81a6002407e8005003e00d42988d4302121354051804701ae04a496590c9005a03ac3738183028605ac32881230776021c4aa8ed91b06294a023c01f005a00c406b80350012042407e84d509d2001409490c901aa013402385310d260274372806728d65bac30e806d2861019e01a80d7219209643288d24809b007c016803109d2035c06992cb01aa03dc04f86772dd6030c033825902be00e2023c0470a5a007c0168031006a13a406a804d1b9e0b4c05586132dd50136023852d0012007c016803109d20014035804d013901ae09380d300620664084812901fa041c37280cb087e079434e93a304ae0d0c06280e1026a3c62023c009021203f426c4009808e0b4c00f802d006213a4004807e80a701ac03d805319f102ae018802d003e13a41698656812b007c016803109d22292045c19f03723412023c0090116035c06a867702a6043c093803508ee034c018800302be0ab4023859f04aa05fc7d8408b8012191cbf48253003e00b40188e3d00ff0354b754053836e3eb2023c0050a2a04a2004c009054a007c01a802d1bf605b400482a5008e040c08780530152049cc4e98390511011e00482a5003e00d40168dfb00623954060800501ae4324023869d0a5a4bc40b6400981ae00d48648009000a034c03f852d039101fe004800501ae034c06a8031008e043c081807f087e1b941e383bf034602c40318023010f052c0a08057259216346e9819b029901fe0238103021e002402980a901aa048c031807f02c204dc09a8273010e0a2492d8f1d035a068466c4087a3ae52f405b407f82461a6c054802d0062007c72a80d701a6035401a828900fe046c8eb81490776581437280a325ae4464b14407f8c3a627203dc1a1034e33ca035ccf11f4a06b47d4406980fe067c0da8ee48043008405f81b11d6206d46634021817a06c404a400980a602a40168031003e3954060800501ae034c06a80350246097434e93a304ae373c864815f023a199494a8177026601ac08a80a1008e04a4000808b086e167c03481d5001216340a5885500423b6439f949c80d7048c03584cd09920442035c17900c603440b04053805a00c400f8e55018200d4a3f80d7006a014c86482be80a7030407686e500d6038c0168031003e395406b80d5006a4324b0489a1027a475c0c28023018a014a035c69b018203b4372802d0062007c72a800501ae034c06a803500d64324b04862f057e475c94a8149289d01ae34d80ed0dca035c0f181e5020654f48648046800b00d406b90c9000a043408280ff01ae0354018802d003e000c0358677018203dc30b858f02de0042035c031005a007c0a98e55023100160868105008e00142ff97e8805f00bc034c0691a5206e469b4069833e06d481640058c8e0434082804701fe042c06a8035006200b400f80c1008214c4a1093a304ae50746dd813300de05a40918005000205840d28da100ee29ea020c52d00210016002807b1e39005ebaf8654802b3cb40d68f26800b3ed492d81ad19ed0006042800102de04a4000806b00be005c042800702e2037400a80df000a026c02080a90a5a00ac01f8069015a4c6c6c3834b0176053412e8f571a260ac47914069818e0262020c007010a00040b880dd002a02cc3234017802e001c042800102e2037400a8069010a037c000816f000e05c4296803f0082336c75e80ab035a49f479340418002001c042800502de026c0b8808719ee06b40208fab0c460aba043c0010a5a001c0cd8027028a021406f800502de059404d81712eaa010465b8cd1085e086450f8a0d279a0d6c9374041835a0ac47628f610b5a021c7b54017810a001c000817101ba005406f8005013634bc00b90190a5a00fc79682b11f6a5d547b4403f8bfe381200bc007010a00040b880dd002a10dc0344005810a001c00081710166001c042800102e205bc06e801502ca00140008145010a026c0b78129007e197c0008041010a05bc09480dd028a026c01f843728b21a8c373935d0e0227741df816101762a5c00b8ed7032240143c6841b025d01060a2800f13bd00160428171008e191c304861b0c46010468e8edf203e398c7af81ef01ea0c34336821d000a096a020c08502e203a40208cd119ca34d40f7830d0cda065c10e80f119ee326c050815d05ae20ac6754197848a091c97a8cda8083069c0208eed1ed241040f780f5061a19b412d406b800e0214000817101ba0054034c08501be05c402381450a5e42dc34d802308662fcc07381630c4e3ed403481a700d503a665b81a71cd103760038001010a03ac0668085013605c40a3813f007634cc81f81ad034e40a480e842724ba581c29680dd01d253846c34191959a009cab389e880e311f492880a680d301a480d405d80e201720c6c071164d00fe038803e818b01c4062418580e23b9a05ac0710169022e038808a815b01c4056418380e2))) (q (q (ReplayFast.packedGroup 6 0x400c80485611d5100ee1009766804b04ec3f58275004a06b47ff8e5911fa3822012cd17196623f4653401b800e02ec012801b00da009c016803b269a002c68c900b035a4002013c06d0a6e14c4a249170804b04a400dc013004e2f3c0f8801100360192009c007004a02ec009803c808b13d42648124807b00440768693018214c4c53803c802702ec00a80130a5e14dc34d92310075004e0098e270176013401a802303824c7c09f84c9010100d65f9858d1a2e40240d68ffe802702ec008801300da00b401a8045001614c4a24918e80170054296805f25f601b401f8043291251b409f801100125fa400580ad00ae507c0ad806e808b01d401ed001008e063a01ac0bb002601b401680110a6e14bc011852500ae03640728035318e399cc1d800880774d3403140358a6e0044089804100c500b60088e27014e05f2009c0050b825db40098954804b009405d8005000e00a6c538031003900960948151017600a40168025006a061c0c4818b0b1a012c8048edb200e21743c7812b036601248fa9258806b16347554025825200440c09161004a255409994190a6e14c40909767092e039c864402d825202440e0818102660092014cbf30b021ac4377885d0f1e00f40d940259db202d2008c007003e1b9401680110012055401a80250bc600ec01492972c1100d601a86e5001205540168153001a0144027804480771b9400f800902aa00b400880250bc600a431a40358dca007c0048155005a038c026815701724eac96896d3006a00a421f8519099e13dc319807c804b00b404794852eea059a00dc113066e0f44002811f0036172c2e780fb0b0201349e689870266009200dc01b0e7e567a00dc035034a006c2c2944a801b00ec006404db10a0032023c165001901060b8800c806305cc006402d81d6003200ac0df00190046066800c801f05bc0064005801a026c0068031001e029405480eb02de002401a85310a6e4c6c37380ad0022079c21b82f505ee0bbca1882910c4602ec0028161011a04dc13b832f0ede0ad400a819f0059003e006816f0a6e133c0074039950e3ebc72488ee8063030407680090dca05540189763083900c600f80c101da0024014800d02de001cb58401f8136003200bcee1005d003e0088530801300340508007002e002429b817100a5002600f91fb2fd20034003801f01d6002404d86470062032409880c700864b4c50080fb001e4f3409981c10a62071c02b823d25de0102018c01f23f6003400b800701423c4478581b9035a0264c428cd4802f0034003801f0012026c05098a70c3602a4144801724fa389c92e8139018e053c7898f170dd23c1a00bc01f000e629c85b861b0a5e14dc2938147002d007e006801f00ea04b4080816f0d26030403681290a5e1324590401f80124eac14480c70319006e0e08023007204cc0004009801a00242d1809b000e069401a801b022e025c8b092d1003e00c4044817702660004c1a90a30a32105c3138072803700d400381a50012168c00d8537026657b4aa980008037003401a8007034a00242d1809b0142116414492ef2ffa006c09980011c4e002c85184c9018a016a01ac0070099006e00681c108b20a2400485a3013602845f980c50b0a3c4a004c009006a0f0400d842d25a100d600680090b4600d498f802317e657a404d81350176011c00381a50b0a401a023c4c900b9002600685a3006a4c7c0118bf3028a57a404d9161001204d405d9767044a05dc8468ed88013003404b931f0d2e026c0ca8047001255ea023c0af232a5f0201ac00d0cc24c7c011857b0d36146c2d1809b01422fcc01a80470b0a3244b31908303020f2c979814a808f160c7dc8007033500d62d1931f00462fcc05080270b06009c7dc819b011e0a240988f1280531b948eb8061062644cc0c2401389e601c2002c01d2ffa0012006c0070052004c023800d01c603e4323803502f5011e028909b2ffe027407786910c0a191a009c029008e004c0418646808f03e40094029818203dc052809d01c600a40b1815700a20214023806b24ba022a028c16300cd00a606080f7014a0274071800d8052013c006807b00fe01e4028407fa16e134a03cc04f03720214084955280a300a403d9537001a3f4403c808500a2429c00f92d080f75ff4026c0cf00064b42009c04d010a004c0a9404d801a486402684590c8e3f7c0d68d0c8053003403d80b9005101ee0068f8b035a33b2006cf91001a03dc05280c1013a058c0ab8085008e019e083909b009e05d2023c067319201aa006cf91000e058c0ab847b010a3f6c00680471fda4b547ea406d81c6172a009c06b00ce004c06d8fda80d701ac03c819f1a0501ae7ea81a91a11019e0dc81b51a1101360268d05034e3f42026c1a1035a340a023c0471a1206a40da8fd524923f6a023c079033e06e468192491a0900be00e802f0b1a052a01cd8350c5214642788092806b041407180f9013a63bc9109322805302140cf8cec803b00a400e819f03723442016c1b51f5900a66898ffb035a401200ecd15036a3ff2004c035005a007c1944005800a3ff4802800d1ff100160028ffb03423fda002c07903723fd2001c0090212001406b80d301aa00c409480030382167c00e8091034605c401480f7012900a601a801f005a00c406980090006070400e80d70212) (ReplayFast.packedGroup 4 0x2ec009800100062fcc76c8015009a05dcc1a9288802b004c00585a3000202ec0018bf31db20044373801525f614b498f80f30056133c02f8015007e055c17d911d274600da001c00b0b4602ec01181c10032010400e804500b1000600980150016168c0a5819b0006008c01981c100324bec0998041007e05840a2813f1cce02040a0825d099a005c02294890002008403440178016161c19d40038016052c00985a317e6160c00d80172ffa033c0018054802f002c0a5819b0b06168c5f980131dea006c7108015017605dc8b092891d6e039c0d780170396050200dc00b0296066c00a8047008214b401f816106762504baa86230071004e00a800b0b4602ec29785370d36008c0208bf30026052c0cd85831a6e40840d481b7207a48c481640139db248c4031400b8022004c0a6801b02520234013802502c2002c2978043004605042be8029023e5c7409b40298026053400d8129004a00440038027001614bc0118057028e03644d2804300ee03ccc5c8646804b004c0a6801b0252001c036802d002203b434980c102fe3ba4021946d028252246e281b11d65006e0038013029a006c00780748037003c00280090f2a191a009c0bb0026001c00d80052eda629c012800500510096852800f038214dc29884c9007600f40188024807b)) (q (ReplayFast.packedGroup 2 0xc0008005042e002c2d180bb0062003c0e08bf3000e629c01780350a0a0e740c940038016168c000814b000a001c0bf819b001e629c0e08bf30b1a40b2000c007002200040768693018214c40068011000203b406098a70d2614bc00585a301760114001814b02fe066c81740038622402a000c00b0b46) (ReplayFast.packedGroup 0 0x90002004498d4001803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41543 : (runProg 6 (evenMask 217) (s41543,get4 s41543 0) p41543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41543 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R Z7780 u52 52),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4931,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1633,Z5530,Z1633,Z1633⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7124 u24 24) u108 108),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R Z165 u12 12),Z4067,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z887,(R Z5071 u84 84),Z887,Z887⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),Z7320,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),(R Z5213 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),(R Z6839 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z7499 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4479 u107 107),Z599,Z599⟩,⟨Z1389,(R Z5358 u90 90),Z1389,Z1389⟩,⟨Z2401,(R Z6936 u28 28),Z2401,Z2401⟩,⟨Z3527,(R Z7649 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7812 u108 108),(R u65 Z23 65)⟩,⟨(R Z783 u12 12),Z4958,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5589 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R Z7167 u108 108),Z2648,Z2648⟩⟩,⟨⟨Z268,(R Z4134 u84 84),Z268,Z268⟩,⟨Z943,(R Z5095 u84 84),Z943,Z943⟩,⟨Z1856,Z6732,Z1856,Z1856⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4324,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z6861 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,(R (R Z7529 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z644,(R Z4598 u107 107),Z644,Z644⟩,⟨(R Z1473 u61 61),(R Z5410 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6983 u24 24),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3591,(R Z7702 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7845 u108 108),(R u1 Z39 1)⟩,⟨Z804,Z4986,Z804,Z804⟩,⟨(R Z1735 u38 38),Z5638,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2706,(R Z7240 u24 24),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z308 7),(R Z4181 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u53 53),(R Z5130 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6769 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7413 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u106 Z473 106),Z4390,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1274 121),Z5292,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6886,Z2204,Z2204⟩,⟨Z3428,(R (R Z7586 u24 24) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),Z4651,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1536 126),(R Z5445 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2489,(R Z7018 u108 108),Z2489,Z2489⟩,⟨Z3635,(R (R Z7732 u24 24) u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),Z5036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7263 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4245,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5178 u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3191 62),(R Z7464 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4436 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1365 u28 28),(R Z5332 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6908,Z2310,Z2310⟩,⟨Z3472,Z7613,Z3472,Z3472⟩⟩,⟨⟨(R Z700 u110 110),(R Z4906 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1582,Z5492,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3692,(R Z7753 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R Z7791 u108 108),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),(R Z4939 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R Z5554 u107 107),Z1641,Z1641⟩,⟨Z2613,Z7138,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),Z4091,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨(R u57 Z2941 57),Z7334,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4291 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5217,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u38 38),(R (R Z6844 u28 28) u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3333,(R Z7514 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z615,Z4488,Z615,Z615⟩,⟨Z1393,(R (R Z5384 u90 90) u107 107),Z1393,Z1393⟩,⟨(R u63 Z2409 63),Z6945,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3533,(R (R Z7689 u24 24) u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7825 u52 52),(R u65 Z27 65)⟩,⟨Z788,Z4964,Z788,Z788⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7183,Z2656,Z2656⟩⟩,⟨⟨Z285,(R Z4142 u84 84),Z285,Z285⟩,⟨(R Z966 u84 84),(R Z5103 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1865 u108 108),Z6741,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3020 57),(R Z7366 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4342,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),Z5251,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z7548 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z650,(R Z4604 u107 107),Z650,Z650⟩,⟨Z1481,Z5423,Z1481,Z1481⟩,⟨Z2458,(R Z6989 u24 24),Z2458,Z2458⟩,⟨Z3596,(R (R Z7708 u24 24) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R (R Z7851 u52 52) u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z4995,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1740 106),(R Z5673 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2716 u84 84),(R Z7245 u24 24),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4191 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,(R Z5136 u84 84),Z1054,Z1054⟩,⟨(R u102 Z1951 102),(R Z6777 u52 52),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7435 u24 24),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4395,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,(R Z6890 u24 24),Z2213,Z2213⟩,⟨Z3445,(R Z7590 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z677 u30 30),Z4667,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1547 u90 90),Z5449,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7024,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3644,(R Z7736 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z5045,Z868,Z868⟩,⟨Z1788,(R Z5794 u107 107),Z1788,Z1788⟩,⟨(R u56 Z2831 56),(R Z7283 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4255 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R Z5194 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z6818 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),(R Z7472 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z578 76),Z4442,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,(R Z5338 u90 90),Z1373,Z1373⟩,⟨(R Z2320 u61 61),Z6917,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,(R Z7623 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4912 u84 84) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1591,Z5509,Z1591,Z1591⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7064 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3722,(R (R Z7761 u28 28) u52 52),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7798,(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z4945 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z5561,Z1650,Z1650⟩,⟨(R Z2638 u52 52),Z7151,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4114,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R (R Z5082 u84 84) u90 90),Z917,Z917⟩,⟨Z1833,(R Z6521 u24 24),Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z7340,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R Z4305 u90 90),Z386,Z386⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2067 102),Z6849,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3352,(R (R Z7518 u24 24) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4495,Z625,Z625⟩,⟨(R u76 Z1439 76),(R Z5391 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2423,Z6965,Z2423,Z2423⟩,⟨Z3566,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7829 u108 108),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z4972,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z7199,Z2661,Z2661⟩⟩,⟨⟨Z290,(R Z4159 u84 84),Z290,Z290⟩,⟨Z973,(R Z5109 u84 84),Z973,Z973⟩,⟨(R Z1869 u108 108),(R Z6753 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7379 u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z436,Z4350,Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5277 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6875,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3412,(R Z7561 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z654,Z4624,Z654,Z654⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨Z2465,(R (R Z6999 u28 28) u52 52),Z2465,Z2465⟩,⟨Z3615,(R (R Z7716 u24 24) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R Z5021 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5680,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u117 Z2761 117),(R Z7250 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4218 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),(R (R Z5160 u84 84) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6788,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z3106,(R Z7443 u24 24),Z3106,Z3106⟩⟩,⟨⟨(R Z515 u12 12),Z4402,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5318 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2250,Z6894,Z2250,Z2250⟩,⟨Z3452,(R Z7594 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z681,Z4686,Z681,Z681⟩,⟨(R u63 Z1560 63),(R Z5475 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2507,Z7030,Z2507,Z2507⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z876,(R Z5059 u84 84),Z876,Z876⟩,⟨Z1792,(R Z5802 u107 107),Z1792,Z1792⟩,⟨(R u63 Z2842 63),(R (R Z7288 u52 52) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4263 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1113,(R Z5200 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z6831 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),(R Z7481 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4447,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1377,(R Z5345 u90 90),Z1377,Z1377⟩,⟨Z2339,Z6923,Z2339,Z2339⟩,⟨Z3510,(R (R Z7633 u24 24) u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z713 7),(R Z4919 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1603 u127 127),Z5515,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2582 u52 52),Z7077,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3730,(R (R Z7766 u28 28) u52 52),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R Z7808 u108 108),(R u65 Z19 65)⟩,⟨Z774,Z4952,Z774,Z774⟩,⟨Z1656,Z5570,Z1656,Z1656⟩,⟨Z2644,Z7157,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z5089 u84 84),Z935,Z935⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,⟨(R u121 Z2962 121),(R Z7350 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4315,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),Z5235,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R Z6854 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3359,(R Z7522 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z632,(R Z4590 u107 107),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5398 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),Z6976,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,(R Z7698 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7837 u108 108),Z35⟩,⟨Z799,(R Z4982 u107 107),Z799,Z799⟩,⟨Z1715,Z5626,Z1715,Z1715⟩,⟨Z2665,(R Z7216 u24 24),Z2665,Z2665⟩⟩,⟨⟨Z294,(R Z4168 u84 84),Z294,Z294⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5119 u84 84),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R Z1897 u53 53),(R Z6760 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3034 57),(R (R Z7393 u52 52) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4371,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),Z5285,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R (R Z6879 u52 52) u108 108),Z2191,Z2191⟩,⟨Z3422,(R (R Z7578 u24 24) u28 28),Z3422,Z3422⟩⟩,⟨⟨Z663,Z4642,Z663,Z663⟩,⟨(R Z1498 u125 125),Z5436,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2477 u64 64),Z7008,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3619,(R (R Z7727 u24 24) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R Z5027 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5687,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7258,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4226,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5167 u84 84),Z1082,Z1082⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6798,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7457 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4422,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,(R Z5322 u90 90),Z1355,Z1355⟩,⟨(R (R Z2266 u12 12) u42 42),Z6898,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3458,(R Z7601 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z689,Z4703,Z689,Z689⟩,⟨(R u63 Z1571 63),Z5482,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2535 121),Z7035,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R Z7749 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,Z4062,Z160,Z160⟩,⟨Z880,(R Z5065 u84 84),Z880,Z880⟩,⟨(R Z1815 u107 107),Z5818,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2881 56),Z7298,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4278 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R Z5206 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R (R Z6835 u24 24) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,(R Z7485 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4462,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1384,(R (R Z5354 u90 90) u107 107),Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6928 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3519,(R (R Z7639 u24 24) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z4924,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5524,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2589,(R (R Z7118 u24 24) u28 28),Z2589,Z2589⟩,⟨Z3737,(R Z7772 u108 108),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7783 u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,(R Z5551 u107 107),Z1634,Z1634⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7126 u24 24) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z166 u12 12),Z4071,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z897,(R (R Z5073 u84 84) u90 90),Z897,Z897⟩,⟨Z1820,Z5838,Z1820,Z1820⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z7322 u28 28),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4286 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6840 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,Z7506,Z3324,Z3324⟩⟩,⟨⟨Z602,(R Z4480 u107 107),Z602,Z602⟩,⟨Z1390,(R Z5361 u90 90),Z1390,Z1390⟩,⟨Z2402,Z6937,Z2402,Z2402⟩,⟨Z3528,Z7654,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3826,(R (R Z7813 u52 52) u108 108),(R u65 Z24 65)⟩,⟨(R Z784 u12 12),Z4959,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),Z5590,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,(R (R Z7168 u52 52) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z269 u38 38),(R Z4135 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z954,(R Z5096 u84 84),Z954,Z954⟩,⟨Z1857,Z6733,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4334 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6863,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3382,Z7534,Z3382,Z3382⟩⟩,⟨⟨Z646,(R Z4599 u107 107),Z646,Z646⟩,⟨Z1475,Z5418,Z1475,Z1475⟩,⟨Z2454,(R Z6985 u24 24),Z2454,Z2454⟩,⟨Z3593,(R (R Z7703 u24 24) u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R Z7846 u52 52),(R u1 Z40 1)⟩,⟨Z808,Z4989,Z808,Z808⟩,⟨(R Z1736 u42 42),Z5641,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2713 u120 120),(R Z7241 u24 24),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4182 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1050,(R Z5131 u84 84),Z1050,Z1050⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6772,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3071,Z7416,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4391,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,⟨Z3430,(R Z7587 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z674,Z4654,Z674,Z674⟩,⟨(R u126 Z1541 126),Z5446,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,Z7019,Z2490,Z2490⟩,⟨Z3637,(R Z7733 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z859,Z5037,Z859,Z859⟩,⟨Z1767,Z5700,Z1767,Z1767⟩,⟨(R u62 Z2790 62),Z7267,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4247,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1101 u30 30),(R Z5181 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),Z6811,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7465,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4438,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1369,(R Z5333 u90 90),Z1369,Z1369⟩,⟨(R Z2316 u61 61),Z6911,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3495,(R Z7614 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z701 u110 110),(R Z4907 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1584,Z5494,Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7754 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R (R Z7792 u52 52) u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R Z4940 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,(R Z5557 u107 107),Z1643,Z1643⟩,⟨Z2632,Z7142,Z2632,Z2632⟩⟩,⟨⟨Z194,Z4095,Z194,Z194⟩,⟨(R Z913 u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z6097,Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z7337,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4292 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2057 102),(R Z6845 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3335,(R Z7515 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨(R u76 Z1426 76),(R (R Z5385 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2411 63),Z6947,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3534,(R (R Z7690 u24 24) u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7826,(R u65 Z28 65)⟩,⟨(R u76 Z790 76),Z4966,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7189,Z2657,Z2657⟩⟩,⟨⟨Z287,(R Z4144 u84 84),Z287,Z287⟩,⟨(R Z967 u84 84),(R (R Z5106 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u108 108),Z6743,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3021 57),Z7367,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4343,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5252,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6867 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7550 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z651,(R Z4614 u107 107),Z651,Z651⟩,⟨Z1484,Z5424,Z1484,Z1484⟩,⟨Z2459,(R (R Z6990 u24 24) u52 52),Z2459,Z2459⟩,⟨Z3609,(R Z7713 u24 24),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7852 u52 52),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5674 u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7246 u24 24) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R (R Z5157 u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1954 102),Z6780,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7437 u24 24),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4396,Z493,Z493⟩,⟨(R Z1282 u90 90),(R Z5313 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2215,(R Z6891 u28 28),Z2215,Z2215⟩,⟨Z3446,(R Z7591 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z678 u30 30),Z4674,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R (R Z2503 u108 108) u110 110),Z7026,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3645,(R (R Z7737 u28 28) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z5049,Z869,Z869⟩,⟨Z1789,(R Z5796 u107 107),Z1789,Z1789⟩,⟨(R u56 Z2832 56),Z7284,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4258 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1107,(R Z5195 u90 90),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z6824,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7473,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4443,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1374,(R Z5340 u90 90),Z1374,Z1374⟩,⟨(R Z2321 u61 61),Z6919,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z7624,Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z4913 u84 84),Z705,Z705⟩,⟨Z1600,(R Z5512 u107 107),Z1600,Z1600⟩,⟨Z2560,(R Z7072 u28 28),Z2560,Z2560⟩,⟨Z3725,(R (R Z7763 u28 28) u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7799 u108 108),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z4946 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,Z5564,Z1652,Z1652⟩,⟨Z2640,Z7153,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4115,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z919,(R (R Z5083 u84 84) u90 90),Z919,Z919⟩,⟨Z1836,(R Z6529 u24 24),Z1836,Z1836⟩,⟨(R u121 Z2956 121),(R Z7344 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5228,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2069 102),Z6851,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3353,(R Z7519 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z626,Z4496,Z626,Z626⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5392 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,Z6968,Z2429,Z2429⟩,⟨Z3568,(R (R Z7694 u24 24) u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7830 u52 52),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z4973,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R Z5620 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z7202,Z2662,Z2662⟩⟩,⟨⟨(R u102 Z291 102),(R Z4162 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5113 u84 84),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R Z1870 u108 108),Z6755,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7381 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,Z4351,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5279 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6876 u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3413,(R (R Z7562 u52 52) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z657,Z4627,Z657,Z657⟩,⟨(R Z1495 u125 125),Z5431,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2469,Z7002,Z2469,Z2469⟩,⟨Z3616,(R Z7717 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R Z5022 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1750 102),Z5681,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2764 117),(R (R Z7253 u28 28) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4219 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),(R (R Z5163 u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6789 u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3115,(R Z7450 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z517 u12 12),Z4403,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5319 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2259,Z6895,Z2259,Z2259⟩,⟨Z3454,(R (R Z7595 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨Z683,Z4687,Z683,Z683⟩,⟨(R u63 Z1562 63),(R Z5476 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2509 57),(R Z7031 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,(R Z5060 u84 84),Z877,Z877⟩,⟨Z1797,(R Z5805 u107 107),Z1797,Z1797⟩,⟨(R u117 Z2863 117),(R Z7289 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4264 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z5201 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z6832 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),Z7482,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4448,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1378,(R Z5346 u90 90),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z6925,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3512,(R Z7634 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R Z4921 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),Z5516,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2584 u52 52),(R Z7084 u24 24),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3732,(R Z7767 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z7809,(R u65 Z20 65)⟩,⟨Z778,Z4953,Z778,Z778⟩,⟨Z1657,Z5572,Z1657,Z1657⟩,⟨Z2645,(R Z7163 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4125 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z938,(R Z5090 u84 84),Z938,Z938⟩,⟨Z1850,Z6726,Z1850,Z1850⟩,⟨(R u121 Z2963 121),(R (R Z7351 u24 24) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4318,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5238 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,⟨Z3372,(R Z7524 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z635,(R Z4591 u107 107),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5401 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6979,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3574,(R Z7699 u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R (R Z7838 u52 52) u108 108),(R u1 Z36 1)⟩,⟨Z800,Z4983,Z800,Z800⟩,⟨Z1728,Z5627,Z1728,Z1728⟩,⟨Z2694,(R Z7217 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),(R Z4170 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z5121 u84 84),Z1023,Z1023⟩,⟨(R u102 Z1899 102),Z6761,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z3046 121),(R Z7400 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4374,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u57 Z1244 57),Z5286,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,(R Z6883 u52 52),Z2194,Z2194⟩,⟨Z3424,(R Z7580 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z665,Z4643,Z665,Z665⟩,⟨(R Z1499 u125 125),Z5437,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2478 u64 64),Z7015,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3620,(R (R (R Z7728 u24 24) u52 52) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z5029,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5688,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7260,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4227,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5170 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1977,Z6801,Z1977,Z1977⟩,⟨(R (R Z3121 u108 108) u122 122),Z7458,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z525 76),Z4424,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6899 u52 52),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩,⟨⟨Z690,Z4704,Z690,Z690⟩,⟨Z1574,Z5483,Z1574,Z1574⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7042 u24 24),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3689,(R (R Z7750 u28 28) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4063,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z881,(R Z5066 u84 84),Z881,Z881⟩,⟨(R Z1816 u107 107),Z5821,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7302,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z360 u24 24),(R (R Z4279 u90 90) u107 107),(R Z360 u24 24),(R Z360 u24 24)⟩,⟨(R Z1125 u118 118),Z5208,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6836 u24 24),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7486 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4463,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1385,(R Z5355 u90 90),Z1385,Z1385⟩,⟨(R u62 Z2351 62),Z6929,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3521,(R (R Z7641 u24 24) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5525,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R Z7119 u24 24),Z2590,Z2590⟩,⟨Z3738,Z7777,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R Z7787 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R Z4937 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z5552 u107 107),Z1637,Z1637⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7133 u28 28) u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4086 u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z909,(R (R Z5074 u84 84) u90 90),Z909,Z909⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R u57 Z2937 57),(R Z7332 u24 24),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4288 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5215,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z6841 u28 28),Z2030,Z2030⟩,⟨Z3326,(R (R Z7512 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨Z605,Z4482,Z605,Z605⟩,⟨Z1391,(R (R Z5382 u90 90) u107 107),Z1391,Z1391⟩,⟨(R u63 Z2404 63),Z6941,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3530,Z7657,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7823 u108 108),(R u65 Z25 65)⟩,⟨(R u76 Z785 76),Z4960,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),Z5591,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7176,Z2651,Z2651⟩⟩,⟨⟨(R Z270 u38 38),(R Z4138 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z958,(R Z5100 u84 84),Z958,Z958⟩,⟨Z1860,(R Z6737 u24 24),Z1860,Z1860⟩,⟨Z3018,(R (R Z7358 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4335 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R Z5249 u107 107),Z1210,Z1210⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6864,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩,⟨⟨Z647,(R Z4602 u107 107),Z647,Z647⟩,⟨Z1476,Z5419,Z1476,Z1476⟩,⟨Z2455,(R Z6987 u24 24),Z2455,Z2455⟩,⟨Z3594,(R Z7705 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7847,(R u1 Z41 1)⟩,⟨Z811,(R Z4993 u107 107),Z811,Z811⟩,⟨(R (R Z1738 u38 38) u42 42),Z5645,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7242 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4183 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,(R Z5132 u84 84),Z1051,Z1051⟩,⟨(R u117 Z1911 117),Z6774,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7418,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4392,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6888,Z2210,Z2210⟩,⟨Z3441,(R Z7588 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z675 u30 30),Z4655,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1542 126),Z5447,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R Z7020 u52 52),Z2500,Z2500⟩,⟨Z3641,(R Z7734 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨Z1773,(R Z5790 u107 107),Z1773,Z1773⟩,⟨Z2825,(R Z7276 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5185 u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u7 Z1990 7),Z6813,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z7470 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4439,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1370,(R Z5334 u90 90),Z1370,Z1370⟩,⟨(R Z2318 u61 61),Z6912,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u110 110),(R Z4908 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1585,Z5497,Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z7061,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R (R Z7759 u28 28) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7794 u52 52),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R (R Z4943 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,Z5559,Z1646,Z1646⟩,⟨(R Z2634 u52 52),Z7145,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,(R Z6505 u24 24),Z1829,Z1829⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4294 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5222,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2058 102),(R (R Z6846 u28 28) u52 52),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3341,(R Z7516 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z620,Z4492,Z620,Z620⟩,⟨Z1427,(R (R Z5388 u90 90) u107 107),Z1427,Z1427⟩,⟨(R u63 Z2413 63),(R Z6948 u24 24),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3563,(R (R Z7691 u24 24) u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R Z7827 u108 108),(R u65 Z29 65)⟩,⟨(R u76 Z791 76),Z4967,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1695 65),(R Z5617 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z7195,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4154 u84 84) u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z968 u84 84),(R Z5107 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1867,(R Z6744 u108 108),Z1867,Z1867⟩,⟨(R u57 Z3022 57),Z7372,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4346,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5253,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u106 Z2171 106),Z6869,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3390,(R Z7557 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z4615 u107 107),Z652,Z652⟩,⟨Z1485,Z5425,Z1485,Z1485⟩,⟨Z2461,(R Z6995 u28 28),Z2461,Z2461⟩,⟨Z3613,(R (R Z7714 u24 24) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z825 1),Z4997,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1744 102),(R Z5675 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7247 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4199,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),(R (R Z5158 u84 84) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1957 102),(R Z6782 u24 24),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3102,(R (R Z7440 u24 24) u108 108),Z3102,Z3102⟩⟩,⟨⟨Z509,Z4398,Z509,Z509⟩,⟨Z1296,(R Z5314 u90 90),Z1296,Z1296⟩,⟨Z2247,Z6892,Z2247,Z2247⟩,⟨Z3449,(R Z7592 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z679,Z4675,Z679,Z679⟩,⟨Z1554,(R Z5473 u107 107),Z1554,Z1554⟩,⟨(R Z2504 u110 110),(R Z7027 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3647,(R Z7738 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,(R (R Z5057 u84 84) u90 90),Z873,Z873⟩,⟨Z1790,(R Z5797 u107 107),Z1790,Z1790⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7286,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z334,(R Z4259 u90 90),Z334,Z334⟩,⟨Z1108,(R Z5196 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R (R Z6829 u24 24) u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7479 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4445,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,(R (R Z5343 u90 90) u107 107),Z1375,Z1375⟩,⟨Z2334,Z6920,Z2334,Z2334⟩,⟨Z3505,(R Z7627 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4914 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1601 u127 127),Z5513,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2570,Z7073,Z2570,Z2570⟩,⟨Z3727,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7801 u52 52),(R u1 Z17 1)⟩,⟨Z754,(R Z4947 u90 90),Z754,Z754⟩,⟨Z1653,Z5566,Z1653,Z1653⟩,⟨Z2642,(R Z7154 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z924,(R (R Z5086 u84 84) u90 90),Z924,Z924⟩,⟨Z1845,Z6713,Z1845,Z1845⟩,⟨(R u121 Z2957 121),(R Z7346 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4307 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5229,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2071 102),(R Z6852 u108 108),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3355,(R (R Z7520 u24 24) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z628,Z4506,Z628,Z628⟩,⟨Z1447,(R Z5395 u90 90),Z1447,Z1447⟩,⟨Z2431,(R Z6972 u28 28),Z2431,Z2431⟩,⟨Z3569,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7831,(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4977,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z5623 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R Z7204 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R u102 Z292 102),(R Z4163 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5115 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,⟨(R u57 Z3032 57),(R Z7388 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z446,Z4362,Z446,Z446⟩,⟨Z1235,(R Z5280 u107 107),Z1235,Z1235⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6877,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3415,(R Z7564 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z659,Z4628,Z659,Z659⟩,⟨(R Z1496 u125 125),(R Z5434 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2472,Z7003,Z2472,Z2472⟩,⟨Z3617,(R (R Z7723 u24 24) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R Z5023 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1751 102),Z5682,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7254 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4222,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R Z5165 u84 84),Z1070,Z1070⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6795 u24 24),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7454,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z518 u12 12),Z4414,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5320 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6896,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3455,(R Z7596 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z684,Z4688,Z684,Z684⟩,⟨(R u63 Z1563 63),(R Z5479 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2515 57),(R (R Z7032 u52 52) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,(R (R Z7744 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,(R Z5061 u84 84),Z878,Z878⟩,⟨(R Z1813 u107 107),(R Z5809 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2864 117),(R Z7292 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1116,(R Z5202 u90 90),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R Z6833 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),(R Z7483 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1379,(R Z5347 u90 90),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),Z6926,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3515,(R Z7636 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),Z4922,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),Z5519,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2585,(R Z7097 u28 28),Z2585,Z2585⟩,⟨Z3733,Z7769,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7810 u52 52),(R u65 Z21 65)⟩,⟨(R Z779 u12 12),Z4954,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1658,Z5575,Z1658,Z1658⟩,⟨Z2646,Z7164,Z2646,Z2646⟩⟩,⟨⟨Z247,(R (R Z4127 u84 84) u90 90),Z247,Z247⟩,⟨Z940,(R (R Z5093 u84 84) u107 107),Z940,Z940⟩,⟨Z1851,(R Z6727 u108 108),Z1851,Z1851⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7353 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4319,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,(R Z7526 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z638,(R Z4594 u107 107),Z638,Z638⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5403 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z6981,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,(R Z7700 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7843 u108 108),(R u1 Z37 1)⟩,⟨(R u76 Z802 76),Z4984,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5630,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2695,Z7224,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z305 7),(R Z4171 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z5125 u84 84),Z1044,Z1044⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6762 u52 52),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z3048 121),Z7406,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4386 u107 107),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u57 Z1245 57),Z5287,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z6884,Z2196,Z2196⟩,⟨Z3425,(R Z7581 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z667,Z4644,Z667,Z667⟩,⟨(R u126 Z1530 126),Z5438,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2479 u64 64),Z7016,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3632,(R (R Z7729 u24 24) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),Z5030,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1757 102),Z5691,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7261 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4231,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5172 u84 84),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u7 Z1981 7),(R Z6804 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7459 u52 52),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z531,(R Z4434 u107 107),Z531,Z531⟩,⟨(R Z1363 u28 28),(R Z5327 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,⟨Z3470,(R Z7603 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z692,(R Z4904 u84 84),Z692,Z692⟩,⟨Z1580,Z5486,Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z7048,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7751 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z882,(R Z5067 u84 84),Z882,Z882⟩,⟨(R Z1817 u107 107),Z5823,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z7305 u52 52),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4282 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u118 118),Z5209,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z6837 u24 24) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7490 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4477 u107 107),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1386,(R Z5356 u90 90),Z1386,Z1386⟩,⟨(R u62 Z2358 62),(R Z6930 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3522,(R Z7646 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5526,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2596,(R Z7121 u24 24),Z2596,Z2596⟩,⟨Z3739,(R Z7778 u108 108),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z7788,(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R Z4938 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5553 u107 107),Z1640,Z1640⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7135 u28 28) u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4087 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,Z5845,Z1823,Z1823⟩,⟨(R u57 Z2939 57),(R Z7333 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4290 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2047 56),(R Z6843 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3328,(R Z7513 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z609,Z4486,Z609,Z609⟩,⟨Z1392,(R (R Z5383 u90 90) u107 107),Z1392,Z1392⟩,⟨(R u63 Z2407 63),Z6943,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,(R (R Z7688 u24 24) u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,Z7824,(R u65 Z26 65)⟩,⟨Z787,Z4961,Z787,Z787⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z7179,Z2652,Z2652⟩⟩,⟨⟨(R Z272 u38 38),(R Z4139 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z964 u84 84),(R Z5102 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1863,Z6739,Z1863,Z1863⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7359 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4339,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5250,Z1222,Z1222⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6865 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3385,Z7547,Z3385,Z3385⟩⟩,⟨⟨Z649,(R Z4603 u107 107),Z649,Z649⟩,⟨Z1479,(R Z5422 u107 107),Z1479,Z1479⟩,⟨Z2456,(R (R Z6988 u24 24) u108 108),Z2456,Z2456⟩,⟨Z3595,(R Z7707 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R Z7849 u52 52) u108 108),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z4994,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1739 102),(R Z5672 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7244 u24 24) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4189 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1053 117),(R Z5133 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R Z6775 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7424 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4394,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6889,Z2212,Z2212⟩,⟨Z3443,(R Z7589 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z676 u30 30),Z4666,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1546 126),Z5448,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7021,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3642,(R Z7735 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z5042,Z866,Z866⟩,⟨Z1787,(R Z5791 u107 107),Z1787,Z1787⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7277,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4254 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,(R Z5193 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6815,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7471,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4440,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1372,(R Z5335 u90 90),Z1372,Z1372⟩,⟨(R Z2319 u61 61),Z6916,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3500,(R Z7616 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z703 u110 110),(R Z4909 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1590,Z5501,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7063,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3719,(R Z7760 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R Z7796 u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R Z4944 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5560,Z1649,Z1649⟩,⟨(R Z2635 u52 52),Z7147,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,(R (R Z6517 u24 24) u108 108),Z1831,Z1831⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7339 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4295 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5223,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z6848,Z2061,Z2061⟩,⟨Z3351,(R Z7517 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z621,Z4494,Z621,Z621⟩,⟨(R u76 Z1430 76),(R Z5390 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2420 63),(R Z6961 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3564,(R (R Z7692 u24 24) u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R (R Z7828 u52 52) u108 108),(R u65 Z30 65)⟩,⟨Z794,Z4971,Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z5618 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z7197,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z289 102),(R Z4158 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z969,(R Z5108 u84 84),Z969,Z969⟩,⟨(R Z1868 u108 108),Z6745,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7378,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4347,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),Z5256,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6874 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3395,Z7558,Z3395,Z3395⟩⟩,⟨⟨Z653,Z4623,Z653,Z653⟩,⟨Z1487,Z5426,Z1487,Z1487⟩,⟨Z2463,(R Z6998 u28 28),Z2463,Z2463⟩,⟨Z3614,(R Z7715 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z827 1),Z5000,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1746 106),(R Z5678 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2758 117),(R Z7248 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4203,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1062 117),(R (R Z5159 u84 84) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1963 102),Z6786,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3104,(R (R Z7442 u24 24) u52 52),Z3104,Z3104⟩⟩,⟨⟨(R Z514 u12 12),Z4399,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5315 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2248,Z6893,Z2248,Z2248⟩,⟨Z3451,(R (R Z7593 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z680,Z4685,Z680,Z680⟩,⟨(R u63 Z1557 63),(R Z5474 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7028,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3649,(R (R Z7739 u28 28) u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,(R Z5058 u84 84),Z875,Z875⟩,⟨Z1791,(R Z5800 u107 107),Z1791,Z1791⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7287 u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4262 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,(R (R Z5199 u90 90) u107 107),Z1110,Z1110⟩,⟨(R u7 Z1997 7),(R Z6830 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7480,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4446,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,(R Z5344 u90 90),Z1376,Z1376⟩,⟨Z2336,(R Z6922 u28 28),Z2336,Z2336⟩,⟨Z3509,(R Z7630 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),(R Z4915 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1602 u127 127),Z5514,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2581 u52 52),Z7075,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3729,(R (R Z7765 u28 28) u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7803,(R u1 Z18 1)⟩,⟨Z758,(R Z4950 u90 90),Z758,Z758⟩,⟨Z1655,Z5567,Z1655,Z1655⟩,⟨Z2643,Z7155,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z926,(R Z5088 u84 84),Z926,Z926⟩,⟨Z1847,(R Z6720 u24 24),Z1847,Z1847⟩,⟨(R u121 Z2961 121),(R (R Z7349 u24 24) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4308 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5233,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,Z6853,Z2074,Z2074⟩,⟨Z3357,(R Z7521 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z631,Z4508,Z631,Z631⟩,⟨Z1461,(R Z5397 u90 90),Z1461,Z1461⟩,⟨(R (R Z2448 u107 107) u127 127),Z6973,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3570,(R (R Z7696 u24 24) u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7832 u52 52),(R u65 Z34 65)⟩,⟨Z798,Z4979,Z798,Z798⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨Z2664,(R Z7213 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u102 Z293 102),(R Z4166 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5118 u84 84) u107 107),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6759,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3033 57),(R Z7392 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z457,Z4363,Z457,Z457⟩,⟨(R u57 Z1239 57),(R Z5283 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6878 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3417,(R Z7568 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z661,Z4631,Z661,Z661⟩,⟨(R Z1497 u125 125),Z5435,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2475 u64 64),Z7006,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3618,(R (R Z7725 u24 24) u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R Z5024 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1752 106),Z5685,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7255 u28 28) u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z5166 u84 84),Z1076,Z1076⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6796 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z3119 u122 122),Z7456,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z519,Z4415,Z519,Z519⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6897 u108 108),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3456,Z7600,Z3456,Z3456⟩⟩,⟨⟨Z686,Z4702,Z686,Z686⟩,⟨(R u63 Z1566 63),Z5481,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2516 57),(R Z7033 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3665,(R Z7745 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4059 u90 90),Z141,Z141⟩,⟨Z879,(R (R Z5064 u84 84) u107 107),Z879,Z879⟩,⟨Z1814,Z5817,Z1814,Z1814⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7297 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4268 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1119,(R Z5203 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z6834 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7484 u52 52) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4451,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1381,(R Z5350 u90 90),Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u125 125),Z6927,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3517,(R Z7637 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),Z4923,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5523 u107 107),Z1606,Z1606⟩,⟨(R Z2586 u52 52),Z7112,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3735,Z7771,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7811,(R u65 Z22 65)⟩,⟨(R Z780 u12 12),(R Z4957 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,Z5579,Z1659,Z1659⟩,⟨Z2647,(R Z7165 u52 52),Z2647,Z2647⟩⟩,⟨⟨Z264,(R Z4131 u84 84),Z264,Z264⟩,⟨Z941,(R Z5094 u84 84),Z941,Z941⟩,⟨Z1854,Z6731,Z1854,Z1854⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5241,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R Z6859 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,(R Z7528 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z4595 u107 107),Z641,Z641⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5406 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6982 u24 24) u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3589,(R (R Z7701 u24 24) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R (R Z7844 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R u76 Z803 76),Z4985,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5632,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2700,(R Z7239 u24 24),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),(R Z4172 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1046 u53 53),(R (R Z5129 u84 84) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u102 Z1902 102),(R Z6768 u24 24),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3059 121),Z7408,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4387 u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,⟨Z3427,(R (R Z7584 u24 24) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z670,Z4650,Z670,Z670⟩,⟨(R u126 Z1535 126),Z5441,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2488,Z7017,Z2488,Z2488⟩,⟨Z3633,(R (R Z7730 u24 24) u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),Z5693,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7262,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4235,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1099 u24 24),(R Z5176 u84 84),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u7 Z1984 7),(R Z6807 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3188 62),Z7463,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4435 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5328 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,(R Z6906 u24 24),Z2299,Z2299⟩,⟨Z3471,Z7607,Z3471,Z3471⟩⟩,⟨⟨Z695,(R (R Z4905 u84 84) u90 90),Z695,Z695⟩,⟨Z1581,Z5488,Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z7050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R (R Z7752 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,Z4066,Z164,Z164⟩,⟨Z884,(R Z5068 u84 84),Z884,Z884⟩,⟨Z1818,Z5826,Z1818,Z1818⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z7309 u24 24),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),Z5210,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6838 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4478 u107 107),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1388,(R Z5357 u90 90),Z1388,Z1388⟩,⟨(R u62 Z2364 62),Z6931,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,(R Z7647 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),Z4930,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5527,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z7123 u24 24),Z2602,Z2602⟩,⟨Z3741,Z7779,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41543 ok41543)
