import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s28301 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495530507) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 9371927876426256826426) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112149942421) (lf 1103500667370799146) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 7231844337501482516506) (lf 3178761) (lf 3178761))) (node (node (lf 900799099506311300) (lf 1144008871808172056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686289) (lf 8486529211176512684116) (lf 11879686289) (lf 11879686289)) (node (lf 9224362949183415074970) (lf 5903624711100845686792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 118759604682840) (lf 3277119) (lf 3277119))) (node (node (lf 10403094675) (lf 1035922479140732972) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1130534357481406472) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 909801898499457032) (lf 127008828350631) (lf 127008828350631)) (lf 3383707)) (node (node (lf 1302559) (lf 139646433067060) (lf 1302559) (lf 1302559)) (node (lf 972888033719779464) (lf 1130500273828397082) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056371) (lf 675621314945531924) (lf 2056371) (lf 2056371)) (lf 119852807651339))) (node (node (node (lf 1597575) (lf 1035947770123173978) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8412670170690432434248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967005383) (lf 134701986414640) (lf 14967005383) (lf 14967005383)) (node (lf 3227927) (lf 792721502327144480) (lf 3227927) (lf 3227927))) (node (node (lf 95117487743109) (lf 102259682131992) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 1117012562409242714) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 828744803935240200) (lf 17114603743) (lf 17114603743)) (lf 3375445)) (node (node (lf 14228299922) (lf 7822320301741961707564) (lf 14228299922) (lf 14228299922)) (node (lf 55531042086981) (lf 1130514566540247052) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633)) (lf 9328754712)) (node (node (lf 14966579351) (lf 1117018059967332404) (lf 14966579351) (lf 14966579351)) (node (lf 119860392116362) (lf 137999447212064) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712130791) (lf 720657308400746516) (lf 16712130791) (lf 16712130791)) (lf 954863185889493046))) (node (node (node (lf 2483200005) (lf 1117015860944044043) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 9371981927318366765128) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972287513) (lf 1103490773510832196) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178785) (lf 101166076461092) (lf 3178785) (lf 3178785))) (node (node (lf 1302667) (lf 126450682920984) (lf 1302667) (lf 1302667)) (node (lf 16711622839) (lf 1144050653250650218) (lf 16711622839) (lf 16711622839)) (node (lf 15101321377) (lf 7969714090555602108424) (lf 15101321377) (lf 15101321377)) (lf 3342687)) (node (node (lf 48930482233367) (lf 9371900847131911159852) (lf 48930482233367) (lf 48930482233367)) (node (lf 1630279) (lf 1103490770289606676) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 720652910354235404) (lf 1957999) (lf 1957999)) (lf 139647037456408)) (node (node (lf 11208532131) (lf 100062672289846) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 138001058660388) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437720) (lf 7969759133148945661972) (lf 136905708437720) (lf 136905708437720)) (lf 981886982408585274))) (node (node (node (lf 188423) (lf 139646433312779) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1117018059967332428) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 1130534362850115672) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391797) (lf 882796793409601574) (lf 3391797) (lf 3391797))) (node (node (lf 3288604689) (lf 123152416636952) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 1130500272620437512) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 828759097586614280) (lf 57731139018789) (lf 57731139018789)) (lf 3342703)) (node (node (lf 120409073901723) (lf 1008906378532012084) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259986953) (lf 1130494776001740822) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 792710507210866700) (lf 974899) (lf 974899)) (lf 94567328989228)) (node (node (lf 125905692565667) (lf 9371846811632964010042) (lf 125905692565667) (lf 125905692565667)) (node (lf 1745107) (lf 137999849865254) (lf 1745107) (lf 1745107)) (node (lf 1720444884563509310) (lf 693636810148102166) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 109960491532360)))) (node (node (node (node (lf 548875) (lf 1026937272333533268) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 1026922976736215098) (lf 3288653833) (lf 3288653833)) (node (lf 121510330671253) (lf 1130534359763107882) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 720660609754202138) (lf 3326217) (lf 3326217))) (node (node (lf 106507) (lf 116553870114840) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1144030862041235540) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 6493920521460625080328) (lf 15101305045) (lf 15101305045)) (node (lf 3178821) (lf 7969885260326791331908) (lf 3178821) (lf 3178821))) (node (node (lf 12013723795) (lf 6863008545114027376684) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 1130488178260787212) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 5682263784414951669772) (lf 135805189808295) (lf 135805189808295)) (lf 3539327)) (node (node (lf 6375612447) (lf 1035944469373550644) (lf 6375612447) (lf 6375612447)) (node (lf 50032947060803) (lf 1130512368456482842) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 6272586620770541846548) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9060565044))) (node (node (node (lf 1335443) (lf 1117012563415990362) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 9371900862525073948744) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966907031) (lf 138003206307928) (lf 14966907031) (lf 14966907031)) (node (lf 3408153) (lf 972865487422292000) (lf 3408153) (lf 3408153))) (node (node (lf 94567463469188) (lf 109956263641112) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107957927) (lf 1026943867457142880) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587343) (lf 675614717875765256) (lf 17114587343) (lf 17114587343)) (lf 3539285)) (node (node (lf 1237015) (lf 954857684640301100) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 1130485979774369812) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960523) (lf 6051225687487578062860) (lf 7449960523) (lf 7449960523)) (lf 119855827861528)) (node (node (lf 2214797329) (lf 136347495776308) (lf 2214797329) (lf 2214797329)) (node (lf 5167947789) (lf 1130522264463933472) (lf 5167947789) (lf 5167947789)) (node (lf 2089207) (lf 7969714097152671875092) (lf 2089207) (lf 2089207)) (lf 1008906381418037302))) (node (node (node (lf 10000343173) (lf 125351439925255) (lf 10000343173) (lf 10000343173)) (node (lf 846773498580123812) (lf 1008922871206674508) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526963769369) (lf 134703328591940) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 1071946878650482724) (lf 3227943) (lf 3227943))) (node (node (lf 1433735) (lf 1008922871206674456) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 1130484879457419272) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272225) (lf 828752500516749320) (lf 15101272225) (lf 15101272225)) (lf 3514795)) (node (node (lf 48929945329673) (lf 8412724198492798189612) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736546106405347334) (lf 1130522263658627092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291535) (lf 7969714092754625363980) (lf 69826438291535) (lf 69826438291535)) (lf 819749693805658123)) (node (node (lf 11476983971) (lf 8265123229802647207990) (lf 11476983971) (lf 11476983971)) (node (lf 16040714439) (lf 1130512369127571492) (lf 16040714439) (lf 16040714439)) (node (lf 2089211) (lf 7305793440084505690132) (lf 2089211) (lf 2089211)) (lf 1026922976333217799))) (node (node (node (lf 1237127) (lf 1144050654123114616) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 136347495776332) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275530) (lf 138004682096744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 101166479114282) (lf 3522869) (lf 3522869))) (node (node (lf 1187981) (lf 126450951569432) (lf 1187981) (lf 1187981)) (node (lf 11732696719070832476190) (lf 137997836599304) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 134155788370116) (lf 8781442887394336833544) (lf 134155788370116) (lf 134155788370116)) (lf 3252619)) (node (node (lf 981886983952621706) (lf 109956263641140) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 57730333745161) (lf 137998776123414) (lf 57730333745161) (lf 57730333745161)) (node (lf 1666396739890462770) (lf 909804097522712588) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064886702132)) (node (node (lf 125355399856260) (lf 1026922976333365306) (lf 125355399856260) (lf 125355399856260)) (node (lf 1794259) (lf 1130522264866586662) (lf 1794259) (lf 1794259)) (node (lf 140204511707358) (lf 7231844335302459260950) (lf 140204511707358) (lf 140204511707358)) (lf 1035937874518523976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116555346771979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 1116994970223198266) (lf 7046832165) (lf 7046832165)) (node (lf 9003002017000365523092) (lf 1130511270421233712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 101165405028378) (lf 3211535) (lf 3211535))) (node (node (lf 1155211) (lf 126450682724376) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 1008926170412744794) (lf 12550856883) (lf 12550856883)) (node (lf 69825364451407) (lf 7305577260705321746440) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211591) (lf 972888577166475338) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 8043600165833586163756) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 1130494775330652172) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 6272559594774731063308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9060122648)) (node (node (lf 4228112407) (lf 1026940568519524404) (lf 4228112407) (lf 4228112407)) (node (lf 58829979607107) (lf 137999044902938) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543)) (lf 136348770959412))) (node (node (node (lf 1089541) (lf 1144034161180262490) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 8486511190180933402696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108004269683425430) (lf 138001863180350) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195163) (lf 747687705076613156) (lf 3195163) (lf 3195163))) (node (node (lf 647199) (lf 1026930672914726936) (lf 647199) (lf 647199)) (node (lf 135802102669463) (lf 1144037459111002208) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690018337) (lf 7305604282303086018568) (lf 53332690018337) (lf 53332690018337)) (lf 3342681)) (node (node (lf 10256632915856606773254) (lf 94565114150956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907571875973) (lf 1130493676355878932) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164155175485482) (lf 693631312589963276) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 123151744958475)) (node (node (lf 15100813457) (lf 8264979114614571089974) (lf 15100813457) (lf 15100813457)) (node (lf 7449731147) (lf 1130534359092019232) (lf 7449731147) (lf 7449731147)) (node (lf 2023607) (lf 6493992585651732906004) (lf 2023607) (lf 2023607)) (lf 100062672109579))) (node (node (node (lf 11074117765) (lf 1144039658134208523) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 1144030862041055308) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12691900407449987383320) (lf 138001997692998) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195179) (lf 101166210334758) (lf 3195179) (lf 3195179))) (node (node (lf 1695919) (lf 1117009263874179096) (lf 1695919) (lf 1695919)) (node (lf 1126003273486450858) (lf 1103469878763061256) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779)) (lf 3457383)) (node (node (lf 1269787) (lf 9150611975841031946284) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 137998642249748) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 828753600296828940) (lf 16040911055) (lf 16040911055)) (lf 837764098019508268)) (node (node (lf 15235113123) (lf 9371927874227233570870) (lf 15235113123) (lf 15235113123)) (node (lf 1843407) (lf 134701181108260) (lf 1843407) (lf 1843407)) (node (lf 2056381) (lf 8191246162823429537812) (lf 2056381) (lf 2056381)) (lf 102261695397899))) (node (node (node (lf 40133852209157) (lf 900814488306286616) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452263) (lf 981901274113589332) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350171) (lf 5903588682303826657288) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359035) (lf 1071957878195994672) (lf 3359035) (lf 3359035))) (node (node (lf 11879587985) (lf 139646433312792) (lf 11879587985) (lf 11879587985)) (node (lf 12685090977) (lf 1130512367248523272) (lf 12685090977) (lf 12685090977)) (node (lf 1892455) (lf 101164197412872) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 2214813709) (lf 1035937872303685684) (lf 2214813709) (lf 2214813709)) (node (lf 110514274869385) (lf 1130525562327777302) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 6124994653782087483412) (lf 2007251) (lf 2007251)) (lf 109960223064116)) (node (node (lf 6912663591) (lf 1144016568389828666) (lf 6912663591) (lf 6912663591)) (node (lf 14698569875) (lf 1130534359494672422) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675)) (lf 1144024264971190283)))) (node (node (node (node (lf 1335429) (lf 1117009265149542484) (lf 1335429) (lf 1335429)) (node (lf 1333122667527847944) (lf 1035937872303718472) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14967054535) (lf 1103500667773452336) (lf 14967054535) (lf 14967054535)) (node (lf 3326223) (lf 828753601639006240) (lf 3326223) (lf 3326223))) (node (node (lf 1155085) (lf 837769590141796376) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9371972930014716657754) (lf 12550824083) (lf 12550824083)) (node (lf 12913288357382577569822) (lf 666607518621007880) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3424585)) (node (node (lf 5704687637) (lf 8043618180232095678508) (lf 5704687637) (lf 5704687637)) (node (lf 1613893) (lf 1130500272888872972) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 7231790286609372577804) (lf 7047274597) (lf 7047274597)) (lf 102263641554968)) (node (node (lf 10805829783) (lf 1026943867054456884) (lf 10805829783) (lf 10805829783)) (node (lf 99740291233317385788735498) (lf 1130494776672829472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 6051252713483388846100) (lf 8523800679) (lf 8523800679)) (lf 900819990092513334))) (node (node (node (lf 4630585349) (lf 123154362876000) (lf 4630585349) (lf 4630585349)) (node (lf 3288703019) (lf 1026930673317609544) (lf 3288703019) (lf 3288703019)) (node (lf 53332287332425) (lf 138003608223806) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 7969786163542802956324) (lf 3391773) (lf 3391773))) (node (node (lf 1187975) (lf 1144024264971190296) (lf 1187975) (lf 1187975)) (node (lf 1107986675685277846) (lf 9371981942711529554020) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 193520556769312) (lf 6493974564656153624584) (lf 193520556769312) (lf 193520556769312)) (lf 3539291)) (node (node (lf 18143619768341) (lf 8412670155297269645356) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026930679425286276) (lf 1130500273425743892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827469) (lf 7969687071156861091852) (lf 827469) (lf 827469)) (lf 7113736203)) (node (node (lf 2885984291) (lf 900819986133090358) (lf 2885984291) (lf 2885984291)) (node (lf 1695947) (lf 1130496975964553252) (lf 1695947) (lf 1695947)) (node (lf 206716307161192) (lf 6494001592850987663380) (lf 206716307161192) (lf 206716307161192)) (lf 900822189115768890))) (node (node (node (lf 13221798021) (lf 1117019160754192486) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1035951066443415628) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 138002266128458) (lf 15101272265) (lf 15101272265)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569))) (node (node (lf 2214731789) (lf 1117012562409111576) (lf 2214731789) (lf 2214731789)) (node (lf 1126002723126591642) (lf 1103473177297993736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331)) (lf 3342701)) (node (node (lf 6107389979) (lf 9371981911925203976236) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 1103469879702585366) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712428351662) (lf 7453250294686092181516) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 981879286095626284)) (node (node (lf 3557138469) (lf 1144014369366818870) (lf 3557138469) (lf 3557138469)) (node (lf 1843345) (lf 1130496976098770982) (lf 1843345) (lf 1843345)) (node (lf 137455329837244) (lf 8191327227616722354196) (lf 137455329837244) (lf 137455329837244)) (lf 1116994971498381370))) (node (node (node (lf 4899151881) (lf 1026915279751708696) (lf 4899151881) (lf 4899151881)) (node (lf 1369121227842879504) (lf 8486511196778003169364) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610245066907) (lf 7969624018563054534664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506491) (lf 12348883006) (lf 3506491) (lf 3506491))) (node (node (lf 1543675923) (lf 954857684640104492) (lf 1543675923) (lf 1543675923)) (node (lf 12617973920) (lf 1103503963624030216) (lf 12617973920) (lf 12617973920)) (node (lf 61029808136231) (lf 882780300735184904) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 156132798840852) (lf 119852807847988) (lf 156132798840852) (lf 156132798840852)) (node (lf 14564270277) (lf 1130491477735243802) (lf 14564270277) (lf 14564270277)) (node (lf 2023635) (lf 675621312126959636) (lf 2023635) (lf 2023635)) (lf 116557292929076)) (node (node (lf 819750800901554310) (lf 8412697184591615311930) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522516036) (lf 138000118300714) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3416479) (lf 6125039693076896153626) (lf 3416479) (lf 3416479)) (lf 126452897726540))))) (node (node (node (node (node (lf 548869) (lf 136348770959436) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 8412724206189379584058) (lf 3288653861) (lf 3288653861)) (node (lf 121510599237829) (lf 1130522265135022122) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 109960357789828) (lf 102258474123288) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450129) (lf 1026937270387376212) (lf 1450129) (lf 1450129)) (node (lf 9224371956382669815962) (lf 6051198663690790535176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309887) (lf 122058139566174) (lf 3309887) (lf 3309887))) (node (node (lf 12013707411) (lf 94565113954348) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 1103463281961631756) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 972852293282758664) (lf 135805726941383) (lf 135805726941383)) (lf 3408255)) (node (node (lf 2214846491) (lf 981901273039798324) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 138001058578458) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795)) (lf 119856096297012))) (node (node (node (lf 1204363) (lf 1035947770391609434) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 8486457146985404858440) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14967005335) (lf 138000521297968) (lf 14967005335) (lf 14967005335)) (node (lf 3277079) (lf 891800691847708704) (lf 3277079) (lf 3277079))) (node (node (lf 774698310208405636) (lf 981886979388424216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 1144034160576118874) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321375) (lf 7231799291609604079624) (lf 15101321375) (lf 15101321375)) (lf 3391829)) (node (node (lf 116558232961156) (lf 8486403088396713525292) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926090784102505085681668) (lf 1130525561656688652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032805) (lf 666609717644263436) (lf 8121032805) (lf 8121032805)) (lf 116557292929048)) (node (node (lf 999887088878043286) (lf 1144039658134208564) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 981897982089117834) (lf 1130511269347491872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040055) (lf 7231844334202947633172) (lf 2040055) (lf 2040055)) (lf 981884780365135883))) (node (node (node (lf 4630683653) (lf 1144037459110920203) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1117002666804592712) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865689) (lf 1130514570298343492) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 1071957877390688292) (lf 3244321) (lf 3244321))) (node (node (lf 1433739) (lf 7114162200) (lf 1433739) (lf 1433739)) (node (lf 16644513974) (lf 1103458883646619656) (lf 16644513974) (lf 16644513974)) (node (lf 15101305049) (lf 720650714149552136) (lf 15101305049) (lf 15101305049)) (lf 3408225)) (node (node (lf 48929945346057) (lf 8486484153190006341676) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027628456416746422278) (lf 1130512368053829652) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438324327) (lf 7231844329804901122060) (lf 69826438324327) (lf 69826438324327)) (lf 139647305891864)) (node (node (lf 11476967587) (lf 8043735279319965663286) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 137999715647524) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 7969786154746709934100) (lf 136905708437688) (lf 136905708437688)) (lf 981886979388424203))) (node (node (node (lf 319495) (lf 139647305891946) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1144039658134208588) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867454554312) (lf 134705073422430) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424565) (lf 972868785957175334) (lf 3424565) (lf 3424565))) (node (node (lf 9731940489) (lf 1117015860944044056) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705583) (lf 134702523547656) (lf 69823216705583) (lf 69823216705583)) (node (lf 6778560549) (lf 7231916385199915925512) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 120409073868947) (lf 1026920777309929524) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333745221) (lf 1130496975025029142) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 101164465848332) (lf 811091) (lf 811091)) (lf 1116987273641295879)) (node (node (lf 125905692565637) (lf 954865381221695546) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 1130511269750145062) (lf 14698586323) (lf 14698586323)) (node (lf 1148555360443678942) (lf 7305604289999667413014) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 954873081225707592)))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 1035930175990972474) (lf 7046832167) (lf 7046832167)) (node (lf 9003002018649834406084) (lf 134701986070576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 7305649328194964455450) (lf 3178765) (lf 3178765))) (node (node (lf 221195) (lf 119852807651352) (lf 221195) (lf 221195)) (node (lf 3557187619) (lf 9372062998708729348180) (lf 3557187619) (lf 3557187619)) (node (lf 123160135155924) (lf 828743704423596040) (lf 123160135155924) (lf 123160135155924)) (node (lf 3195205) (lf 891820485338775620) (lf 3195205) (lf 3195205))) (node (node (lf 12013756563) (lf 7379517379178834346028) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1130491476795719692) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 5903624713299868942348) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9059893259)) (node (node (lf 2080595991) (lf 116555346772020) (lf 2080595991) (lf 2080595991)) (node (lf 58829040083011) (lf 1130514567479771162) (lf 58829040083011) (lf 58829040083011)) (node (lf 2040053) (lf 828747003763834900) (lf 2040053) (lf 2040053)) (lf 9329000500))) (node (node (node (lf 1597587) (lf 1117012562409111563) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 8486484168583169130568) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1108007568621060294) (lf 16443179112) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3424537) (lf 999887085186564128) (lf 3424537) (lf 3424537))) (node (node (lf 253969) (lf 954873077803057176) (lf 253969) (lf 253969)) (node (lf 101717107957911) (lf 1035951066711900256) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587295) (lf 5903651732698609958920) (lf 17114587295) (lf 17114587295)) (lf 3178841)) (node (node (lf 84022336846697872777953286) (lf 1008900880974053420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 1130488178797658132) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960491) (lf 6125012663782550487052) (lf 7449960491) (lf 7449960491)) (lf 119852807421963)) (node (node (lf 6509830169) (lf 139646433312820) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 1130525562998865952) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 8191075026037589147668) (lf 17114783927) (lf 17114783927)) (lf 1026920779659116598))) (node (node (node (lf 11074084997) (lf 125353386131556) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 1026937269984591948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426767385) (lf 1130514570432561222) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711))) (node (node (lf 1695879) (lf 1026937269984591896) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629402) (lf 1103464381204840456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1013431976714764448) (lf 7305649318299359805448) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539297)) (node (node (lf 48930482233353) (lf 1008900881645305900) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736546106338197510) (lf 1103503964429336596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503516619794991923246) (lf 7453223273088327909388) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 819749699509993516)) (node (node (lf 12013854883) (lf 8412697182392592056374) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 1130514568150859812) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 882786897804951572) (lf 2056411) (lf 2056411)) (lf 1035930178205564986))) (node (node (node (lf 1368199) (lf 94561490010136) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 139646433312844) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 5460866824533992112136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 909820590197129258) (lf 3408183) (lf 3408183))) (node (node (lf 10805715081) (lf 1117019159478976536) (lf 10805715081) (lf 10805715081)) (node (lf 11732696719070564040734) (lf 1103489669972656136) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 134155788370084) (lf 101164197068808) (lf 134155788370084) (lf 134155788370084)) (lf 3375481)) (node (node (lf 981886983751221386) (lf 954873077803057204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12101532535098123534404) (lf 1130512368188047382) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023669) (lf 972854492306014220) (lf 2023669) (lf 2023669)) (lf 102263641554996)) (node (node (lf 1026915284114751620) (lf 1035930175722324026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 1130525563401519142) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139)) (lf 109960491778120)))) (node (node (node (node (lf 1106053) (lf 116557561544788) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 1144016568390074426) (lf 7046733833) (lf 7046733833)) (node (lf 9003002018649834291348) (lf 1103490772168654896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 101165405372442) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 7113965592) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 9371954915616207143002) (lf 12282388643) (lf 12282388643)) (node (lf 12913153249393756454942) (lf 7453151213295266594824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 999917871512141912) (lf 3227975) (lf 3227975))) (node (node (lf 3556974613) (lf 8412535047308448284716) (lf 3556974613) (lf 3556974613)) (node (lf 14161600707) (lf 1103475376589717516) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 6493920523659648335884) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9328558104)) (node (node (lf 6375596055) (lf 119853881704500) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 1130534358689366042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 7453178241490100633620) (lf 8523817079) (lf 8523817079)) (lf 837769590141796359))) (node (node (node (lf 872488965) (lf 1144034161448697946) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9150593976835685220424) (lf 1417261) (lf 1417261)) (node (lf 1108007568620961942) (lf 138001997414462) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3244315) (lf 8781397866791225835556) (lf 3244315) (lf 3244315))) (node (node (lf 647215) (lf 1035937872303685656) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 9372063005305799114848) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818520) (lf 7969687068957837836296) (lf 193520556818520) (lf 193520556818520)) (lf 3359067)) (node (node (lf 12282159251) (lf 1116987273641558060) (lf 12282159251) (lf 12282159251)) (node (lf 125908377182341) (lf 1130494775867523092) (lf 125908377182341) (lf 125908377182341)) (node (lf 876645) (lf 7231817308207136849932) (lf 876645) (lf 876645)) (lf 125353386082328)) (node (node (lf 123156108132496) (lf 8486340043499488362550) (lf 123156108132496) (lf 123156108132496)) (node (lf 6375989319) (lf 1103473179177041956) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7231862348601457147924) (lf 2039929) (lf 2039929)) (lf 100064887128118))) (node (node (node (lf 13221601413) (lf 126450951569419) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1117012562409111628) (lf 1433647) (lf 1433647)) (node (lf 15101272277) (lf 1130534361642156102) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331))) (node (node (lf 7600842271574581133446) (lf 1144030862041055256) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1126003273486450842) (lf 1130491476527284232) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 6107160603) (lf 9371972904725949218860) (lf 6107160603) (lf 6107160603)) (node (lf 8486430125394151096454) (lf 1103512760522489876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 7305658327697637818380) (lf 16040911023) (lf 16040911023)) (lf 900814492802809900)) (node (node (lf 8338730055520019054755) (lf 1026920777712959542) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1843401) (lf 137999715991588) (lf 1843401) (lf 1843401)) (node (lf 2007261) (lf 891794097059708948) (lf 2007261) (lf 2007261)) (lf 102263910383674))) (node (node (node (lf 1677860873) (lf 94563100622872) (lf 1677860873) (lf 1677860873)) (node (lf 1071953480082866342) (lf 9150566961834990714964) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 121510733439179) (lf 6124949611188743929864) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391803) (lf 882802290967740464) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 1144050653250650136) (lf 1319057) (lf 1319057)) (node (lf 12685025441) (lf 1130514566271811592) (lf 12685025441) (lf 12685025441)) (node (lf 61029942616135) (lf 1071957875511640072) (lf 61029942616135) (lf 61029942616135)) (lf 3473785)) (node (node (lf 1812111373) (lf 109958276907060) (lf 1812111373) (lf 1812111373)) (node (lf 14564270279) (lf 134700241584150) (lf 14564270279) (lf 14564270279)) (node (lf 2007219) (lf 6272568606372032331796) (lf 2007219) (lf 2007219)) (lf 109955995041803)) (node (node (lf 88859811120685952352403462) (lf 8265096210403906191418) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 1103478677137915946) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 101165136936982) (lf 3293443) (lf 3293443)) (lf 123154362794060)))) (node (node (node (node (lf 1597573) (lf 1144030862041055243) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 109958276939848) (lf 1400875) (lf 1400875)) (node (lf 14967054487) (lf 1130522265537675312) (lf 14967054487) (lf 14967054487)) (node (lf 3195157) (lf 7305658338692754096160) (lf 3195157) (lf 3195157))) (node (node (lf 24740152582149) (lf 100060658843672) (lf 24740152582149) (lf 24740152582149)) (node (lf 169328347856932) (lf 1035947768177016922) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 5682272789415183171592) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 83418980840614172431630340) (lf 837764095804915756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 46734412161093) (lf 137998105034764) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 7305577262904345001996) (lf 66527500755017) (lf 66527500755017)) (lf 102263909990424)) (node (node (lf 14966595743) (lf 1035951066443415604) (lf 14966595743) (lf 14966595743)) (node (lf 981897982089117834) (lf 1130496975696117792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800631) (lf 6125039689778361270292) (lf 8523800631) (lf 8523800631)) (lf 100064618446902))) (node (node (node (lf 1409392645) (lf 123152416636939) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 9150611991234194735176) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 16442523710) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 792723701350400036) (lf 3440925) (lf 3440925))) (node (node (lf 1302673) (lf 116553870311448) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 1117018059967381604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321437) (lf 828750301493461000) (lf 15101321437) (lf 15101321437)) (lf 3244383)) (node (node (lf 13745439023113) (lf 8486457131592242069548) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670170696942895236) (lf 138001058529300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827437) (lf 6051252709085342334988) (lf 827437) (lf 827437)) (lf 9329000472)) (node (node (lf 2886000675) (lf 900819988146356278) (lf 2886000675) (lf 2886000675)) (node (lf 1695943) (lf 1103478676735262756) (lf 1695943) (lf 1695943)) (node (lf 206716307161176) (lf 828753600833699860) (lf 206716307161176) (lf 206716307161176)) (lf 900822189384204346))) (node (node (node (lf 7231862348606289805445) (lf 136347495776267) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 123152416637004) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 1130534361910591562) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 3288473613) (lf 1144034160575987736) (lf 3288473613) (lf 3288473613)) (node (lf 1548475) (lf 1130494775062216712) (lf 1548475) (lf 1548475)) (node (lf 1035953273856082082) (lf 8781397851398063046664) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211631)) (node (node (lf 50031738740763) (lf 1116987273641803820) (lf 50031738740763) (lf 50031738740763)) (node (lf 40136939708425) (lf 1130491477466808342) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958065) (lf 7969759128750899150860) (lf 1958065) (lf 1958065)) (lf 1008900883859898412)) (node (node (lf 6778363941) (lf 8043681238323460374586) (lf 6778363941) (lf 6778363941)) (node (lf 123159128375440) (lf 1103478676869480486) (lf 123159128375440) (lf 123159128375440)) (node (lf 69826438225983) (lf 972858890352525332) (lf 69826438225983) (lf 69826438225983)) (lf 1144016568994218042))) (node (node (node (lf 79791760533807327459983364) (lf 1035922479140667416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702701) (lf 1008922871877861460) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 630578721601978376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522875) (lf 108864000032838) (lf 3522875) (lf 3522875))) (node (node (lf 1812111379) (lf 981879282806980652) (lf 1812111379) (lf 1812111379)) (node (lf 12617908384) (lf 1130525561388253192) (lf 12617908384) (lf 12617908384)) (node (lf 108203214782563847118798886) (lf 8781532959386884407304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 156132798840844) (lf 123151745384500) (lf 156132798840844) (lf 156132798840844)) (node (lf 13490495625) (lf 1130493676758532122) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 7453160227091591118868) (lf 2023603) (lf 2023603)) (lf 116553870114827)) (node (node (lf 1035923583015338118) (lf 8486484160886587736122) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531272257522515988) (lf 1130511270018580522) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795)) (lf 126450682920971))))) (node (node (node (node (node (lf 155659) (lf 1008922873824018516) (lf 155659) (lf 155659)) (node (lf 2617548809) (lf 1008908578226700346) (lf 2617548809) (lf 2617548809)) (node (lf 121510599237781) (lf 1130525563669954602) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913))) (node (node (lf 109960827576454) (lf 109955995041816) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 9150611997831264501844) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 6124985639985762959368) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 130854232637544) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 1116987273641361452) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 1130484879725854732) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1071931485487693832) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 2214846487) (lf 1008922871206674484) (lf 2214846487) (lf 2214846487)) (node (lf 50033081294923) (lf 137999044558874) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 6051225691885624573972) (lf 1859763) (lf 1859763)) (lf 125351036878859))) (node (node (node (lf 1335435) (lf 119853881704455) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 954873079279550536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14161600663) (lf 1130534360165761072) (lf 14161600663) (lf 14161600663)) (node (lf 3293463) (lf 882793494874718240) (lf 3293463) (lf 3293463))) (node (node (lf 79174300680324) (lf 1026922976333217816) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512784544503578662) (lf 9372063002007264231514) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967070927) (lf 7305586267904576503816) (lf 14967070927) (lf 14967070927)) (lf 3424597)) (node (node (lf 116558232961156) (lf 900814490588217388) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681115941660810297348) (lf 137998105378828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 8781316788803793485836) (lf 7047258185) (lf 7047258185)) (lf 116553869885451)) (node (node (lf 1318945) (lf 126450951569460) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1130512368859136032) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 7305631310497920057364) (lf 16712130743) (lf 16712130743)) (lf 981884783653765174))) (node (node (node (lf 4630814725) (lf 1144037459983581280) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1144024264971468872) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 1103500669115629636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 882795693897973796) (lf 3277089) (lf 3277089))) (node (node (lf 1695883) (lf 136347495530520) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 1130480481410842632) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 6125057697579801018376) (lf 123709890961569) (lf 123709890961569)) (lf 3440993)) (node (node (lf 18143619751945) (lf 9150566939844758159404) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 1130514567077117972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 7305631306099873546252) (lf 61030076833871) (lf 61030076833871)) (lf 94561490010123)) (node (node (lf 12013838499) (lf 8486457137089800208438) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 1130511269615927332) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521802424) (lf 792714905257377812) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 981886982677020730))) (node (node (node (lf 581639) (lf 1144050653854679160) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 126450951569484) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 138003608305758) (lf 1794139) (lf 1794139)) (node (lf 3473717) (lf 1071947978162110502) (lf 3473717) (lf 3473717))) (node (node (lf 10805715085) (lf 1144037459110920216) (lf 10805715085) (lf 10805715085)) (node (lf 69823216705567) (lf 138001058430984) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134550210374361710628) (lf 7305703361494888349704) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359091)) (node (node (lf 837756402512576650) (lf 100062672109620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 48933166948361) (lf 1130500273559961622) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 882782499758440460) (lf 811059) (lf 811059)) (lf 1116987274916986924)) (node (node (lf 94569074278532) (lf 981886979388571706) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916739) (lf 1130512369261789222) (lf 14295916739) (lf 14295916739)) (node (lf 140204511772910) (lf 7969687076654419230742) (lf 140204511772910) (lf 140204511772910)) (lf 981894679258415176)))) (node (node (node (node (lf 548883) (lf 1026937272601968724) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 9150620990736868098106) (lf 7046750217) (lf 7046750217)) (node (lf 9003002018649834406036) (lf 138000520953904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221))) (node (node (lf 352267) (lf 123151745187864) (lf 352267) (lf 352267)) (node (lf 3557187603) (lf 8412724223781565628506) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 666607515802435592) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 972885278631592004) (lf 3342661) (lf 3342661))) (node (node (lf 14161240211) (lf 819749695282135084) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1103472078054785036) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 6051198665889813790732) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94560952975371)) (node (node (lf 4228112411) (lf 1117009263874179124) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1130522264061280282) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 693635710636474388) (lf 2007269) (lf 2007269)) (lf 136348502523956))) (node (node (node (lf 1597603) (lf 1117012563684425818) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 9150566955237920948296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 999917878626533526) (lf 16845832296) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3490073) (lf 6494001601647080685604) (lf 3490073) (lf 3490073))) (node (node (lf 385041) (lf 981894675969933336) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 9150621011627589025888) (lf 101717107859607) (lf 101717107859607)) (node (lf 9371954918371161129118) (lf 828747002958528520) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227993)) (node (node (lf 10256524826167014998022) (lf 1026915279751970860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377215173) (lf 1130491477332590612) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181262891) (lf 6272586616372495335436) (lf 7181262891) (lf 7181262891)) (lf 119856096296984)) (node (node (lf 10625756950164884619280) (lf 7379535399074901999670) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214727) (lf 134700912672800) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 720657311219318804) (lf 2023655) (lf 2023655)) (lf 1026920777309929483))) (node (node (node (lf 13221568645) (lf 125351439925259) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 116555346772044) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12691792317210304249880) (lf 1130525565549002822) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863))) (node (node (lf 1433759) (lf 1035944469373550616) (lf 1433759) (lf 1433759)) (node (lf 1414162721943142426) (lf 1130485978969063432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 738665112659066888) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 10330320810210796666888) (lf 9150593961442522431532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15503794375) (lf 1130525562193559572) (lf 15503794375) (lf 15503794375)) (node (lf 13503584176538181550126) (lf 7969732107153134878732) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 837764092583575559)) (node (node (lf 15235080355) (lf 8486484158687564480566) (lf 15235080355) (lf 15235080355)) (node (lf 15101190345) (lf 1103500666968145956) (lf 15101190345) (lf 15101190345)) (node (lf 2056379) (lf 7453376399873705295892) (lf 2056379) (lf 2056379)) (lf 102261695397895))) (node (node (node (lf 1630343) (lf 819749693805658136) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1144050653250650188) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224209946) (lf 5534653800828964536328) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424567) (lf 972870984980430890) (lf 3424567) (lf 3424567))) (node (node (lf 11879456905) (lf 1144040757645852696) (lf 11879456905) (lf 11879456905)) (node (lf 96114251522628260181950494) (lf 1130511267736879112) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099004218327990436) (lf 891813890416492552) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408249)) (node (node (lf 8043618172539877081226) (lf 1008916274136809524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12101532535098123517960) (lf 1130514567211335702) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2056437) (lf 5682272796012252938260) (lf 2056437) (lf 2056437)) (lf 102258474123275)) (node (node (lf 125355869642884) (lf 102261695545402) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728659) (lf 134701315325990) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 7969714098252183502870) (lf 3227907) (lf 3227907)) (lf 1117002667811340360)))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 9372062984415078187066) (lf 7046832137) (lf 7046832137)) (node (lf 14564352199) (lf 1130512369932877872) (lf 14564352199) (lf 14564352199)) (node (lf 3260687) (lf 972862188887408666) (lf 3260687) (lf 3260687))) (node (node (lf 1400971) (lf 136347495333912) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 1026940568922259546) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424664121374) (lf 7969660047360073564168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260743)) (node (node (lf 5704458261) (lf 819749697295401004) (lf 5704458261) (lf 5704458261)) (node (lf 15235342531) (lf 1130496974353940492) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266648)) (node (node (lf 6375858207) (lf 1117012562409111604) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 1103472079396962336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 7969687075554907602964) (lf 8121147495) (lf 8121147495)) (lf 837769590141796363))) (node (node (node (lf 1409359877) (lf 1026943869403299936) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 9371954905720602493000) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568218308758) (lf 138002265882686) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3277083) (lf 7969759141945038684196) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 109958276907032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828762948696850582) (lf 1035953265735155812) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457315872) (lf 693629116385280008) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 12282224791) (lf 1144008871808434220) (lf 12282224791) (lf 12282224791)) (node (lf 1026937276696404162) (lf 1130496974890811412) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 876621) (lf 7305604284502109274124) (lf 876621) (lf 876621)) (lf 126452897726488)) (node (node (lf 1335331) (lf 837769593363054646) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 1130494776941264932) (lf 7449731143) (lf 7449731143)) (node (lf 66528440295513) (lf 7969732111551181389844) (lf 66528440295513) (lf 66528440295513)) (lf 1116992772206690358))) (node (node (node (lf 11074183301) (lf 126453166194790) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1144034160575987788) (lf 3288719403) (lf 3288719403)) (node (lf 14564368585) (lf 1130522267282505802) (lf 14564368585) (lf 14564368585)) (node (lf 3260715) (lf 891813892429758502) (lf 3260715) (lf 3260715))) (node (node (lf 1187857) (lf 1026940568519524376) (lf 1187857) (lf 1187857)) (node (lf 1126003273486385306) (lf 1103472077786349576) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 3959644179) (lf 1035922479409578028) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 747674510937079820) (lf 17114718415) (lf 17114718415)) (lf 94567328743468)) (node (node (lf 1351717) (lf 1035927976967716918) (lf 1351717) (lf 1351717)) (node (lf 15101141137) (lf 1103512761596231716) (lf 15101141137) (lf 15101141137)) (node (lf 2007229) (lf 7969903248337021779988) (lf 2007229) (lf 2007229)) (lf 1116994971229945914))) (node (node (node (lf 40133852274697) (lf 954857684640038936) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 9371927890719907987540) (lf 1450033) (lf 1450033)) (node (lf 121510733439131) (lf 6493884492663606050824) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440955) (lf 972874283515314224) (lf 3440955) (lf 3440955))) (node (node (lf 1450129) (lf 819749693805723692) (lf 1450129) (lf 1450129)) (node (lf 12416589985) (lf 1103500665089097736) (lf 12416589985) (lf 12416589985)) (node (lf 61029942616103) (lf 7305793433487435923464) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 2214764557) (lf 1117002666804314164) (lf 2214764557) (lf 2214764557)) (node (lf 13490512009) (lf 137998776467478) (lf 13490512009) (lf 13490512009)) (node (lf 2056439) (lf 6493929535256949604372) (lf 2056439) (lf 2056439)) (lf 5100699659)) (node (node (lf 127005875298467) (lf 8412670162993851039802) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972369429) (lf 1130500274902138922) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 972859989864153110) (lf 3318163) (lf 3318163)) (lf 125353386082380)))) (node (node (node (node (lf 1204359) (lf 1008926169741606923) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1117002666804346952) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564253847) (lf 1103503966308384816) (lf 14564253847) (lf 14564253847)) (node (lf 3162391) (lf 7969741125347505913888) (lf 3162391) (lf 3162391))) (node (node (lf 5167751181) (lf 981884780365135896) (lf 5167751181) (lf 5167751181)) (node (lf 169328347856916) (lf 9150621008329054142554) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195727) (lf 5903633718300100444168) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 10000416900) (lf 9371783753541599313964) (lf 10000416900) (lf 10000416900)) (node (lf 55530505183301) (lf 1130511268005314572) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 7453151215494289850380) (lf 8121032807) (lf 8121032807)) (lf 109960223064088)) (node (node (lf 10671579287) (lf 123152416636980) (lf 10671579287) (lf 10671579287)) (node (lf 113263322349706) (lf 1103478676466827296) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798647) (lf 6272613642368306118676) (lf 7986798647) (lf 7986798647)) (lf 954863185621057590))) (node (node (node (lf 2483134469) (lf 123154631311456) (lf 2483134469) (lf 2483134469)) (node (lf 3020251149) (lf 1035937872572366920) (lf 3020251149) (lf 3020251149)) (node (lf 53332287332377) (lf 16845176894) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 8781442902787499622436) (lf 3490077) (lf 3490077))) (node (node (lf 1433745) (lf 119852807847960) (lf 1433745) (lf 1433745)) (node (lf 1107986675685179542) (lf 1144039658134257764) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101321433) (lf 7231844327605877866504) (lf 15101321433) (lf 15101321433)) (lf 3277151)) (node (node (lf 48929945346069) (lf 954857686116761644) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026937276495052932) (lf 134700107022356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 630829) (lf 6125039685380314759180) (lf 630829) (lf 630829)) (lf 136348502523928)) (node (node (lf 3422871587) (lf 981884780365316150) (lf 3422871587) (lf 3422871587)) (node (lf 1827023) (lf 1130500274499485732) (lf 1827023) (lf 1827023)) (node (lf 206716307046488) (lf 7969741118750436147220) (lf 206716307046488) (lf 206716307046488)) (lf 954865384644313146))) (node (node (node (lf 1105927) (lf 136348770959466) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 1035953265466703948) (lf 4228243499) (lf 4228243499)) (node (lf 16711885001) (lf 134704670769240) (lf 16711885001) (lf 16711885001)) (node (lf 3309873) (lf 101166210678822) (lf 3309873) (lf 3309873))) (node (node (lf 2214731785) (lf 1026943867054456856) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 1130496974085505032) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 828755799051681800) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 1144008871808679980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57730333745223) (lf 1103472078725873686) (lf 57730333745223) (lf 57730333745223)) (node (lf 1949872) (lf 765688909446594572) (lf 1949872) (lf 1949872)) (lf 1026915282100977708)) (node (node (lf 6778429477) (lf 8486403096093294919738) (lf 6778429477) (lf 6778429477)) (node (lf 1728595) (lf 1130500274633703462) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 999880488116797460) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144016568389681163))) (node (node (node (lf 79174032212100) (lf 94565113888792) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450159) (lf 9150593983432754987092) (lf 1450159) (lf 1450159)) (node (lf 9224371956933029675210) (lf 5534689829625983565832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211583) (lf 1071965575314260038) (lf 3211583) (lf 3211583))) (node (node (lf 1812127763) (lf 1008900880973856812) (lf 1812127763) (lf 1812127763)) (node (lf 12349472928) (lf 134699302060040) (lf 12349472928) (lf 12349472928)) (node (lf 131407143526599) (lf 7969885227341442498568) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 156132396138508) (lf 125351037075508) (lf 156132396138508) (lf 156132396138508)) (node (lf 119310502109321) (lf 1130494776270176282) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056419) (lf 7969669061156398088212) (lf 2056419) (lf 2056419)) (lf 116557561364532)) (node (node (lf 1035927981061849222) (lf 981886980462428218) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531270608053633044) (lf 1130512369530224682) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 828750302701420570) (lf 3547567) (lf 3547567)) (lf 9329000524))))) (node (node (node (node (node (lf 286731) (lf 1008922874092453972) (lf 286731) (lf 286731)) (node (lf 7046750245) (lf 8486529196882861523002) (lf 7046750245) (lf 7046750245)) (node (lf 119311307415701) (lf 138000118644778) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 7969714100451206758426) (lf 3260681) (lf 3260681))) (node (node (lf 1138699) (lf 5100699672) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 9150621005030519259220) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 6272559592575707807752) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 118754235842622) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1144008871808237612) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1130485979237498892) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 5534689831825006821388) (lf 131407143297191) (lf 131407143297191)) (lf 3506559)) (node (node (lf 4228128799) (lf 1026937269984591924) (lf 4228128799) (lf 4228128799)) (node (lf 58829174317131) (lf 1130511268944838682) (lf 58829174317131) (lf 58829174317131)) (node (lf 1728691) (lf 6125012668180596998164) (lf 1728691) (lf 1728691)) (lf 126452897726516))) (node (node (node (lf 1597579) (lf 119856096428122) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 9150539933640156676168) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577716423) (lf 16845832254) (lf 16577716423) (lf 16577716423)) (node (lf 3326231) (lf 909815092638990368) (lf 3326231) (lf 3326231))) (node (node (lf 94567664820362) (lf 102261695397912) (lf 94567664820362) (lf 94567664820362)) (node (lf 11437512784544503578646) (lf 8486529217773582450784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114587355) (lf 7969669054559328321544) (lf 17114587355) (lf 17114587355)) (lf 3490133)) (node (node (lf 14228299908) (lf 9371846803936382615596) (lf 14228299908) (lf 14228299908)) (node (lf 117111478853827) (lf 1130534357749841932) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032777) (lf 675616916899020812) (lf 8121032777) (lf 8121032777)) (lf 116557561364504)) (node (node (lf 2214846489) (lf 1117019159478976564) (lf 2214846489) (lf 2214846489)) (node (lf 5167996941) (lf 1130514567882424352) (lf 5167996941) (lf 5167996941)) (node (lf 17114783975) (lf 7453205263087864905748) (lf 17114783975) (lf 17114783975)) (lf 1008906378532012043))) (node (node (node (lf 9463472261) (lf 1035953267681312868) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 9372062992111659581512) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287234073) (lf 1130525565414785092) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227941) (lf 972867686445547556) (lf 3227941) (lf 3227941))) (node (node (lf 1302663) (lf 981901273039798296) (lf 1302663) (lf 1302663)) (node (lf 34638576115739) (lf 1103463281693196296) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304993) (lf 6493992579054663139336) (lf 15101304993) (lf 15101304993)) (lf 3490145)) (node (node (lf 48930482233365) (lf 9371927868729675431980) (lf 48930482233365) (lf 48930482233365)) (node (lf 12027736542807803314182) (lf 1103500665894404116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324303) (lf 7453205258689818394636) (lf 69826438324303) (lf 69826438324303)) (lf 94567328546860)) (node (node (lf 15235063971) (lf 954863183674900534) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 1103490771363348516) (lf 14966972615) (lf 14966972615)) (node (lf 136905573990584) (lf 972858889278570516) (lf 136905573990584) (lf 136905573990584)) (lf 1008908580441292858))) (node (node (node (lf 1122439) (lf 1144050653250650123) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 1117019159478976588) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 1130534363252768862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 7969786166841337839658) (lf 3506485) (lf 3506485))) (node (node (lf 11879456909) (lf 125351439925272) (lf 11879456909) (lf 11879456909)) (node (lf 11732412989545260630046) (lf 134699301715976) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 125909316706469) (lf 792708308187611144) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 981871590588432522) (lf 102261695397940) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57729259970569) (lf 138001058545686) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 891789699013197836) (lf 679987) (lf 679987)) (lf 100059182432267)) (node (node (lf 125355869642914) (lf 1008908577555447866) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916691) (lf 1130514568285077542) (lf 14295916691) (lf 14295916691)) (node (lf 140204511772894) (lf 828750302432985110) (lf 140204511772894) (lf 140204511772894)) (lf 1026930675532202056)))) (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 9371981919621785370682) (lf 3288637449) (lf 3288637449)) (node (lf 9002984002601856041108) (lf 1103489672657010736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7305703371390492999706) (lf 3162383) (lf 3162383))) (node (node (lf 614411) (lf 125351036878872) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 8486511200076538052698) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 7231790284410349322248) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 972886378143219782) (lf 3162439) (lf 3162439))) (node (node (lf 7748434236364146507923) (lf 7822239236948668891180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 6124985642184786214924) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 94567328481304)) (node (node (lf 6375596059) (lf 1144030862041055284) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 1130525562596212762) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 7231817312605183361044) (lf 2007253) (lf 2007253)) (lf 136347495333899))) (node (node (node (lf 7158066364012550996100) (lf 1144034160575987719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 9371927884122838220872) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1108007568621060246) (lf 138004682702958) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3522841) (lf 828753601907441700) (lf 3522841) (lf 3522841))) (node (node (lf 647185) (lf 1008916274136809496) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 9371981940512506298464) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 693629113566707720) (lf 1843297) (lf 1843297)) (lf 3277145)) (node (node (lf 10256632915856673923078) (lf 1035922479140929580) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111478853765) (lf 1103472078591655956) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 828747003226963980) (lf 61030076604459) (lf 61030076604459)) (lf 123154362794008)) (node (node (lf 15100813471) (lf 8043618185729653817398) (lf 15100813471) (lf 15100813471)) (node (lf 6375989323) (lf 137999447556128) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 6125057704176870785044) (lf 16577781943) (lf 16577781943)) (lf 100064618692662))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 1117009263874179148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12691900403601361141784) (lf 134703462809670) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3457321) (lf 792724800862027814) (lf 3457321) (lf 3457321))) (node (node (lf 1695903) (lf 116555346771992) (lf 1695903) (lf 1695903)) (node (lf 102816351084699) (lf 1130488177992351752) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 8781388844198808289288) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 10330573015638421438472) (lf 1026915280154820652) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15503777987) (lf 134700107366420) (lf 15503777987) (lf 15503777987)) (node (lf 17114718439) (lf 6494001588452941152268) (lf 17114718439) (lf 17114718439)) (lf 837764092583575563)) (node (node (lf 12013887651) (lf 981884781439172662) (lf 12013887651) (lf 12013887651)) (node (lf 1695945) (lf 1130525563267301412) (lf 1695945) (lf 1695945)) (node (lf 2056413) (lf 7969885233938512265236) (lf 2056413) (lf 2056413)) (lf 102263641948218))) (node (node (node (lf 1122313) (lf 837764092583575576) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 8412697198885266473044) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 5682227753418909384712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 101166881767472) (lf 3522871) (lf 3522871))) (node (node (lf 1187977) (lf 136347495776280) (lf 1187977) (lf 1187977)) (node (lf 12685090993) (lf 1103490769484300296) (lf 12685090993) (lf 12685090993)) (node (lf 134155788124324) (lf 972878683709308936) (lf 134155788124324) (lf 134155788124324)) (lf 3424633)) (node (node (lf 2214813717) (lf 1026930672914726964) (lf 2214813717) (lf 2214813717)) (node (lf 13490512069) (lf 1130522263792844822) (lf 13490512069) (lf 13490512069)) (node (lf 2007267) (lf 5903633724897170210836) (lf 2007267) (lf 2007267)) (lf 102263909990452)) (node (node (lf 1368103) (lf 1116994970222952506) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 137999850209318) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 720658410730946582) (lf 3252619) (lf 3252619)) (lf 1144024265575612488)))) (node (node (node (node (lf 1204357) (lf 1117009263874179083) (lf 1204357) (lf 1204357)) (node (lf 1333122667527847972) (lf 1026930672914759752) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14564352151) (lf 1130514568956166192) (lf 14564352151) (lf 14564352151)) (node (lf 3293455) (lf 6494001599448057430048) (lf 3293455) (lf 3293455))) (node (node (lf 1663115) (lf 139646432870424) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 9150612001129799385178) (lf 12550824099) (lf 12550824099)) (node (lf 12913288357932668928030) (lf 8191020976244990836744) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342663)) (node (node (lf 46732801155093) (lf 837764093791649836) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235375299) (lf 1103478675124649996) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 666609714825691148) (lf 66527500755045) (lf 66527500755045)) (lf 100064886702104)) (node (node (lf 10805829787) (lf 1144034160575987764) (lf 10805829787) (lf 10805829787)) (node (lf 99740291233317385855918090) (lf 1130493677161185312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 693635713455046676) (lf 8121147447) (lf 8121147447)) (lf 837769595577647158))) (node (node (node (lf 2483101701) (lf 1035951068658057312) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 8486529204579442917448) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 138003205521470) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 1187979) (lf 1117002666804314136) (lf 1187979) (lf 1187979)) (node (lf 1107986675685277862) (lf 9150621013826612281444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 193520556818464) (lf 6125039683181291503624) (lf 193520556818464) (lf 193520556818464)) (lf 3440987)) (node (node (lf 819742003734659206) (lf 8265096202707324796972) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 954873085387358340) (lf 1103478675661520916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 876589) (lf 7453178237092054122508) (lf 876589) (lf 876589)) (lf 7113736199)) (node (node (lf 2617548835) (lf 9371783759039157452854) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 1103475378200330276) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 738671709728833556) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1116992771199516683))) (node (node (node (lf 13221666949) (lf 1117019160485757030) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1026943867054456908) (lf 3288719399) (lf 3288719399)) (node (lf 16711885013) (lf 1130525565817438282) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867))) (node (node (lf 1140957193) (lf 119853881704472) (lf 1140957193) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 1130493675550572552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 6107127827) (lf 9150620983040286703660) (lf 6107127827) (lf 6107127827)) (node (lf 48933166964805) (lf 1130488178931875862) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718383) (lf 828755799320117260) (lf 17114718383) (lf 17114718383)) (lf 954857688331354156)) (node (node (lf 3557072931) (lf 9371981917422762115126) (lf 3557072931) (lf 3557072931)) (node (lf 1646737) (lf 1130534359360454692) (lf 1646737) (lf 1646737)) (node (lf 1810621) (lf 909808495569223700) (lf 1810621) (lf 1810621)) (lf 1116994970222805003))) (node (node (node (lf 4899086345) (lf 1008900880973791256) (lf 4899086345) (lf 4899086345)) (node (lf 3288702993) (lf 8412724220483030745172) (lf 3288702993) (lf 3288702993)) (node (lf 121510733373595) (lf 7305541231908302716936) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473723) (lf 1071953475720249392) (lf 3473723) (lf 3473723))) (node (node (lf 1204243) (lf 94563100688428) (lf 1204243) (lf 1204243)) (node (lf 12617973936) (lf 1130522262853320712) (lf 12617973936) (lf 12617973936)) (node (lf 57731273252903) (lf 7969876220142187741192) (lf 57731273252903) (lf 57731273252903)) (lf 3539321)) (node (node (lf 1279039888104259596) (lf 116553870311476) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 119310502125705) (lf 1130534358420930582) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 828744804740546580) (lf 2023651) (lf 2023651)) (lf 9328754740)) (node (node (lf 127005875364007) (lf 954865382698156090) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 138001058709546) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 6051252716781923729434) (lf 3350935) (lf 3350935)) (lf 125351037075467)))) (node (node (node (node (lf 1335431) (lf 1008926172627337306) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 8265096218100487585864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16577667223) (lf 1130525564072607792) (lf 16577667223) (lf 16577667223)) (node (lf 3211543) (lf 747685506053357600) (lf 3211543) (lf 3211543))) (node (node (lf 81000834017446539126980612) (lf 100062672109592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328347742228) (lf 9371981937213971415130) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321423) (lf 6124994647185017716744) (lf 15101321423) (lf 15101321423)) (lf 3244363)) (node (node (lf 116558232961156) (lf 900814488574951468) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042054213) (lf 1130512367516958732) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 7969660049559096819724) (lf 7047274569) (lf 7047274569)) (lf 5100470283)) (node (node (lf 14966579355) (lf 125351439925300) (lf 14966579355) (lf 14966579355)) (node (lf 119860593516682) (lf 1130500274231050272) (lf 119860593516682) (lf 119860593516682)) (node (lf 17114800375) (lf 828750302298767380) (lf 17114800375) (lf 17114800375)) (lf 954863182198259723))) (node (node (node (lf 4630618117) (lf 1117015861950873696) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 9150620998433449492552) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865737) (lf 138004682096702) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 972878685588357156) (lf 3522845) (lf 3522845))) (node (node (lf 1695889) (lf 125351037075480) (lf 1695889) (lf 1695889)) (node (lf 1107986125593821334) (lf 1117019159479009382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025179297) (lf 7305631303900850290696) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 18143619768329) (lf 9150539918246993887276) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276696404100) (lf 137998641905684) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1639368545190641708) (lf 6272613637970259607564) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 136347495104523)) (node (node (lf 6644097059) (lf 1026920777310109750) (lf 6644097059) (lf 6644097059)) (node (lf 1958095) (lf 134702523777060) (lf 1958095) (lf 1958095)) (node (lf 136905775325369) (lf 747678908983590932) (lf 136905775325369) (lf 136905775325369)) (lf 954865381221548043))) (node (node (node (lf 73735) (lf 139647037456490) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 125351439925324) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493385) (lf 138003205652568) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413))) (node (node (lf 3288473609) (lf 1035951066443415576) (lf 3288473609) (lf 3288473609)) (node (lf 1548461) (lf 1103478674856214536) (lf 1548461) (lf 1548461)) (node (lf 7047258149) (lf 7305676339897124077576) (lf 7047258149) (lf 7047258149)) (lf 3309935)) (node (node (lf 102815008776339) (lf 100060658843700) (lf 102815008776339) (lf 102815008776339)) (node (lf 48933166964745) (lf 1130493676490096662) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931)) (lf 94565113888779)) (node (node (lf 88255274414894044026257412) (lf 9150485882748046737466) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6107603027) (lf 138001058676774) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 828747003898052630) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1144016569262653498))) (node (node (node (lf 900799099506311300) (lf 1116987273641295896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450157) (lf 9371954912317672259668) (lf 1450157) (lf 1450157)) (node (lf 9224371956933029675162) (lf 5682263782215928414216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244351) (lf 111063023288394) (lf 3244351) (lf 3244351))) (node (node (lf 10134659219) (lf 1026915279751774252) (lf 10134659219) (lf 10134659219)) (node (lf 103366442483872) (lf 137997836943368) (lf 103366442483872) (lf 103366442483872)) (node (lf 131407143526567) (lf 891787499989942280) (lf 131407143526567) (lf 131407143526567)) (lf 3359103)) (node (node (lf 156132798791692) (lf 7114162228) (lf 156132798791692) (lf 156132798791692)) (node (lf 14564270217) (lf 1130496975293464602) (lf 14564270217) (lf 14564270217)) (node (lf 2056403) (lf 8191029990041315360788) (lf 2056403) (lf 2056403)) (lf 119855827861556)) (node (node (lf 1035927981531652230) (lf 9150566947541339553850) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531272257522401300) (lf 1130514568553513002) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3383707) (lf 720660606935629850) (lf 3383707) (lf 3383707)) (lf 136348502523980))))))
set_option maxRecDepth 524288 in
private def p28301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c62e585cd13fa3acc2bf81011e02067c61c848f0866281422d82c2854f0a9c4b282a70ada15f414482cb0ce21c0432f829b03aa077427589d28cdb164c2dc42a7854e309a335cf370ca50a9e1538ff1170a19ac60682f517423c94161812903aa031c05d819f187223847fd813f1ebe2ba2335c0930ba2172c2e682751fde0bea2fcc6fd0d690a9e7fe859b051e17e416586710cea19ec38086f10d0e197c336870905360a9c0ee81290cd60b0c613466b99d615b42be84eb091a172c2ba857f152a123c7fc8aa88bf33ff42fc89a90e063bec3354703851e166c1538129200233ac77d8702a003172c4c985750afe12342478ff9133917e62cd85f91ffe16e43768efb8dfa19cc77d4fff8ada15f429184eb133d17e614785f89ff73fec09d804b15d13ff614782cb0ce21c0432f856d0afa17244d5829b03aa07742758abc91c312342e585750b9215fc47888d7091e3fe44704ffb827204ec5d08ebb15d13fe622d842e9fef15042ae4ff58b9a3fba377c6f10ddd3fce30b80b49fe32e140f68b689fdf065c0b44fed96ce07b45c146a38dfa1a8a7f5c28905393fa62e882fa9fcf0e8c61a4fe584622fe27f1cb930b96172475985db1d4a2e3a7f0c45308193f7e144829a9fbb30d41d88c3e9fb7024c2e6822f045a00a40668f009fb3065c79241ed833a07b27ebc0931fab172c2e68fd3820205aa77dc28f05c20b2a37fc7010dfe3bea7e8cb7f0a5e2e2a7dbc04b1f6d3aae7558ace9f9f10d47e6c5cb0b923a927e5c3bf01a53f2612a825717b13f1e1e584ac9f8b01247db4f9987660ebc7cc4fc38a0e10d27e0c20f17693efe0718f7a9f7b07040f24fbb842a2eba7dcc21517212c9610a8b249e3702ec0608f1a9f4b3e947dc8b0502de2c227dcc17502e22caa7dbc06701de01f27d3c12b01fa03e4595454980c6185432580b50a9207ca7c4cfa71f122c527dac0e300f93ece03380ef1f630dd40424faf8b962ffc76c8bfc9f5b1ba43244fab81be036c5624fa98406082456b4fa7847e08dc5dc4fa596162cb40b98b789f47190c302c6e90c093e862e58af31db22bc27cfc2a10bdd3e76030812c9f37172c1d883b51f332f9c76c8be48bdf01842f74f978e0219c27cac4f509f231427c9c5cb1f23025c1cf4f8f81c2037c5694f8d85363e2e77c85b89f1308d45874f8780923b327c2cbe709f2312a7c1c5cb16fa2e2c27c8ed917113e060748f329eff1bec3284f7d8c1e1be43054f7b81223d1a7b6c3b91ed93de61d883b5189517de34b80b50bee18627bbc61301693dd637486929ee7018c0328be49ee306d41184f6f89f23da27b6c0911ed7172c1cf4f69860e0d2a7b3c5cb07620ed47b2cc171db230527b1c52f060e119c1cc41ed812607b27b0ced918993d7e03e804900962cc27aec04900f93d6e04b83b901a53d660b88b189eaf05c45cd4f558dd218827a9c57d0aea3d461dd850a8bdf02d430985ef0c4204c232ec0b50c2e09e42fac5f50cb93d3e045808d16fd3d3602881e49e97150c4804f498df218727a3c04701453c7e05a8f1f0c013d1636e8634978b2f1456b835b17913d0e1b783389e8313c41a54f3f831604aa79ec2511e77070c118468f8df21a3a78ecf1d02e202445934f39816a184c79bc5ef1e6b18840964f3380a2028a798c0ff026d3cbe31186dd0c953cb630e86f90c01186e37d861a9e570dd42154ec7812e3b1a794c5f50c993c9e76c84349e43011c03e41ed8b9a172c79041e783ce00640f64f258b9a172c791c09302d13c86083816c9e3f1be43074f1d82de05c45aa8b271e37013c0514f198b960ecc1d78f1798a63b6462d4f1597ae3c4e0e081f88107019c0414f11880e048a787c57d0ada012c02684ec9e1b01340404f0b9d3616da784c01b1e0f00b40f24f05809a3a7a781c0eb00f93c062e685cb0cdf024c0b645ff8a9e17922fec5fd0cdd17e616586710ce617fc2fc865f0dd619ac14d85b9040e0a922e2c58f08ae17120e5c1cb039a162277fc5950a3616da77ec15902f13bee2c985e09df31bb477bc6fd0cc13bd60e3802e99d7166c2f04cdd835612d2656c63b0d4b1bc4352462d99d633741648cac8bf717ec31646b38e021aca779c58b0b813bc62e682d305aa0a5c1154eef8c76198e37886629ddb0a0c13e80d29dd700a401584da9dd30744137822a9dcf09b411544b389663b9637786f10d893b8e2c684e89dc3005c01583369dbf10a4210810e9dbb019c76dc0ed00f93b6604b83c106220e8a76bc0ff02393b5608e802903d10b5e2e682dd05ad3b4e2e682d69da30b7c2ec4ecf817e033c0d94ecd80ce03ac03f4ecb8d2a3b2636e8622838f07140e385889d8f0f0c1d14ec58b461702761c06701e60dfc03f4ec18aee160c21744b7891e12da75fc0eb1d7b06640d94ebb81d63ae6033807c9d6f03ac033837d00fd3ad607f811e8b8f162c2e34eb38b9217345094eb180ce3abe0768080886715d4217442d886615e42164ead898e1762755caf308ce2bea754c42f085a16b4753439b812e0c2c1cd4ea7877601b41b7830906a53a960cd84c11d470ef42564ea180ce0eec1ba83529d3f019c077837b00fd0e6e1dc839a9d3b165c22485ba8d9b09bc11643d58dfa1b321e6c3cd07aa034a74dc6eb1d331c0437f4e97821a059a74ac527088a16f21f3c5970b750f961f283e7005d) (q (ReplayFast.packedGroup 6 0x2db476c8b6a965b2cb41184fd5832e2e8409f818100be3f5459f80f902593f560608fd49fa730341518b648a8b096c0dd808d0b92185432580b503e613c42a285591e32319a32bc617043e1afc32b4f3b8b9a2ef45fa80951e753f167e28b929d5f070c7574fc5859230227e1c3a3182d3ee60e1824c9f4f099c5ec46978d0a1a5a7bec0910b9a090c1164f5f9efa02d27a9c051048a070c0f24f3781ba3f645cc4f0d97ea0b246064efb812a1982757c5cd012a090411749d98276276242fca9510bd33ae0ac88d4975305cc58d4b3b82e22c42598c0fd025519d60358674965b00a40b54b2b811a087a544c5511ea5235e04985cb0b9a2cea171c1d71fb20b8a431c5d10b9a094412787af84ce08c2330c5cd0cc10b8e0eb81ed0126172c2e682e30f5e051409f8fd316511c267e1855885c7075c544819f0302033c0f685c911e21c2417188631fe10b8e2e681d70126172c17188a781ee05aa171c0dd0b96235c39c85cd114e1724478805f03ae024c0b482a10256187431186f90dba190430a81ad091e05ac61c802b05c60e8c05a8c57070a230a384c5c911e22e845d585db0e122ec2544cf2503ad19ce37e867293ef3d5432149d9828a2d6a3d7c1ed16b604ec338cfd71659075e2e8867105f6075c59587af159e1ece03380491e051ebe522867183ae2cac338873780ce012476d4671959e075c59581690b0215d42e485cd0ce22d5c15c82bf05820bd45bc813f11e2229c477889305120a7433486870dee19b41098b7b00aa070433dc27f03c919c60eb8b2b01fe19ec5be82050ce119ee0b482ad170519c65bd82e580aa0472153c09101ce091c79941d782d22e0c16081d713520a9c7ff8b9083af044c0eb42a785ca0a9c56741d785ca2b3c0eb8b7d0ce20a9c5bd467180ce077410188e717023c3c76d41d78e721734453873b0e6e172447882e5159e2e0c0b4811105420ab45ab8b8503223e9c17186230dba19541538b7b03ae07641108b7f0cc307241368230854f17441538ebb1dba0bea172c16917060b0408885c90b9a19c447888a70e72224c47782e50dfa1bb4336851d042a084c10688e917022dec5be81f504fe0a9c0f242e58512017c0b482a10cc219cc14d82cb059a075c0ec820505c60b941108b7d0ca60ab43748b570c423e9a338c13b028a2d5c5bc82ad05ea2df41048b80854f04442e7856d0afe016420882a7112604544c542a78226046446741698b920a9c338867b02d22cac3d782e113ee044c4d547af8ba20a9c3d981a505f605a433d8fa501ce2cac33889f71662051456741698b96173404987af033e05a23d7c2a70ce219ec3d98a890f5e27645a68139113d27662e489d9034a176c3848b55027227da544c5c90f5e27640f681a51e4a067c431cb710bb61c245bb45f38cae004435f85f28f5f07b42e881a505f61ebc2e482e110c62ea45b0867515122d7a5d4c8631e4a024c2e881a505f6172c2e6816b017607b45948093002e2dbc0ba8b07048e028a5b7cb5f040e2dd2431c8631e492ac613481f890c70a8c04987af0b961734066886302d600a40fc8b3302ea2c42431c0bb0126172c2e6816b002e0292327c6e30c9d1ece15386710f5e17442e487b305c2218c17d8b7903da2d6c1518b990cea2e5c544c9ab03b209fc4ae48638cf6218c7ec8b2a90c7172433882a705c2218c2e585cd1fde19c415382e10cf6173c2b685c90afe2e0c5b78a89156210325b7c2a70ce20b844fb85c9022e26aa558c45705851ece55887b30b9619ec2e68b6f1fde2caa5b7c2a70ce227dc5b7813b1fda0bd452287b30b963fd25b7cb6f0f66172c2e68fef159d2dbe33d8671054e03ac598c7af0b9e15b42bf89f700fa012c0268f0f0822274c4b289c703ba045c5984ab18f6619ec15386710f5e17442e585cd05f62de459681ed16b62ac456980ed169301f459dc01702d52ac609d889e8cf7172c2e6867b01263f4a54aca9516b6052c5664a9582860504569485f96de2ea409f8af68f5f172442f82e10f5d19ee33882a70ba219ec5ab89f7152a2b3c033804900fa03b407582fa952b04fc5c18b7905ea29167dc8b8093ef172444f82e111e1238605d80c71eb919ee15385d100d203fc09b80bb0332068417d8b8f0cf623842ad8b9291c32de42e485db11e206ac558467b971e0a9c2e785c909961c2422c8b93010a176c56788f100f22912338c2a70b9a3acc3e786710cf62d5c47080ff026e06640d08b8f0bb61c245c948e18ce219ec5ab85cb0b922cac4fb8b8f03423a8c2e688e093ef19ec59585cb0b9a27f4759848f140a238645388e1022a27da470c5cf0ada15fc7f047098ba21c0e2ad82fa8cf719c42e687d30ba2172c0f6816902d602ec0cb801702020bec5ad8b2902ea2c1c13f80a28ceb09a478946718b9a26d445382a705461f3c338867517062cac5be82c30cf60bd47f18b8104e23f140fc8acf03821ad61078b7a8cf717445bc82fb028204fc5c68acf08ba03b404246758b9a1f4c2e58fd30ce2173445387cf0ba22ccc59d82c30cea0bec5968269028204fc0fc8b491592006422e8eae8ceb17343e985cb1fdd19c62e68967114e1f3c2e885cf0ada15fc088813b022e27dc206841108ae115416182f905ee2b940788f0c854f0a9c7f88b850b9617343e98c27025219c459f81690b9a065c5d08139114d) (ReplayFast.packedGroup 6 0xe0c1d1802d06020c2c1188bfb17b23cec7d74b1d876e2dd40c0805f011602d430986e90d26184437d869d0ca215240cc80cf0182172c5fb8ed907460c041858f6d17462cec58e8171163d2c7602f84f9068a0d6c0b88b1c9747017c5cc8ba517463cee27c8fec97ef022c1db8bb917c22f4c61a8467178314bc110853d072d2ee62e485cd0bb60b242958a129133172c2e6889917412e4629789fc96eb15240cc88a70a8a03342e585cd01ba037c06b8b7917422eac5d88b9f16163df47b68b9b11332e9c164852f08ce27f22a4c5491131229e2a481a111332d841068b748cd7172c1d883b5200115263358bb9201e04a42c08575057e15141068b91041a081410482a304c2060406780cd00be17242e6808b11322e7c7fc8ffb03760b244db82e70cfe1a0437486dd0c9215240f988a7176122661028209054609840cd8f8f019a22641648f3b05ea2fdc7578bc09133172c2e68899135d403e7fa8bb89fcb14bc5fc4fe383362e82373c6fd0dce15a2326c64d0d7e18940984f8f841a3192799c233043d26c65c7819b16f1226607e808b091a04a40c085750b9217342bf89b70922123c2f789b1085e116444c807513592ee63358b9903362fac78980cd17c215145be808b0302030402f85cd17722f64116823304fe2f7406f82590cb92ee63358b9917c209740cd8beb1e262ee45ee82f517bd2ee62a28b7d0116060405d80c100be037c32e8233046e08d45888f3317692cce7f18bdc96630834611466b978a06043358b33027e069406680c100be17442e68261040a08347c7822d1fca2cc431081710dd219fc17d82e705922c541538bb89fcb15145c84f8f834a174479bc27f05f52cce3358545027e0604066805f16fa2f845988f370c422c440b786e9166619fc78d8f8f17b20974793c2c905cd19ae0d28545027e0604066805f1e4e2df45f0808b01fa3cdc588816f16663c6c1198f8f17b209741648fe9054e2ed40dc866b043d3f8e10a8bee9f1f3df41228fc117b93cde2a2817116f93c9e1518bc497a7033406085cd036a06ec7f24bc58a8a2e1405d80c1175f05bc0b88b3f1636276602780a4914f13c42ac470982e22c52381cc091d5e2f5a338c5591849151606680c10b9617340cf85450ce23cdc5f54671832e067c0f685d11df6229c3848671076e1c0c78c47098b9615d42bf808d011e3c9c5ff46719df6065c0cf81ed0302017c3388bf91736037438489d901691c2677d80cf019a15d42e4857f04ca1c2460449d9975e065c77d8b9b027e3f8a338cbaf032e07b45e289d9027e19c25e2cbd3178a2ebc0c080cf019a031c060805f0b9617340b58029005603dc1d1812b0c461b7430a8695016a097412f81fb186a30fc27885071ed230ca5e9c19700de03747c780d717a62e7a805c25d04aa30327f1cbc5175e060402f8fe30c252f4e0a882e3032e03745858f6d17a62e9a7f1c6e90c4204ba453cefb178a2ebc0cb819f0302017c61c8bab180a0374046825d1fc602d430986e90c42229a7f1c19f019e03042e585cd200a3f8c62b5005819e03342e483ad076231346338ff18a0e15625e2cbc5033e0a842a28beb1ffe2f3c1098c649f3314bc62b4bc58a8a033406085cb0b9a2f1479bcf37165a2f6279bc5451e262f8479b815105c6060402f808d04ba02d430986e90d263e645f3852f17e22fbc10a855b17b93f5602f803906ce01ea7ccc5451e26033c060805f0b963b641d18be506020c2c1a1835b17c53c4e2e58f98978b033c06680c10b9617242e68bc5075e0edc1d98f190ab2141c7f18c4a978b2ebc5e286950dba188c7ea8f131df63fc4802500984ca30227f8cf13178a1a4c374861302a20b8c0cb818100be01bc046825d016a03747c78b9f20122f4e2978bd29e272f1434986e90c260a840cb818100be3ffc8068bc3172e023412e80dd01692f1615080cd018e3fc48058f13019e030402f806f0b962f2c76c83a317920c041858bc50685403677d8fff1771402e7f890089e83033c06680c70182172c61a8ed9074630cc01683011e820802804c2a1019e033406380c10b9607e401683a3042631627f8cefb054205441718ff10a5e3ffc803cbb9200b084c6034fff819a031c7894ff185423fc278ac2a1019a031c78a4ff1819a031c02f81f903fe07042788f691fde2f5c1098c689fdf141c5e4821318a13fb61ad83449fc313c40fd4baf83da2ebc5b2821516e92ebe0f6819f16e23f845b4854516c23bec5b1825d032e2d6c06e818100be023405a86170d7e1b7c06680c7175e2d7c0e081fb09e23fc42ed854c975f07b45d74fe3874600ac0b54baf84262dd22a2c1ed0182172c2e68545175e3f8c7f68b06975f065c7f44545832e01bc5d7854501ba3e3c5cf4545975e3fbc0a882e3032e067c0c080cf019a017c1048205173e3cec2a286dd1ffd400e1db8f1897a7156c5d84baf819a065c102820d1ff23fbc0a882e3033e0604067805f17a6151436e81971ffe2eba800cba71db22e927ffc6230302017c09f812e97a72f4c7578c069ffb1b743404ffb97363abc5cb4ff981ba2eba453c1810182017c2e585cd027e229c0954fef9fde0a8c7fac20d18793fbe0cb85d11fde0bea7f8c55b16ed3fbe0f68fe3160e03042e585cd1fdb05ac0f6819716b604040ba8b289fc707b410282a716bd3f862e583af0766))) (q (q (ReplayFast.packedGroup 6 0x184430986fb0dd218c4328869d0c421c245a18ed916522ec47f18ba718a214bc1ca8223013a08cc0538b0a9653055c0ac81a1047215142a48efb1e9e06040b781711ed62ca458382a716bd2d0e5d2816f02e22d0c58f82a71e363ccc5e447098a923bec11c8709054e401a7b1c1550472152406780cd0b92156478a8ba502e22c7c1538fee85d3152411c815505d22d362e5855b200631348028b7485d3152477d81550bee276412e82c90a8a3d3c0c0805f0b9602d430886150df61b7432886811e820ba46268c6717563b640b7817118ae2d34591852f1e3608cc11142e993b2097416484671e2e176c1744f178b963c5a4ecc5cb186630e476c8467186917de7d78467180905562a285491df63d3c0c0805f1e823d9c0aa8b9316fe3fe412f80b482ab27647a085491df6172c2e681551ec627f45fc8c3f0bee3f862978c349ec73d8c0ab8fe69ec73d8c7f04fbb97f2097c61f4f6393b23d9c7a085450a923bec7a7818100be04a47f68bf9187e097c05a86110df61a742fb8f63186917de2a285491df63d3c7b3818100be27647a08c3f17f2097c05a80cf019a031c06085cb07463eec1858c3082ab0d042ba857f02aa17dc7f3c9d91ece3d0411c85450a923bec7a7818100be2fe461f8ba104be05bc0b880b5167e2c6c30882a71e361bec5e182330bd619447f350098bb612627f0c19b1fc13fe67b38f410a92151406780cd018e03042e58fff07463eec1858b8696bf2d8c5838b5f1e363cce0dc8f329ed7017c09f812c93b315142a48efb1e9e3d9c0c0805f1e823fc405a86150dba1af47b58fff201230245ff8ff917361c242a48efb017603040b789d9166940267a08f6b1ffe0b242a285491df63d3c7b3818100be3fc405a86150dba1a041a080cd018e15f42ba850b03fe0a841735001969a05cc5914fff8a923bec2a282e31ff73f445c943998a5e0e62384c5491df62e6c2a2870916fd3fe60c0819b17ee30127f8c25d20113dae06780c11ed53f861a08fc38aea15fc21a4fbb8c261ba43498301005a017c1ad8fe106893e7e15081f89ecf3d041a08545076a0ecc7bc8b9318ce3db40cd8f59964e05c45d84f418ab608e2338c2f5184d08e611c8c0d0a9208e42a28b81019e03343388f67184a3c5460a83b3075a307c60b819b1eda3d645cf46718a923bec11c8bf504ba15145c082c91e9e060406780cd00be172c05a86110df618c4328869d0ce2305476c8c1718a23c54612852f1e33088c29e83949e2b17247f84c5184ba0b24006800f02ba0e4411246718a8a152477d8f4f04722fd412e818100be02d430986e90d26033c06085cb18460d84338834506020c1c7e14671819e03342e484f109e619c25e7c02d03f11ad61a085750afe17de0cc819b086908e62a285491df63d3c0c080cf019a030402f85cb0b9208e42ac84f10a0e17dc12c86b503362f3c05a86130dd21a4c5fd82151ed231641a5830107452fee10a8c50979f033c06085cb179e31341d7839f18952f3e06780c10b960ecc1d6839f18ad1ad65fd8fba8bef2fec7f182390a92033c06685c90ab2141c27885451df63d3c0c0805f166630f46198c3906c20ecc175c5f7069108e65fd85450a923bec7a7818100be2ccc11c85491df62ccc5fd85d11e2a19ac17582fa8cd70ec433542eb83362fec2a48efb16663c542a28f4f0302017c05a86150dba1a0417585db1362301416482e705423ffc1078bce85d715142a48efb1e9e2ccc0c0805f016a185436e868105d60a8417486b5041e403235ac5450a920b247ff86b49e2b15142a48efb1e9e060402f8bb11f8a066c6338f19016a185436e868105ce083c78a466b8b9619ac1db83b503363d825baced918ad08e67f18ba1170a30fc5fc8c3903322dd45b480b501fa184437d86510d3a3d0429784670732003c11c82209e8306045ba80b50c261ba43498f9f1e813f9e2a48efb17f215147a780cf0182017c2e580370372004411083010a5e3f9a7bccf7918a60eb462d4fed987206845b44f8f8c1e02d27c1cefb042a301a5fdc5d1034a0bea599d00b04b22fe22a4cbfb1666156c2a44c4781be156c5cf4bfb8a920824106855b18452dd62e583af076630d458eced9186515262a488a7914e098c1328be0914f2fc41308c3e8a932dd42a48199114e033406085cd163a2fc45d88c3f18ce2fec6048231038608145eb4bfb8a8a2e4c045818100be3c6405a86110df6194405d82c90376087c1198f1c963b2dd445385450b962c745f58c39171e2fec60282c9188e0ec41da8f619ec2315a623cbfb180a06ec2a28b8f0116060406780c100be172c05a86110c261bec37486510d2608942978c571db20e8c6268301061613e47f68c4697f7033406085cd0462070c1028bce963b15240cc85d105f60edc5ba85450302033c060805f0b962c741718b7d17f63d3c5bf8fd1016a14bc76c83a30c263e0c5c4830106161ba45c386931fd92fee2a28b3b9d5e08145bd4b1d876e2dd42a481990302017c04580b50c26185437486dd0d261af458e8b3b17f62e845fb8ba697f70edc5ba818100be022c05a86130dd21a4c58e8b3b0c2a1b7435e80cd1f1e176c5fd846717fe3df40b88b209f1f03345fc8f7d1e7705c458d4bfb830212625fbc5db08ce12625d1c5cb0b922fe45ff85db08ce2a7a59dc0cf019a030402f85cb0b9a) (ReplayFast.packedGroup 6 0x10ca7ccc5cb0b9201d41e584ad00be3e64183834b068613c41af855904de3fe625e8c029f330d04799c24717fd1f3e07e82a30bdd15263ed85488c67025c7cc45498c66152463380750afa15d42e68c571e66035406f80d7183e2c8c0488c391efa301429782c90f9e3fe413480d3077631342858c651fff13cc5054ff998ce2fac7fc84f518c93fe62be85750b9a14345054fef97d6319c2be85750b9a313428a8fe189f2282a7bec2671ef93cce2a48c57187218cc2a48c670762022c02f818d04ca02d430886fb0c62194434e8fe11df63ccc6024fe18c66152463383b10116063402f8265016a184437d865117d63f84602852f059206ec1124fe18a922fac3198c670762022c0c6805f04ca02d47f08209183d3f9e27c834a9fc3025430886fb0bd6183c37c860b0a92022c02f85cd04ce3df41168231164608cc0da80330713185c1c481569f7709a424c4f9987720e7a7a6cbe509e62fba507cbe50fbf082460a4499812e172c24c45498a921f6e1dc8f9289330ee407a849907451b7e5f882091849185e019809e8a93119c61a863308ce316c2a48bb917fd152631990030116063c2a4825300be119c1338c1701be030c3308be718b630d42ed861709ea316230bc0b50c2e1afc36f854c8a9318cc2338c5b00ea3d345078c3517fe17242e682c90bb61f7c3ed80d301ea1522507c63308ce316c7a68bff186a0b242ed83bb189617242e68a8918b213cc5074f678c2e1afc36f8c5b04be400c2ed83bb1896316c2a684f318b13d8e62d857d0aea17242e68f629e9b119c7a64f638a2a3e145074f4d8b9a0254330823117ce070c1028bca9e830f147c94f3584122faa319c6330ab6307c10a8c6482af055c0084c47981a2e5e10a8c3c969b037c06b8b1893b72fd444cc20917b11ad660b820917cd18ce23383bf0ab63e4c319466b8ab618ce60b821518b110ce2e680950462007c21945498ba203cc17d44338ba2173404a822d0462034c0e184328a8b00341a144998042034a219c0e904a10e5e2e6809504de08c401685cb078a0e8a11cc2590471091e1df857d0aea172404a866102ab09bc059c5110ab101d62a280b301be035c03a8b8116123db42ad8ffe80eb02cc06f8549019e03342e585cd02aa066c1238f93086617cc24c80751872315c63382c9172101d624c8433019e3e4c2e585c90b9a0e5c4fe8a0100ea176c7f04075872e06042a285491df63d3c21981550332126406680cf0166037c12385f3175e18cc374862116ee03f4629819b00be172c2ba85cd0afe10bc096837300ea276a1cbc155033606642ba857f085e0554067824709320b241cb8c328933033406785490166037c12385f31df630240aa8bf9033630142ed819916c603f45fe8433015e060402f85cb0aea17242bf842f09320dcc35d8a2f0dd201d479a45f39e2a156c60a443382aa066c0cc85750afe10bc1238155019e3e4c2198397189510ce1238155033606642bf8467189a10cc067839781760dcc26483da848f1ad40aa42398ab62fd20aac0b301ba035c5858f6d174e152477d8b9b02aa2ec429785cb0b9a2e8411c82c913fa0e244f642398166037406b8b0b1eda2e9c2a48efb173605545d8852f01be2e7c05685451e9e2e8444c82c9175606845ad80fd04722e5c0e082471e9908e602f8037037217cc11241558166037462340b38a92151406780cd0b9605540598b891db23c547ff40b382aa08e42a285491df63d3c0c080cf019a017c059866b0332066c1118b4d016a184430a86fb0dba18c4328869d0d7a2f1478a85cb178a3b647a08baf1e3a03f40ae82c9186a14bc1cc8397001e14f41104baf96ee2ebc61f4f4197f23ebc6028bf718112f165b58bfd18662ebe07e870985920572335cf410166055406785cb0b921734384866b16863b647ee82c9140227f42a38f17070f0e1c4f24b439f263de2335c7091e820334067854902aa2ebc11181a1016608e42a28efb1e9e060405d805f0b9602d430886fb0c62194434e866b16863b6478e80fd02ba0b245e28ba09e3b2da45b68eb398a20e625a1cc3305922d0a5d7c549175e0334067815504452ebe7a08549047205545a680b30a8a3bec7a7818100be02d430a86dd0d7a184437d86510c623d3c0c080bb018212543358eb3175e2e82759c5cb0b9217341648b43140227f476c89d98bb63e62335cbb1187e3c74164823302ba002c10f44958b9617245fc8b9b180a30242ed84950356236a30cc619016902ce0aa82390a8a152477d8f4f0302033c06680c70182017c2e580b30336276411185f7169a02d430886150df61b7431886510d3a1a047a0866b1db22f3c1648f3318ae176c2958eb29e670b2478cc52f18a23c6278dcb7108ce2db25e7cc6708ce3c5a335cefb0bee0b242e58c53189a119c2ed8c4b05da0e8c1508bce8ca72ddc1d88b6c85d33bec5fe8f1516bd088e111825d04be30cc78a8c3e84473bec5fc8bfd1e2a3fc2059c2e90342088c7a080b30cd62ec2059c5491df605545af80b302ae056411c85451e9e0604067816f02e23ccc1d88f9316da2d1459082a71e362f2c11981b9043e194c37486211ed53cce0ac85cd1e2e0e161c7838513d92d7e7d783b11811088e2a48efb1ec6088c594cff11f75088e1748f6302b2055411c85450a923bec7a781810176030402f85cb016a)) (q (ReplayFast.packedGroup 6 0x311e7e4854102a600dc2e58c33188e3b647ee4fc9806e30fc2a4803718be172c03a855b02a6022c5f08c33181a2fec76c842908663f240c18c3516d22fe461b838f01fa06ec7b586230dba19540ac82249fe3088c61b4c47914e30de0a98549006e022c02f8c33085210645b48c3701fa062c0a18f3882a7054c6234c55816a183c30986f90dd21804349807b00060d0a623c037188d2fee2e585c91d4a2e820a9c3410a9201d462f80370116017c0a98fbb1f9a156c61f8f7917f6097c7f380b518aa30d27f3c18317413156183826900d601d402f86130dd21a4c1a584f103f6009407a8f1497f73bec5fc4153806e0d0462f80b3187e0ed404588a700be152458786930dd2184c0a980b4961f0ed41a085cb0b9201d4256805f161e0c041838ba71f0a3c641a44ba78b960e8e04b83a2961f0ed42e585c900ea12b402f834306960d7c27c8b0e96172ffc13f822c806f152403a85cb0b0215d42e485cd006e035406e80df01ae2e7c5f182c91616024462a83bd1e2a3e4c7528ba7174a2e64036842917f60afc5ad8bb11edb0a8c7abc52f136931562a4803701ba035c585809101be2e7c5f182c901aa01d462f8f151eda315278ac06b04d2034a585c5cb0b923a945854c558682172c2be85750b92173405985151d4a2e9c5d88b990a5e3f825cfc5cb0b923a945cf4be38b9617247528b9b1efa2c2a35acc091efa2c9a059c57d0aea1724059452b8c62194434e8be2806f152401b839f812e172c1e1839e806f06342a4807500be172c2e4852b075612b425786b5006e312c214841916da315407e8143025a187437c86411d4a06b45d3438584e23c5201bc0370a560b242e6838497f715f42ba85c904d6156430585108d6b0d041d6866b1ef114ae01b825d031a1524045805f016a184430986fb0dd218c4328869d0c4214ac35a8be3189610a45b680fd083204b40a18c548d6b14ac01b825d0116063402f80b50c261ba431085490d6a3dbc7ab82711e2a3f9c5fd8c149edf017c6298f6f083203f4096814318c13f9e13482750be53d5e2e585490b9200dc12e808b031a017c05a86130dd2188416485d11f821f3c7b78f571fa73a9417d4f5784d63d5a7b7cc5308522dda3e7c18d01161f3a7abc0750b0215d42e6855b18a601b4214860b057e2ddc15187968d6b0f1c1e58c528a5700dc12e808b031a017c05a86130dd21a4c30886fb0d3a194431882c90a9201d42e585c90d6a2f8c62f84ad1e3214ac1a14f1986be12f462a452b8ca2022c007852b0449317e1de854897c70b2412e818d01163c6235ac6b51fa600dc12e808b031a017c05a86130dd21a4c30886fb0ca218c42a480750b9617246288f6f01a209c45f184ac8d6b3d5c35a803704ba022c0c6805f016a184c37486930c221bec32886310a9201d42e585c918a20ef4256834306c20d7c25e8c5e9eaf3d5c1348f6f1fa719ac62d4f6f806e0974045818d00be02d430986e90d26184437d86510c62152462881569eaf0d042a4857d0aea17247ab8c5b079602ce13580b29eaf00dc12e808b031a017c05a86130dd21a4c30886fb0ca218c42a480750b96172462883bd02ae12b41358be3868612f4507c35f18c1055e03a805f0b9617241de84ad06860d2c1af84f10ab212f46304037831a152404585cb0b9a00dc04b8ed907860e8c016815716be19841cb823104ce283c1da86de96bf172c2e48f6d1d4a276e7ab8b1482af172c1e1809707460c2c180802d1db2017c2e681570cc20e5c11888a704ce02d430986e90d261b7c507805f06860d2c1ad84f917c5055e2e583c3012e0e8c180838300be3ebc0ab86930dd2184c05a8f411fe100de2a480750472276c01b83b51ef20ec45af806d012a19847cd8209182e099c305403793b609940c685490116017c05a86130dd21a4c31080371df62ffc3ef8c0397fa10a45b180fd083204b40a18c028fbf3bec18383bd02af01d402f85cb0b9212b41a1835f1ff100de4ed8265031a15247b7803702ae15240c682650116017c05a86130dd218843ef8fc180be2f942148b6101fa1064096814317d11f7e132805f016a184c37486210fbe10a420c820916cb017c7e98c1b16ca050c097415784ca063435a808b00be02d430986e90d2601d42e585c9060e055c5ee81b501a212b41a1835f161f12f45f441b5812a173411881c31f81055e183805f016a184c37486931fcd00de04a808b00be02d42a480750b9a099c7578f7d045a08c4119801f036a055c30580371895182e1e3838981ea034a01bc6110df617ac30786f90c16022c02f8bc9163e00dc1c441578116017c05a86110df617ac5878037040a2f9c1838156961f184437d85eb0116017c5e58b0f060e00cc0ab4f6f84ca022c0c6805f016a184c374869317fe2f647b78bfd085240127b7c05f1edd276e2a482390b0215d42e68c0918b602543308bf113b63de41c78429057e2ddc15181591369276e60480950cc22fc4453818d0116017c05a86130dd21a4c4ed8c5308521f3c5bb49db80ea172c2e4830713b60d7c6308f99877a12f425649db80be0d0a381cc09012a19845f882050e0508e60c6808b00be0f2c4ed8efb04e23c545fe900d1f321a4c3748613047202d24edc0750796156c21989daa01b3ccc1238bfc9e670d041d68f32a00f09641308bdca00b1f3c5b1443384de) (ReplayFast.packedGroup 6 0x17ce1df824702ae2c7444c42e9806e022c02f85cb0b9a02d430886fb0c6219441048be105921f140ae800b043e08cc11b823516223e045da424782ae00dc045805f181a06341238c2504ca02d430886130c2a1bec37486dd0c62194434e86210d7a0ba460a8b430be63bec7598bf48be73034612818d006e2f7458f9009183d0ba60ab8c0d031a022c02f8247184a099405a86130dd21a4c30886fb0d3a00dc03a85cb0b9217cc77d8bf505d2060c1af87db1f32306a2f9cc25139e0ef4587424782ae30340c683bf048e3bec13885f317ea0ba41b08c22848f055c1df8c0d031a00dc045807500be172c2e69007016a184437d8631048e2d0c2198bf51e1a4042123c157181a063401b808b0682091c5fa8f0d05d205741af835b01ee03ec60d8c111672015c7884b6585920a8c4d74b438b963d9258fc42908322d9258ec0750865273e1a085750afa14542e585c9181a2f746128c1f0a8b176c27c8a9e85d3022c02f8157201602d430986e90d26184437d8631043600dc7868544830730343848c2482af00dc03a85cb0b9209d40c1806b1df609a40ab83ab139e0ba42f98b1d187e03d406988330a8e209a58ed003006e01d42e585cd10460b2432487c50c15273e13483410932156c7bc415782ae088e0c68fe71f9a15220abc157030609a477d806b04ea00dc045807500be2a542f98223016a184c374862113b2273c58e8b1e93b330fc07a849913b2034a58ec5cb0b9a2c7258fc5cb0b9230245fc85db01ea20cc0694a95877a0efc3078703141e1c244114a0f877630ca384c5cb0b92173416485db14011c0e1df83bb18a5183e1dd8bfc82af060c1348efb006e022c03a805f0b961724507855b165202d430886130df61ba434e8693152a183c38487db095a3eec3818f19060e1f7c0ab460f8116017c0c18efb04d2283c2ad8b29016a01ac01b80750b9617343078b1d85921f141c44a0f83063bec045805f141e0efc59480b50c221bec34e83bf03063bec1de87da941f060c1348efb006e022c03a805f077e2ca405a86110df61a745078a9597f230fc24c87df1869283e045805f016a184437d86510c6200dc2e585cd0c1e0b244fe815d0016317a4ecc6411869273e1348efb00d600dc03a85cb0b9a208c7b78fbb12860b244fe87c50a5e182c625494380be300a411c5cb0b9a31346028c671db20b245c88c568e13184c37486930c221bec34e863103063bec01b808b00ea017c3ed8fbb06861c0c00687088fb700dc0458c67180a1f6c62b87df860e0e62381c6130dd21a4c77d87df17fd183e30a86dd0d7a00dc80487028a9306340c78c38830700dc03a85cb0a9203d40c183ab0ab63f7430e8b1c8307152407a8037011601d402f860f18722fec1de81830ab6229c30e80b51866184c21486e916d218847e4460f8a9203d45f08037011601d402f85cb031e183c2ad88a7187e02d430886fb0ca21a7430e8c3300da3b6461a864101a6099c5fc81bb178119062e580951fca209a30ecc3f17c2172c2be85750b9a0d0427c85151042208c54d89fb01a6099c5fc827b043a250a307c54917c2022c02f83b907760efc61a8c33114e30fc18384f9016a184c3748693068a0d8461e4549806e01d42e585810aea17240c685490756183c256855b095e19043248ed90852106415f86530c3a3e6c15189d10a8e273a30ec06f0b9617247b78c611d4a187454a8ff9176119261d58b428c83172c1d583411f223de2307c3ab0b96156c8018c67076a0ec45ba90048a930634045805f0c920ef42ad88a7016a184c37486930c4215245878fc10c920ef40c6808b00be01d42ad88a7016a184c37486930c421524587860f0df219042e585c9095a12bc03787cf1d4a12f44ec842916b6217c0d649d9974a08140b88bc9054e2c7a2a4c5cb0b9201d4256805f1ede12f450785488c9300dc03a85cb0b921734324855b13b22fac5f885db01ea2804418883301a60b247d349d9831a022c02f86490ab6229c05a86150dba1af401b85cb0b9217347b383411db23c5c80982c913fa2764500501380da01d48098f70a02b03d48065013831a00dc8044f17831a022c02f80b50c221bec34e86510c6200dc2e585cd0e063c5c07a82c9037631441c987c5043e027411980a7164d3d9e453803700ea172c2be85750b92173428a90051ece13e441089fb153e0b247f8c5db1ee33fc46024f678c221bec32880370116172c2e68703059206ec4fe8c5f8a6e087a324c3bf114e19241dd8c468c930634045805f016a185436e86bd006e15f42ba83410a2a317c0c6808b00be02d430986e90c92034406280370b9617242e68f6709f227ec54f82c905c2176c6028f7103e53d9e0c6808b00be02d401b85cb0b9a319c38183b91ece0b24808c52d13f9403e37d869ca01b025413380d28a8b15140ae4c2f85ea30ba802c5cb0b9217346268c530bb6280441882c917fa3fc613385cd012a08b4140c28101a5317e5f5900917e1311e01b85cb0b9217346268be518a6176c50082c917fa3abc1028bc8986f2f647be8b108a930d041a1834906020c1c5d38f8518b5054e58d8f7d17f100de2a4803702a603745fd41539fe2311c77d815318be00dc2e58c33181a3b641c28b331fba30da7f8c27518be054c62382690be601d47dd80371fba3fc27fcc6f90c8206b27e4c0fd1ed5)))) (q (q (ReplayFast.packedGroup 6 0x3aac5b242238446156c307839f05c6088c2ad860f092a12641cf807704722e841ba82e91e7508e621483410c1e3d3c309861d177208e230ec2c90852172c2e683b10a5e1f344fe84670a562eac37d8611016a0364591837505d1184e5d8837505d205c459342e380d216042ba82e2893315d42be8515073e03b42e68613186a2f846198c3f0c3a13e429784988c2715d42be851500d21734164861317ce312c62d84f90f963bb2309c2c90aea15f428a85cd0c2614bc5058f951e99184e2ba857d0a2a172c2e68bf118a631a427b89fb14160e344f54433859217242e684330a5e284c2ed8fee886715d42be851518a6319c23384328c1f3fec0eb44958446156c1de84948be72f846198c3f09f214bc2a3c1b50933056450544958776125461a8c5718b60b242ed8f62892b125461c8c67059214bc7f744958aea15f428a8467152a10cc0da852f187d10ce2e585cd05921c244fd8bf109ee31a21cfc00d0b9615f42ba85cd15b62ba45798b01059214bc4fe8eab085214547f08af085c70bd415b8137002e3c0a112c651001a2b6c57481bb059214b411242238b9617242ad82231d4a003456e80ed16fe01a46028fb10731060e5ff8c0907622f6403186130c2a1ba436e86930d7a060c1718c0483072ffc60483b103062dfa1cccc090afa15d45fe8515015e2e8a111cbff0ab630241d88bd900c6003456e80ed16fe01dc7a78b9b044602d406c8b150122011c05242e9808e03b40348080844730241d88bd900c6184c374869304460b8e2148bfd060e02bc1a542238c2a1b7435e8c0907623014233849483072fdc5fc407780ee097412d8be080ef01dc5fc4157879602ca07dc05f016a017c30986e90c423e7c095407581f62dda006c0751e4a055c0068a4482db402c5998bf482af156c03a81571df609a479282e882af05b42e58f9102ad05b600682e300ea03440c18efb02da088c381416d81a2032c2ad8efb05d2172c2e680c500ea05b401481fb0afa15d41a0850a870f02342f742e9801a0b8c03a8b9309323f42111c60f0a5e12641dd8c4a8307034403a849902af156c03a8f25001a0b8c5c98b7d16763f4207dc52f16c502be60484f917b101de1308bd8806f1a3c300400f832206545b881ed171d003600680df01ba00dc007815700ee2e7c0c18c1e80ef022c01b800d015e055c00780fb187e01d4111826900d627645078499186a1f7c34f86e90d260c1c02f80770685088e07d8ff517c106d65f08c3f0b9615f42ba8515186613e454d40fb82ae0b242e580370b9a03ec0064157801a037c0da8b4d17ea02443308156836b00dc00680d7001e03742e585c90d6a2f8c0a981b51df630142ed807311b506d600680d7186e03745f1800f0d6a01d401b80d50b9617240da8223200a01b47b885db1066034c133820d180d088e2e5857d0aea17241a084f90a2a20847f88a9e836b00dc00785cb0afa15d42e483bb0a2a311c27c8a9f036a176c1b08c64836b172c1e78a2a801f003406f80d5006e01d42e585cd077e156c0078b4d181a024416487c101a609c40abcbdd001a037c59840fb80e6228a006c00d02ae00dc2e885cb0b92173407d822320060ba416489fd1402151c0da42e9801a088c2e58fdd1db21922111c0fb001a0eac11183851e820ba461983ad18690ba67a080370b961734164866b070e27f2111c1570ba2172c2e48fd305d23cd411142e9801a088c1048f12848f08dc48c422382ae00342e885cb0b92088c5a183af1fa6307a111c00d02ae0eb41d98c17073e307a07dc00d02ae17442e585c901f6400c11183b507623f4c11cc5cb1ec1088e2e885cb0b9206d67e98c6681f700340ab807501f62fe40da8faf07060ebc11c8c04836b0ecc7998b5f180903ee1d58432801f10cc5fa400d848e055c01b808b00be172c11181b51df62ccc05a86110df618c4328869d05d217cc00680fb187e30cc76c8c350c8214bc1cc800f044208cc11b8b1b01d2029a07dca951666088c04585cb0b9a0b244fe87c502ba002c07d80fd043e08cc11b82351f261b7c78e87090a5e208c2148c4a801b17cc17482230116017c1238157036a3bec59980b50c221bec34e80370b96003461f87df0c6630d2006c5f305d2088c045805f048e055c0da8efb166602d430986e90d26184437d86510c6200dc2e585c90b9a0b244fe8a010f8a0574006800b01f6087c1198237046a1b7c2a1834a8dbf2d545938bd700aa2c3a2f9c2e90446022c02f824702ae06d477d8b33016a185436e86bd0c261ba43108bf90be6302401b89432012208a2f9c1b51df62fe41748c090446022c02f824702ae2ccc05a86150dba1af430886fb0d3a00dc2e885cb0b920bec75290090fb50ba6111808b00be091c0ab81b51df62ccc05a86110df619443188f83172e09c40358037011601d42e585cd05921f140ae800b043e08dc1df80d301d22c920dac247113206d4111808b00be0ba445380b50c2a1b7435e86130dd2188401b85f317e23f044e741b585d2091c1a081b50dbe0b2444c46df8aea15f428a8157006e172c2e485cd13fa28044fd85430dbd2c3e07480a2836b091c44c803705d2088c045805f114e02d430a86dd0d7a184c3748693048e17cc5f88bd9036a2c3c4e7d00917d506d606881b48be7082412342e98446091c0ab85f320160ba244cc20917c1) (q (ReplayFast.packedGroup 6 0x2f641058c0684ef003c13b838f0bed09de2e8824d0b0215d415f800d0b962b745fa8bd9180a2d8c23382a305d22442112c00f200e0634045800d044a2bcc5f38bff00c606ec1648fe90be6087e5ff8c170ba2172c2e485cd049a2c8411b80db1232087c48e86510df6184405a84911d4a315a112c00f0b9617240578ea50a8e17dc1c784330b961724752800f200e0634045800d15b608e47558afb00c606ec1d782250df6184433e80b500d20b240c6808b1e4e0a8409b80f702ba18d436e865504ee087a1c7c2c9001e401c0c6808b0ba2172c2e6824d048e0e6411b80db12321d3448d8467071e2fac05a81bb0cad091e00685cb0b9a3aac1238ac48bef0b2407985cb0b923a9400685d10b9a2b8460f84670f8a055c1248bbd123208ec7a38b188a8f172c2e48ea5200e06340068add17ea2f646028063075e119c2a385f3808e3aea2a3c5cb0b923a9460280f301162c5406d80b50c2a1b7435e81b3095e124a24ac615016910ce02380671f690e662e8824d0b96173458c8b2308ce2464174cf8902af012c75d40af9fd2003e00685750b9a15fc00780c1019a06040578b8517162b3c5be808f00c609842ad860f17263abc7be822d04620ec45bd8b090466006401e815700ea03644d88b79091a0664110cec3085d055e0068acf074a3a7c5c340af801e0334060800d0afa15d42e680af02ae2ba42ad822117f208c401683988443055c2ad8fdd187e229c0078be117a630d40068ae9015e060405d80c70a5e0ba42198fe306ea1254031800d15d2022c58d80d9016a184437d865101020884025823b178510ce33881a285d302ec0cc809a82af055c057800d1f662bca0abc55b015e003c06680c10afa15d42e682e9033610cc7be8231005a0e640ab4433801e0ba40cd85810aea151c15f855b015e02ec063843306ea12542c08575057e10cc4708fa485d316042ba8547057e156c0578341001e0334060857d0b9a068c1748231005a0b8c1ccc50d1d410b8e00685cb0b922b6c5668b011d562bec15182e285d30ba4164861d07310ba66048bd916c60a8c17445478ab602bc1a0800f019a03042e68199034206d41ba85470032011c11881528a8f02ec063808082a7276c0a988230e123d620a9c46702a50e662e585cd136a26bc2978bce836b00345808eab15f62b4c3848add1efa05c45624157801a2b140b88ad282a72c8c0b88baa815f022c00780cf1ee602cc7bc80af186a2f8461f8c3317a60c1c27c815716d203f40da852f17f2054c7578bc3007a18820dac57517c2033c0598c3f186613e42be85150b9a151a0abc0cf016630fc09481991fda2e8423381b50a5e05c40a940af8aea003c06780b30afa145406680c10b0217340578be718b63e142fb80cf0166316c7c285750afa14542e585c90342315c2ed8f6302b22a7a057c00f019e02cc2ba857d0a2a16040ab82bf0732066c31180af04363abc2f98613173205c461b461385462dba2f9c5f31e9a3e542f9c5cb0b9a184a057c5750afa14542e680af0be62f945ec8bef059214bc7ff46238aea15f428a85cb0b9a2fc45bb8c53054631a427b8613936605644e645f7857e2db415189b305922c2a2f9c2a30c260b245b140af8b9a02bc1648f568867003456e82c90bed0e667e18157801e033c05980cd018217340d08157086617cc111c3991809003e111800e8c4300442f586fb0d223da2007c00d15d2003c2e6809504ce17ce0ad823084471734007809504ce08c400f82230a8b03d41dd80d284471734007809504ce08c400f8223093303d41c8c3bd01a5088e2ad85cd001e0254133823102ae056e076812c82af15d42be8515001a172c2e48adb16022bc4755854515f504b600f809f803201f203acf5f013d003e2be85750b9a01d4007860f031a062c2a48c3517c22fe461f8b69085214bc28a8c33036a13e40ad8a0a801f055c5c28191001e04b45ab4157831a062c2a48b69025b10a40ab40759e9e0034111855b0c1e12642f9807515d203b461382f501370034574806d06ea020403bc049008e3e9203ac5810aea0afc03b85c90b9a0b2403a8be716da316c03181bb01fa0a8c4db89b50a8619340f94075859216042ba82bf00ee172c2e685f701da026c09689fd00ea14bc1518bf0825b0b242fb80ed01360e4420c862117e22d847cd8be90a56018407e86fb17be187c17a812d02822e62310c0ed00da018c1518b770ca62d9c29586fb0c220bd405a8b5b06ea03640408047160d18761c888230e1230ba1c8c4671e360a8c5f5409b8592172c2e687930f2e26bc4da838f00ea14bc1c880fd17e206ec3e781310c461b742f886550022087c018809b0466028c59345f38932156c30785750afa173428a861d0be630d230ec5750ab615f428a84990c1e160411182bf0b9a0b2430e8be716da316c7c282a31365187624c855b0c1e0b242c0857504460afc7e185f7077a03b403385cb0aea17242bf84ad0862116404246138b9a0a8c5b58b7700ea3f822fbc00d0b9a2b6c5668f6d160112662ad860f0b0215d411182bf00ee00342e585c915ba2fe45ff8bd916c6302403380ed05460ec4057834105d21f3c75283751736036458a8495808e0202174c5cb0b9230142fb82e38bb62742057cc090afa15d45fe8515015e14a44ea42398b0215d415f800d0b96173456d8acd15d2) (ReplayFast.packedGroup 6 0x596049816482d7024c0b544838b96120a2a3c383001d01de04a8076801b00347d0452b8b423bca274c04b1d6112660268eb68923003457b439f801a2bca1ccc00d15d90e3e0068ae0870b003456e4377801a2b6a171c00d15ad09de0068acc84e700345644247801a2b3a11cc00d15d108960068afe843f06640348f30813703fc04d41ed809e02920b6c2df0491054e07280a581220292064c45d1d8902be057817102de3472057cd4702e6369a04dc04f023901fe0cd84bf036501f635f86828063012c76e400f801e3f642e882fb001e3f64018800f00fa003457488d700d63b6a03ec03100fa03b400788d7047101f601882691df601ac007800d15e62b742ad8b0100fa2bec2ed852f001a07b45668ad30b9223c409c8fd7159101f6049819f093101de2e687ae8063003c7ec803080eb00345724031801e00c461a80930b96173403a815103da16042ba82bf02d22fe4297855b187d01d61338b2c8063003c0f685810aea0afc01880ed00ce024c2e585cd169100c60a8816903da024c00685cb0b92173456d8af315a62b340318261011e061c151855b16020ec42978add1fb63abc7be8267046208cc56b8ac50052036401e80751e020e340cf89d10bb62bea007c00f1df601dc5c5860f00fe2e2403283ad01363fa45c08b851706003456780eb1df62dfc12e8f4f00d6055c03e8b7b002e00c4023804d046a087c5848b8716ae036c1d2819100e9026e03b800f1df6156c30740778136003c03b800d15d203ac035807d0092011c5d48b3e813701dc06480eb015e003c77d815302da06347a7806b0ba20bdc042807d0032005c02480470136087c12382a11e4e1a0c35f8637044a2d140b98b20844b172c2e48ea50449091e035856d0afa15d416181fd0b820ddc2854225831a40042338709175d087e0358199055a04da04dc0c9001e01ac03b80eb02a6174417b807d1e1e011c0248019010a0d5477d8157049202bc164816d031a3d3c138807f03f607e404d84f105420ab47e68f270cfe1a0c34086e90d7e1b7434986370caa40041128bcb0372087a112c18d18a20ebc23383451789032605782c902a601dc0078efb0192003c2e882f7048e006411240c9801a172c2e48b011d4a0322112cefb044a039404885d1048e070412480a2848f01fc138806b0aea15fc0fc82ad1f9d08960068ae10ba2172c2e4824d1d4a091a057c077001e3bec035800d15ba03ac057807c82a7003c03b815301e209a403585810aea09cc17a822484e703c411cc06b00f9089600c8015156207ec15c8a89036b06640694153801a0bd457240af8092011c59a8173162901de2e882fb001e3bec035800d0ada15f42ba826900ee156c0578ae9186a2fe461f852f02a630cc2858c3d03f613cc00c81c11d3e2f0c2758c3109c22ad2057c55b00ee003c1348efb00d600342b6857d0aea17340578af317fe316c16481531896142c62c81fb09e600640e08e9f179613ac62184e1140d02be2ad8077001e09a4035857d0aea15fc05780ed02a6142c0fd8019004a020424c81a106fe10c20a9c3bd01da0dd404080150c16128c1ed40b5869a10c2057cefb165209a4035800d0ada15f42e68b0115ba0ec429782c90a561bec36d80af15e2152c57f84f103f63a9c0e08aed09d22b5c2708a08815f0ec4006854b09e62bfa04dc5cd00ca1f243a681db179101de0078efb1e9e01ac00685cb0a9201dc5748c3517f22e8461c80ed075e119c2ad8c3f165214bc412809b18661f7c34e86fb0c2202d406c8f211635027e05a86150dba1af42494077801e027c0068af301da01ac03b807c813f003c2ad81b501da09a477d806b0afa15d405781530682142c04f81fa815f03b40358f2080ff0f241c2400f815e01fc0078b7d17020034567815704062dea0c1c0950d9901fe03f800f03062f82111c26f0ab10886033804b0101060e606820b187901fe2e585c9015e3a9403f40c9801a2b74755870915f501fe057800f001a01fc5798be7182e055c1018bca80ff003c057807f001a172c2e48183044a088456d8beb00ce119c2ed882f04e60322110c2250446018c06485f31ea63ea2064c3b104460254803818d011617442e68221019202f411c815704a2027c1174239801a3aac57d8fab016a185436e86bd20110896111800d1602055c1124223812a00342e68ae101d6055c1118019008e218c1174223801a3ae45704183801e02bc00682390446060c56d8bd908660e3a111c00f0ba202bc03f85810aea02ec0cc82bf04ee0b8c0ab82491ef5060e007807f015e08e41cc83b10b0215d40c18223057e17cc1714273808e3ed2111c0af0762060c072809100fe003c139806901a6088c219839e84470eec111418380c6003c057823900fe401c0c6808b04ee0e3c58a80db030602d21ccc00d0ba2172c2e68b0118123f14633815708ce09245eb8235123108e62fb8bf4844b2fc41018bd6844302542e885cd1e7a08b203fc2390ba2003c112809504de173411682310386094405780e5003215d42e4857f019e06640cd855900fe0884174c00d1f522b6a11cc5d1001e089404a826f0b9a08b411881c304a202bc072801f1f9501fe00f8019001a15f42ba8ae10a220dd403f4225801e08945f38c1704163162112c225001e15d42bf80af0332066c13b82e90472011c11042e997ea))) (q (q (ReplayFast.packedGroup 6 0x5360a68c8d054632123e2c0970122024c59886fd0f8a0f7c3e3c3fb0282050c64047438e36030405b87c7036610f40d5814f1b5201e422e87ba8597008c00a811d018600940fc80b71d722c04060809101261d0c1658b2d03662cc4585845d103e056463f813f1b05207e40f87e5035601e46404b0b9616056440f843d035636a2585c09318fe050c5854b319ada341c0b88d6e965b168c22d8ef295e732340a18dc6908b35cc1648d6c85970a3c04987130e5a0a740ac865f1ada361c7cb82a305951d0e5838023002a047406080b7090a06cc3a18af715e621123a1c28f018600940fc8b2d053a199c2fd8b2715ee1d0c579c2e115e52c9e21e81ab029e2c9c6cd4b2d816e005475c871303562ca66cd8c81164f08346d64b2587f62c8e14e8b218ca21aa258fc3e309012c7600a802503c92c6e10e885c9633024404a80931a5a37ec0ba8d88962b13442c44b11802a00940f44af7812e024c1f484a709051d6e04b87590dfa1d6a579c09101262bdc5798da102e6350257bcaf71bfd2c2e048809316163652587c091012637f469781751b1517f62fe86f69617381c0ba8d389613008c00a8124960f025c04983e909012c0601180c1026d2bfe16f827f05fd2bee2eb82fe95ef36340ba8d3095e705bc0b88d1695e305cc6a44aed84da07240fd412b9faa3cb40954ae984d22b920e8c1cf03a21622572c1c103f52b861d8830709f20d2a56ec4f906912b6e10a8e5c95af09840ca8f768bbf16642ef4ad381e2066c06946ff8dfe1baa566c06915991ebe3d78342959f347c0a18d06959b01b421645c187921702564c05502452b161cd8d1c956b0fdc2264ab181f203f46844a9b80c23ce254ac059005d2a260dc823b16550cfe1e0833e948b114c22c833694270a4416847078c9a1c1a507c4890bb1282e244840a824f04040b24121824e005c0904a0787c6102a19fc31106a50cd619a801b067d27ee779857709d527de24383e3081927ae1f084530819276e1f1841093b316c421a49d58b620ae24e7c32d139b0f84207430d8b0613ac7718059061a0cda4dbc3e1081926d62698ee293670cb477146b7891e11b2237c08b011e11bc1ef86b70d4a0fea4d8c5930b7526be36186c50d461bbc1fd855f0b75250e26a84d3005d24660d284b891e30f8c23e48e187d211fa140c27b0501235e16e85d8914f155c06948a388a6132a44cc11902f9214e2d4856c8ff7214c29a87fa90c716a4253856c905f0a241664825838608aa411c6ef0b7520861de83d901a511be1ef846e8fbf024407280d28fb7005c0f247cf80a60292176c2c905d91f3602a81e88f97066c07983908cff018433f8ecb02611f262c681e885cf01f417347c180720d6c1a287af806e01ea3c9c48502ce005c052474d803a059a384c19d020e059223cc4790a911c0e2d485c28e030644151812a8dfb0fa4242849b08f91bee0b28f23021a11f2334c37f0109140e0e3866889fb13f428185888df3136c2c4460b8546182a189c31506261622378c30f066d1ba61dd83528dcb0f8420546e3809e1ad2370c5550b811b7e17785d88dbb16a4250856c8db7015476b46d982ea34da0dac06903691b561ba80808da303441ed46cf86060d0a366c059066d1b261be80828d8f18047a486a68d8300b40f446bf838e07a2008cf9d1d92004235ec3bb07b51ad607480a48d630c2419b46af805a0ce2356c9f71f391a9e0c580fd1f391a7e184833a8d3b03cc0d9430f861e0c342c4469b8b5212842e0469980923ae2349c0f307b5192e3258ec9026117fe09f85fe8d1b01440a9468b809e054a343c5b1057d0af62d882b6856b0ad42bd82bc8d0b03f409840fb80d603ea341c3b720111a0613087ce8cff0ebc7b4467d8b163b12338c0551da9151603685448cd706147b546178112185a334c05503c901ee02f807a82bb022c0ae434780ca0d1a1a2c06506890e560478394868701941a1434b80ca0d2a1a4c065069107ce03181f282630184098412f80c204ba095c06102550e4e04783928193162c064466180d23d7232bc6f10d3118ae378862a8c731bf431c45ed8dd217b232ac6e90d59191e37486468ca71be47c746518d0e19a231fc6870c7d18be343862e8c9b1b2436346498d921a9a31ec6c90c79191637186d48c831b8c36846358dc61a6a318c6e30d9d15a638085688a7f1a1429f46238d0a1b82310c6850d81187634286b08c2b1a1434646138dba1af2308c6dd0d5d183e36e86448bd71bec2f545f18df61a2a2b4c6e50ad114fe36c853e802317c400845ed8bda00422f5c5eb0021182e164818d04ba0b9a2ffc0fd00c23cfa2fbc06b156117162d185c48bd317242ff45e7812a3ba22f2c0951dcd02a604880a889d7163427541f980d607e21cec09707390e8604b83a0840301ac10041fd80d607f20fdc06b03f507fe03581fe84630254118422b812a08aa116c095045908be04a822e8bc717242f445c38b921792169c5cd05a517062e485e28adb17242f3440d8b1e103223fc5cb08fd12062e5848088fb172c23e435380da0d4a09bc069026d021603380848147024405140a78122029a277c58d09dd13b62c684ec8827163c209440f8b1e103a205c58f081510462c784108103019c040454b8b16170a16cc5cd05b10b562e682d485a31734168454981263a5a0b3c09302cd) (ReplayFast.packedGroup 6 0x28c1198b9f048a337a5cfc06700da01a4652818501f204e47ce861f1efe01ac66b80c7003a096c0dd8b2b058a05945cf42458172004c051806b00da019c66b82450486332c1018ce4848b02e40098245014520160368067100a33f45ccc0c7017213240d9480580ce01b41aa8021002620141f983f7066e33d2402c06700da04444028b99107e31da5ccc06700da1d340b98cb0900b10dc036806913ee10b424d8b6b100a111440a4a458b0610420dfc06d00ce06fc5228be3173201ac0338be5191e335467c820b19c6156c5b88bb908ae2ef25f2c067003a004c1ac811d19312e665cc8c9097c72f941b38be300da2e646e94be78b5a10d25f2c06d148a2f8c5cc8dc897c729141ad83611732372a522c1bf06aa008400980cb017229141ed41bf837e2f862468acc97bb16e45eccef905392f5e1ae836319e92f4e5e98e8906d23a2a5e9c36506ce3a3a5e7c35b06c20d7c7464bcb840a398a0dfcb99037d2f2637f866c978b0b740b24bc399fe0d5c67c483f8172004c052483787c2282a2cfc59f1de520d6065806700422e9c1cfc547073d1ff63fe8fea8ad31bb477b87a88a4336446d281711a3506fe5e081bf00ce01b46488dd11ba60da46e784bd16d620fc28d8520837f0d5406580b9037e0d841af8ddb1bba12f41ed41bf80ce06fc5b5845b192a0d5c2b48c8e837f019c64b8bc1037d14862908837174620d20dfc067037e0d5c64785690e5e112c41f456986aa00840098797066d06fe0338c95097a2eba0dec1bf037a15a25e0c4af175d2ef62a0806d00d613cc287852710ad2ee6682835919f51cce39e85bb1dfe16f42c887350a421cca5dac4d109d52ec62c1857708612db65b68cd8975f0d545b345139dee0a7a287c5130aee143a5d5cbab1c0605cc6a24bab82ea05bc69a4ba98b1a17625d2c06d00d237ac09d8da4974716b45a64ba18b2617725cfc16f19612e6e0b78c9a97330074009811c87270c1c1c9474d818e1d325cbc5a916f12e4677b829a8eaf1d5c2de4b8f970e3204635817118fd2e1e5c38c7102e632aa5c3c17502de31ba5bac123036601a40338b748b4b180434783428a971694160854a970b14ac3f447c186061f025c1c06d00d210c25bbc0cb018e01b40348b7709592e062d18b7896f701ac034806716f6327c0a48d7096f701ac0338143027a32125bcc06d00d20f842184b7787d210c25bacb7516ee322c0348067027232825bbc06916ea019c65d4b7596ea04fc0a28d7696eb367c09d8de68c97192c0f94b71803a004c0914b6f818e02e40d94b6d8406339a5b5c0c916cd2da60d982fa96cf032c05c83da8e672d343994b658416331a5b1ccb7041632e25b0c20d042a385a587c2db05f52c2e5858b0e965301ac0338b2896bf3714644820d1b712c865908fea96b701ac0348291057d2d5e10482051c6d2d563cc81f10fd12d36036806b169313442884b45846208ac1488b4385ba0b4a59fc30306ae0d0a071c04701c51b2602686c8967738841048e1e967316ac2e14b3588ce0572342c18b0d092cce07280a29663006408e4b2784b607ca592c1910261038e0718080963f0ccc02a84ec879b116456683cc96370f1418b839c94270b6c5094b199632044c08c88ca9633223c08a8986961f1c8c08c8710961704540898778960f01ac0fd802501a52c062e682db0bb12bce1f089eb8b6216222b0c0490105157e2af8561164921162d5856c904f0fa423e833f0869207e2c985b68f4b134477147618b6210aa3adc329066200ba3acccd31ca60d6c72a475189a21d2e1a685108e4f1f1c0a6470f8b42152a0a6c14d0f4a1d422e2c5a30a9505360a685c50b8e1c3c0a687651006027458d8091012a355a2f4c5370ec9169e2d385e88b8b1c3c2e287170ec917160a685c5029a030405b8023002a1d2c0d9811f161e056406080b7004600543ac85c50366047c393474b829a030405b8b070bae06cc17c45c788b6171a387c70f0e2f14f438b470f8e961c3c0a680c3004a11843ac81f90e962c0404981591bbe38341518e108eaf1bb477b8fea8d5b1ab40d6470f8e8e1c3c14787570886045c14e86670ca2192437b83fb1d3a0f7c3ad47558ec21d52403c29d0ffb194437b85ba8ec314d43b046658122005404a802503d2093a22fc45f081518c631886648f8f0b7c048809504fe09323e2c28702260a723d4c287053902d62d680b48f4b14dc3e947a1813a0e346a54797891227aa3becd9902e234323b4c485036505360a682c28e871bb477b8fde8e4f209c10e871b812a2c6438d817102e6367238dcb1901220254688816f1a7d1c5e29b87fc8e270f7c1fd414d829a17ee22b867c88c3025c0498487163d05360118015023a02dc75c8b01012a024c165814d0f2e1c5c3b487a105120a7433385fb0c7a192423087130f8e030c01281f9012e0f7c3d286fd164e1ea2389c0c1016e025c0d281b302f2056437e87a488c321146bc42cb85961c4c08c872685970454089877c829b05340118015023a030c01281f91602030405b82cb165a06ca165c727016e005475c809101262cc41658141027e06ac64a845b100d0b2e6cd8d6f054636820a6c023002a0474061802503f202dc75c8b0105961c6c3b78287053a199c2fd86490e861f140d282f5029a01e43dd8461103e35c41048d74903f2bcc0a182a31b79)) (q (ReplayFast.packedGroup 6 0x14d45318a5d02321b4a0aac3c102a91b5e16e8b7d18a609fc11482270a6a1b5a0b0c229044e08cc04b8b4508ee235c0908b1916962d0459e8b3716a60ecc0ca82590cba0f1406a81608daf2984531859302321b5c4df8287053a194437b85bb087e310c1e98a168daf2d1417d8151034a05e445f863b0886208a369c21b0a621b4c36b86630c7e0bec0d281790f5205445a289be96fb17345fc856d08ee15ec5be41558b42055460d4c5987720e7262bc5170b7105561e28b1b03f2055262ac55d0772088a629cc4b18a314cc626c53912fd312e4be8535133d2e2e5c583fc988f29a421d8a5a9887298421d8a5698830464611c55f18450f0618883c1073930fe2688c3d8b5a162246bc5cd11ad2d365a6842c987330342dd4c379df216f261ac10102391fb601087ec9867165c2dc4c319fd63be43364bc1862e0c2c771470584ce2f02377c6ef0e0930be2c185770855309e15c8c25833a041c0b34c238b762e4e3768ef70d462e4a60fc6ed0b7130562688c149837152c0fc850e982f168c22e842a982b16842854c118cc60a7a606c5130dd930261f68588980f160c099810e980b04cc601c3ed021d2ffe02c81e897fb10dc2154bfb803607a25fcc56d0ad617625fbc58b0bb12fd677285bc97e30a0412846ff8dfe16ea298c4cf0a8614c25f5c1c309d915a62b483e697d3078c27646ef8dde19b25a9cb4b167a176c5a94bd3832e034a3b8c0210ee12f3e65681788fc700843f14bc184de15725ccc1c904da08c20b0c22702c2034a5c9c3fb1717159c14e4b61887610f444a4b3b96c22cea56bc06315ad19fe0c9867e85db09741764af18b0a2bc21eec19707b92e265e78bd2966b063c59a4af38b1e2bca56ec3b515b91a0e0ca868288bf122422f43f9833e0fe25bfc19f17c927de3cb89f68c2f035c30b4b7d85b60b4a1cbc08b0b96023c5c58ed9171202345bf8efb16fa0e5c5c9857d0aea2e625dec5cb0b9a05ac0158f23019e0e8c0074b8188ae2e0223cc19f08f12ee600c801b045603441ce46e588aa1b925d1c08b011a20ba5cdc3cb04de034a5ccc4f90a2a1fea5cbceef05392e1e0e081f8969b1d8410f4b2784d207fa3d7c029002e07a2000cc55000200243d74af185a60b6416e85e6868f0c0c1a3483f81d2029a3c3c1bb164d14be73f8e850a5e39a23b4cbe915e2381a39ac48908191cce2d784d10a151cbe4b7811914411ca66618c7b02ea3262385c37f01c51b9e0248eb48c6b01e44794127833e049a310c4d9005d17962c98f0b0bb917860e485e487f30f0c23d84ac87bb1da40b3436d80360472122c5ad0a1506fe13481fa80bb133428b85b90dce1bb2010c069037e0914010805d06da0d7c1b08df486db01a40338111194e0d5c651883f18da2e5c566806900ce13040ba8c9c80bb01a40338021048a031c05c805d06da0f740d98c9c87bb0d840348b991bdd0db60108245037e0db401081bf00d2019c41f817518d901760108245037e01741b084c900d237bc1b6c36102ea01a441f8d2680bb13240348067004209dc0df8acb193a2e7c1b6805d18d90db6034806717722e6a02ec06900ce00842648bbd1939008602e8b99037e0db4122836106b60084712883f0e510db6010805d037e0d541b683dd16d6118a1eec111018e02e4033801d00260f8420884870366059c0528b8686db06fc088879706d906f61ef83f880430d5402e8245037e044406580b9037a0f7409d80210f2e0f6a010c02100260cec5d1806b00ce178431084f7173232da310c80f022e1e1a2f0c0671732330a1eec05d07ba116c5b543dd86da06f402e843717d61cbc39986f50c9a12e20decbc103790db658581be837b06fc09c805d0e5e116c0df81390e5e0d540c2831900ba10dc07c82450042004c39e8beb06761c8c7ce86270c420f741b685bb0766124c37683df03790f762c88595169a1cd21b6c05d037e04e439e8beb0e461c2c0c28319086e03e4122806d00d616ec37686f30dd61a8c31a8e9907ba1d042f085dd0a820ed4132850f15361cd406e84f306d90f7603680690b52128421a83dd07f12fae5f581be97df177474d85ba97d704443cb4be588f6059a5f0c5710ad610d25d7c17518e92e7e26185d88e9b079427646ad830a1ab2394c1751ac91ace0ba8d5488d305d46a741bd8d460fe202ecbaf037e1d3409d824506b600d41af80f9022201ac02e8b9f0e162f845f287970942126c39187410e520f7c1fc86a10d6611a423583ad060e062c7ce861f0c4e17ac34b834b0b3206f40b78e1c97d305d40b78d3897cb09141b0835f1d2527de034806d085a032c06389f6972f0d5406580c700da01a40108013085a0cdc4fbc9f7172e12b23a6c1bf17ca2e7c09e806d00d210b45f5849b107e1d345f44beb8e5e2dac222873c97d3019c5c34be580ce06fc5cf8cc1107e05d463c4b9f86aa032c05c8b9f07b52f8e0c28ba581f23e725b7c1931f3909165d28245173e2dba5e2c39b13ee0cda5d2cb9904892e7e2608acc85cf0d9c6204245848a06fc5cf883f00da01a46f580f900d6386c0888ba5018e00745d58165058a388c0c8826105461c041738624977b05d40df4bb9818e02e400e8013178a028a5cfc0b90026029412281bf02ea01b40358d53041a359a402c0dd03590916033806d037e201465f817518ee019c03680b90026) (ReplayFast.packedGroup 6 0x15723f9c7f30a6a20e2712c06d00d601a42d78de70b0a0afa522ca4509d9388e19687a49c43141c67f42ed831a0bb25f1c13917c536462e48ba8940f12146c844e1890e281a020c04106ba0c0c27083f70649387e08c8fea9c3b015c19b40f381e63f2a70dcefd1dde3faa64fc5c304de327c16a810b02cd0a2614488078226201a453c555114d32b61ef811507f632b477e4ad384d62b4a70bca1304820bea67ec04d010533de5c48cf719fa340a708c1331761381e09984311b1610ba701c133057537fe6ba8c089bfb09c42ae45798af215ec0874dfb89a60cac7714ded89de13ac26983369bd716142bb82b88a0b14142c44de78b5e14421d0c3a1001d377e5cc850d0aa608c26eec6d10461374e7c8800e9b9f13542754ce78b62339a5e5ce471796340a6e5c24f04a209ec1184d91893623824f6c53d0a6e27b26afc093012a3b4a6adc0971b2135366a68e671abe08ec71c4d4d9a9a08d411f8d5a9a9b353411b8e34845b099c11649eb87d227aa6e4c74d0739371e3d28ce5176933ee05d8cfa9b8b35dc6b8cd710ab9368602c8ee29b3f288c21d843f146314745184d2f838608ba0e2c585038a34ba6cec19d020e04da368c0bd0da11f6e01487da9b230c2c0174d7d8742134c18584ec994f329c6d48c95027e35f2329c0050ca5363613f8250994f330465381451bd9330609c813b19812e9e5d3800e867f0cfc66f842a9b170f1c1a94cfd86b233f23b0c4630ec135de6bb855c96af16bc6ba8588948314745204105820a33245ab8e2e9b1307647ef4c098b6230226bac2931ae935e615585889ae302f405f8558820b35c40824d77877e0f6a6bac295005d35ce1de83da99ff09c40fd4a1f99fe22ac2248a1e99ff110c21d88ae99df39b474382c91c292fbe2c98bee92e3396471f820519dd10e64b8843919fe29f2508ca110a8628326b8c20f0406334a6b6ccf11cde082472e4d658b620fb414a858899c31d842d88587056d04167268b5719c1000603280008207040c08285889a97352c726820d19c1355e3a1866c9aa7128c09a84349a97082c10a8cd28ddf1bbc5d0492191b611045174871924210fc2218870924324842258874944b289421f844311692896512844b119d35262d6850c9a8f076c47c4c9f993e0b42310c5ad0b12135c3104c478dda17e4623846a98cf1bd432684b5034a319a37fc5930dfd351622a89b69a8307744834d3f83e213ea69cc0eb010934de2178431078e12b269ac04f024534c608b8b229a5f3b8c693c05903c9179e2e685e699ff111c5134cfb819e0f6a67ac3c31f21339e1f5858899cb0164671cf07066d337e1e1839c99af1bcc32084fa99ab134465c474b8b5a1d2a665c27103f1331e0e18ca2997f110c5fc4cbb89a213b265cc34d04892c56246856c949b12cc2dd4929925214f429a893c9253293429b892891ef23dc5304a5b803200b419b494b8b1a2c52495c94b0a6a14dc495494b94b614f44a54a238a3a288a4b8c971087128ce21d843f088622ba511c527144525c621e84411465238e53f844911a5087e10f8ea8916f14744b8443991c622dc21c88d08e3b008438e4cb785320b424ebc5930b2e16544eb4cab85a60b5404a8298994b024c04a82d485330a5c14c802e99430b5416980950af63282651c2670455328677882d5193f09bc2e145e785a2179c2c44c918b1a173414b84d50b11323e64785350a6e24d2647c95d0a7a29aa4adc95b0a6a14dc499495b92b614f45344c7984e21442638c1c703c931be0ec893098db30342de4c69835605e262dc5cd18b514ae22b852a98cf0b0c17c46338b5e13642c4415582aa18ca632c079029d31862f082d098bf160c2bc81f50a29316e1488af282ab05542c7848716012e5e1438113172e05f262bc30b18b117b626a81e109d50a3614685ec98ab1bb4089863902f1314e24383e300b201542084c4782a20b4a525c5350a66292a5f5cbeb0455310e11582d098372f041d04c1785220b62608c11707f52fae26a8bea97fb016419d45dd8a8616642ee4bf9822e308a5fbc029045505560aa863296fb045444b4b538af616142854b2396460ffa5a5c11311912d061f48760962b16c458a46a98d5218bc0a74b3d9e96241a59bc59518ad02a602880a892630a1c14d415582aa2cf40aa893102aa2cf40aa8b36967b31643a6c02d00361d3247bc5370a6a23da52fcb371261253e16d829105a524c64a7853b0a7224c24a7c94f0a7a297a59bc5330a6e14d449647058e0a08aa530c9030a7a25fa3a6c31706161d32425c43b1881212602880a4904710ec611415585ba055413f8249049a1b5e02886b48da70fa44ec459b8a6a14cc53044778232157c61c415582aa05861dc8bc1073905560aa81610a6611ce29c8a4c82ab0b745be827f0452089c2e6847317ee11dc5a2815518a911ce0b082dd044e08a413f8b7d18a614cc29c8a6b14d204642c9847313820a1c14e86510dee16ec21f8c4707a6286a239cb4505f605440d281790c760774608416185ba2df4629827f07821734369884b15062af452f884d109204640b089d30b361b5c55d8bf708e61ea433386491046168c5fe482387fe0c6c60b8a388daf04643d486510dee16ec21f843b14720f4c55446d38da614d452546d385ba2df4629827f0452089c2e683830dae2fdc23b8b4502aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c355405d8e5e01740a38bad086e017439783f5088620242248a690b1a17542c7880d0866055c075808508d6220c58c8a79079a03445f8858f0226351a441c58d0b1e29dc0ee8984901b1cbc02e814915f911ae0ab8bd087eb0454540405d80ba162c2c782c791a2046444a405d8e5e10dc2c685730baa162c2c788cf11122d84447888d07ee0fd421f86dd110a225c7058593091a126c445880d112219b45e4805d0dda311c2fc8883058e11aa467ce0f0232233a718c31d1175233e2c78533119d383e2c6858f1631382e2b58571170610aa01bc0370f3538062a188ee879b0f340694c7981d21f3a5c1c36f18912a160c88ba48dc312a43704a798ad615c40cd8199085d0f3624f83cc919b29e422488cc9503162c2c7898d0226234246fc43b0886237a534c58f059520262b5857117051cbe21b88090e5e1464291852514d22a04406c56b0ade0d34285857108560f2c21881a10aa60f5c4064a818b1623ac08b89a694d3162c08c89749343154c07948198aa61572397c437101216342c5872f087e2062397c437101216342c5872f103304644d0472f8a3a29a4397834d10311cbe2c6858f0e5d29a62c6858f0e5e15c42b58437085610c40d0856f07ae0ef44068c79103316342c5858f07a629a2406c0690b1e0b2c06948098b1a15bc2b5858b0b1e15c440c880d150a202428e8527150228847008e0a903315bc2b5858b0b1e15c428c85230a4a2a1c40a8819144e0d34705c4310a1610ac0d083cb0aa60f5c0694e018b1a163c510834d150134fe2d782be926707746ab459d8b3a34fa23cc933164e1572167c2cf08f2179a6ffc10116fd31e663c850a8d5f00643574d559aaa26da569cdff005d17f61e58ad285c316a4255856c854b0b842cb851d054a17f433642a583e20a925b6ce0116da3332700ce010412081471d4e019c62083c7274de583821f326f1c58f0b96121c2ec4de1891e2e826cbc5d7049936565d3830b001d361e3cb848908a6355602b840a9a5705d40b78d2a9a8709bc1184d339a66390473782031cb934ce6998211040e3932699ce37041638ba659ccb302e605bc6a14cb39a6605d47004c9b9936343a658c01b010132be68f8d9502e236a264dcd8702e2366a4b1cdad1a4605c46cb491383b2076c4d046ad8d5a258c0ec89128d5b07740ed88f48cab012c63841eb841235520d6c1ff03f60abc0e54127834a122409382fd0f2e015c20384cb077a128c08e8023003a3bb2093c1a50912228c3cb81a50b1e122478281710caa1b7c17d82db024e06942c78489035a3c140b886550dbe0bec02b82df097a12bc0f5811d0fb613ac35684d11d4d1ab607b80ff0d5907ae02b802106aa0ce4016802700560c240f58caf19360d7c1ae8cb4993732cc1b08e148d5b326c356813f028232ca356c0d90d5a326a657ccb11c16083c7074c9b993637941af8de28cab2ef412345df8caa181a0d6c489034a1e5c20384cb00ae3c14257858f1602049c2ef81ac8cab184422645df82e2047407f8e3f0bbd06b624480d902e206943cb84070996163c580812700ae12bc32a8e670c0e183c0d68187030a3b5c6f04655891203647828171034a1e5c20384cb0b1e2c0409384af07e632cc6578187035a190c32a844c9d130c1c1d683449ccf00cc03d4e3f8296050464d45df81b232cc6f28033030a04fc2ef81ac98cf027443f4b71802e2dc25ecd00d14260b0a0f5c059005e0cac0f54b7180560ce2334c0ef0cd12d9e0258ee303d12b360d08ea29577072413681f8954f2e1c02580bd1d7129a65538a8108762ada4fbc213190924ce13881fe83d701640f5487790ee24cc28e85230a4e24bc496891f129b0d342d684d10f4a25345da48778bf6032443b494d86623ef42884877923e147c292892f1b8e24b2432c11507fd11fe26b834f0a210c5e2c1847f09020c5c66f46a98d520ffa427c84f10ee10ec43a4857927e253421e887e909f11242218936908f0fb421847ff8a0e0e023fcc2df1e6d1fd627c84f51cf51ed655d853914d11eae0e581fc8f3b064c5d2461b87662cfa08dc61f0c36046a3cdc3ad060e0d0a3aec3b9014a006c1ce4741832604c238cc37f01de12f46b9471581d20ee4052801b07451bfe77781788cbf112440342a5851e0a922efcfa300f5032e2ef865f0b4616a406580c70fda115456687ff095a13841968539109d197e2ef85a90b5a032c06380210cbe1fa422a8acd0ff212b4270832d0a72211a32fc5df0cbe2d9c2d485b10196031c22a8acd13ee12b408884e1065a1bfc14387150fea2f6459b4715890e15ac41a85390a7a3b443ae46ff8f3614e43d5465f803a004c3b88455023a27da2efc5df0fe61e7432f8acd091a16a42d885a30b221c54391874108761bfc2dd82e10e320b6c633465f8fe61e7406385df017201a4033801d00261124091865e8f3b031c2ef85a30fe602e40348067102a2dc439e843d0cbf06cc65345df8b5216b42d885a30f3a215c3c687b50fe6219440a80c7017201b40358069003a004c39e8123022e06cc3d481ab0cbe35bc6d28d9b1d3213e415185de8f3b10dc2c8879d0b761bd432687110fe62fe60d584b88f3b10dc2d88e3f0f3a2fe438a4e3f8b2210dc2dd86ed1dee2c2c3d44e398b5201b403483e91c712de622a8b789c73129c21a4e35827604e4661483984fe) (q (ReplayFast.packedGroup 6 0xc1df82568c970a4c62f86328c4709ac7e545ff81ba052c03d454d8a9a344c69180ef04420844686454d877a03bc0018d23004e3c546878349840e082c68684e91a250c4679487868063083469140038006343c1888c6b1a460d240188d128693348c001820b1a1d0c46691800305db0834687412d8546345a039c0e101be342c0f98c6a8007000c68380bb019a01cc6358eb900322cec0fc40738006341c0668d1506220ab45c34003819a0d24150812d18d6000c039813f00f234946858311032e066c0e08ae51562348471084f11a361d041d982ec869302ec06681f90032070475c831118d504b609681f50252348c3258d130422343402581e909a23c145b3412d8176033409681fa8007348c63580cd042608546868d151a262e1c1568d070006287a188cc231a190bb631386970691068e30d84970257184c34a40739a4604ac6858199159e01cc68a412b8296345468f80738a8203341068d0f00e6341c15681f903fe073420e824480e704fc685806100e6345c132819b1a42176c1db81971a12022c0c080cd092a18647fe86230a9a13c40ff8aed05420bb468840fb801234441a584f115d9000e63580dd1a2e060406680c701822c1458180fb1a4a109c1098d0d1a2a07045c38ae906220abc15482a109e213fc68d858906c2068c690819f1a122ac42ff812b0c4e3b2468c86970c0e2a5403d83f100060d141d68ac4884f109c63540fb98d603ec213c2151a2503ee63580dd01f634240cf8d21076e31cc68b8181019a031c060805f160a2c0c1098d0d1a2a07045c381a315d20a8415782a91a3614042c4810d152a34647ea812b0ca61802188c0cd0a0e2b920d1c0dd03020d841d9800104ca0964692855b1a2503ee6398c6b0346346c1da80fb0426070468641a3834a04a40a881a3160a2c0c21380fd18e631ac07d83b11a3a311c1888181019a031c0138c6b160a2c0c5c382a10256346402c8ea71ab635d42808c0881f703f40458181019a03ea639c2651a2d311e1098d0c8edf0a840fc46c1879e3c52325c26903f63b74683804d1a3213c40f98d0b01da348c15086691a3e0d8c0a0808506ea346c3b78ecb068d06d607881b483e7345469181571a1a084417a8d12801709c4360400786ea32c475040058322018415180051eee17bc7d6800b03e5001600280070c950bae2788355069a346c03282ea8377094c1348d0f1a2e06ec15181f31e5e1a1261ec1871a2d308e1098d22982f0d24606c3611a452fc60778be998d62ebe10a8d22972307441184b7d80ce03b40694b6d811a09747bb425784ae096c68990151a212a561878a9496c734541568d0696c334341088d1296bf344c17a8d1496770ab468a4b098416348a519c47b1db1287e17a8d0a91f3348c018c2070062343244bc4f906060ed41a544398872287c51988838896111446448758886112453b44278842109c0e54857828605240a58d6e907b0b741684813909e215a3f3c71b11a51f4e09a87838b6210ba3bbc7770226045447c477790ea046443543c984e2141c1e482e10ab11dbe0c2812e8ed3015c09247478e8e390472e820519e11d1e3a3820d040e33223a3ce2f0426334a394c4c70d2507ae0f5872918ea082c6394729841a08546a741eb9ac207ac63d46b39a9635b2306c19f08e23c8a234c5e90e5a11a439486b304121832234c747041a08542344747975e082c0ba8c728e5b2cec5b18cc28e3704645be4707838a079a36cc0e91ae5185e103820d199d17a65af85e9193208246df460d82ea35822f4cb9104163212296cb6d0a5a2d8444b453f87ee0d5c455452d96da0844109820719a1137e0768084896f0134040433b803200b419d43df87c230f211ec707096d02be1ef811507f5009e013823d015e2c2438d87c70e8e220c3b7821d0f150e9e10e83a6815f08f40138023002a047405743a7812e024404a8093013a3564696838d02b21f4a057c7830eee1e2c1c680ae85971da4657423d804e008c00a82cb08c2047405785e9002a0b2c011811d0f2e044c00a8023023a009c057871b016e0244296883d0356342c11e83a709be14fc30686171d72320226fc015004a137426f81e91b3114b6089852c8bd31cb4390838d0e7502be04b8091012602bc3f386d91c090b2e5f485e9004e00540118123059614b440984430e752fa62f4802705962fa4611881297d300540118123059614b63f3852d0e351f9e04b8091012602bc6c94027818202dc0d980270bd20f4c29385e90a461f9a013c0c5004e16343e38bf1029a2fa460682f3174e3ab2606c0c501860054012855d0ab207945da4bf18b9a0b6c7564be989822112584c46116112f2619686e497570dbc35e4b91841a08546dc488985b6357a2f4c8890bd11df63be8d8496cb34ec6fb81731b3122262a5888896c3083410a82131c5917a642e87c70bd12a067ba879a94f30a446af42d7812a024c14882d694d305cc69e48d1976a005401287c703c914865d58520919f02540498c16912f2d946624895818603142ac489187c2114c21848898e4e220e04a809305b60b52406c3e90905202629181dd181a19b2397c33317d1029612780e70149090e1218fbe8d830f240da46ab88ce26522b2c1c11c410f561ea8b910aca1392286cf150a19177e2cb8f8b126111ae02c86c106750fd62ef807a879b) (ReplayFast.packedGroup 6 0x348c00084f1006100060038c6b000201ac1764001804e001c635800100062c14581820d0426343c6868d151e2a19d40e082af07560aa40048a951a320eec68d87c101a2287a018c00718d608341098d0f15d23432003cd2300e6001c692802700ce000c01880051a2503560268eb880e7001c6928d23004e019c001827101de034c08480079a4601cc27884f31a3603bc003407380e6343c58488f91a2501ce08587fb01f6035468d83b51a463c1468c835906060d1434b80ef00ca009c0f98d0b00062bb4688825f187a186403986c11a25042e06a8d230a82009c03380010a1e042c02581c1005e135c122410b8a8203542878d2301f603bc01380030d822d8207dcd2301aa346c7828d1906b219a468f83b506060d1434a861303e6342c2a68d21031212c424b85db1a2d03561dd8d23004e019c00080d51a26082c1088d0f1a1a012c0e0802f06120c545b340d59a46009c00180ed1e2a343c1ba834881a304fc5b1407d826e105c20f8d7880130374685807316bd001607a8622800300ac2a28d1b00fa342400083ab07660eb46908d1d08f60e8a000c0091a42001400040319612343a002c0d51a1e151468d80311a0e095c06880fb1a4a13e400240d181a2035468785451a3600c468380f7015601cc689876f04d6099c0988d251a22189427c831081f7035468780311a0e095c07b826f1a2e34440c882a3070d03560858d0b03e631ac07d84f10062341c03080d504d2344c039825704da34440468d1703223ddc7ba8545182e346a085c0d501f609b4688808d04ae09a468980730062341c0308d1703223ddc7aa80f7002e19ac63582eb010503ee06a82691a2601cc0188d071a2e06441368d11011a141206ac0091a42000606a80311a0e007401180030f960ef468580d3030a03bc635813f0012348403e8d090a8a346c0188d0704ae03dc54d8001011e0d6c68e8d1908f60e6a06ac01d0046000c06a8390801304ac6878029025a00240398d1304d2043c27881fa8013345c07d85451a3603dc0188d07025a1d0431386971eaa04ac687819300fa3424085806104ae00a42f78b6d001234441a5826d09e2275410040fb8a8a346c07b80311a0e04b43a086270d2e3d540958d0f0326018412b815d0bde2db407d415d80fa34240868b05160601cc6898269035a13c4087412d8256343c15080310a8a123403e8d09021a00a45f381fc82572c2468985451a3604ac69284f9025a00c468380f704ce344468b82a30c6e1d02096c0311a0e182c2a28d1b0256349427c80311a0e095c002c0051a2d04ae5848d130062341c0c9825701ee09ac1db812d00fa34240158029011a023c688812b1a3904b609685ee82570f141188163074501f668b812b00fa344a095c12b1a4a0074011800304d60e240958109877e349203ec07d00e6042468780311a0e1a0400e802300060eac06980ef158901f6039812b1a4a042468780311a0e062c2a28d1b01ee00ac068826f1a2e344415182c900fa0574213412b8212343c2bc812b0a8a346c0848d0f09f200c4683826703763442095c5451a36042468784f90062341c095860b825a043a2bccb091a2504ae0188d070212343c09685450af2346a087c5451a3600c468380f7003a008c00180d501a60ef41dc8d210cfe3472084c029021e042403981bf1a2504260a8810f021200a409584268213151468d803100520ed4692827102120802087c10f1a4515e61da84278062341c045818b01ee095c2f7410f82a21514018801d0046000c08782710af20eac21380d28af300c42a28151021e09c41db8d070316022c0308257092a3b243058684821f15e45a9850b0b06043a2a2c7011a1e00c4683812d0a891c063808c6b0a8a0a8401485f70d051c06380834d002e020a3b7c0311a0e008c00180f51a2e3c541518d0e8e03151415080311a0e1c040968d0e8e0300a40fe45458776005c3808545010631aa380c37518d615162a28683975e344a2a2c0311a0e03dc015854504d609a41338d251a1e345c688868306e6348c27a87871e520dd43128c6b159e1c02341c35309e22c9431bcf2f0f0d151601180030a89182e014876e8a0b095c07b80290bde04ae15081fc82130a54601407d8c6e01f43054031821204ac68982691a1e23e40188c6a82572fa408480bd002e3ae2084cd17020e342408480f7005204ac44b8f450a0a0f2c1e286831a4114162828d0f00462b74691415d82ba0eb423283a31a392b76001820b041a344c5be8c6a8d07347459a82c90d05225e09581071a12063404582570a0a343c03183b7092a008c00e80030756225c0694ac5841231aa44bc0f517e2344a1dbc01d0046000c06a8fca8257041c68485051a1e007401180031a4a0edc06a80d307760ef41dc8d1b1a423474233812a8d072ac4688412b95c204ac34143b79a4a041c684818d0a0a343c031808b04ae0edc24a8f770c263dd45628d1b112e2b7468c835519fa30346354ac5820e34242148d210d0611942338ac4876f042408383b7076a348476f8d1a958b3b6468e4ab184622d0c115450596761412284c5010a121622213c0f501de109a329c21518d5141601481f884af095c6398d2484af094c01482570462344412e8d1684af008c129801d04ae00ac00b8029160a2c0c14c83ed03f6098e27f850484af343c00e82631a4a))) (q (q (ReplayFast.packedGroup 6 0xb62380c09517351b663a185b68d970b6c16846c182aa142a311c6231d811a860ed8d408d372a2c21e8ab28c2f185c2f6875a8d0714ec29c88768d0306ac21e8cac821b05ac7918c25021a00ac0678353086919fe0cf8f22888f111c63244a98b520c2425483528cd7115409046578b2a14742dc4653899e1672125cc79049518de25187d28c6707dc2a98d488283050463e46178c2e3b8a318c71b0fce044c4c7462f824213e408e46258b0a301a311cd8b1761040e2ea85d1176a1344195810307cd185e4a181e309dd184e0458467075e027a2f7cee10ed1042608488c70232222a1d8c3b10bdd182e5908712858f0b1c08a8113131917f66d68e351bdd17962998a6a8a13142415f426184c2097472545c186f23a9c5d845bb904e16d620d870911c116862bd85730b02161c5c844a9895217022ccc5850af616042c381d11bbd0bb61768480875716641d54107852a041a1efc58f07bd164629189328af3082456d4393875a0e4a087c4af021d05762d6815c8a9f12ec36c454d81ae399a0b6c27f02d911fe2d6847e8a8b04f43ce451b88aa273a285c48711e114161bf856089f716a437044f987c2361a272c1c31bb912d616f8e16896704f466044978b9627aa238c2df1b1911662d88d52882f0b6c65043ed852618ca1f3c0551de90dae029830b0671000e0cf8101000508f61848f42844711245fa8cdc83af10dc33e41bd837a26740eb89a9044625cc238867d1126115c0d58079131604540a7862f0d9612e2111c1d7019226a20ebc8f703ae25940de899d096a0f9c37a864d0965075e4bf83ed0a9626a40eb897309f2264c24b81bd133a25fc1f48445082e116413684b913161d84362831b0682195c293836a83af125c626899f0a9626a420b84e50a8206f44ce89ab03ae1e243c5834b11ee0b7c2f68459077e088c4c9823d1bc1088e2d8858d07d227ac4a58b1b044633fc4068709057d13e60de899d092e26ac247844509ca150424b89ab0a4e1792272c83914c1135e0fd8ae91b9d12d62248892896724643fc44978e06155c3c587890b4e06f44ce834501760a0c24b89a91126152c23c81ab01e603bc39644978b4e26941eb897308e206f44ce8eff0dea19342d48893162a337222cc1bd08b22672238c1bd133a111c44944598356224a213c5a1182a2d245da841f84e22e1a20bc48d112626ac0de899d082e26a422484b31361105e0de899d0192168c7798973086e115c03c898b035606f44ce84b50d8a18ac08a814e83a707d40e943cd869a16b41f0842a843f087c50541bd837a2cb44d441bd87a625cc36e83cd091212144c5897f087e14e44cf8c1b11ee09fc0de43cd83ae25fc47b85391da216344cf43c58b1e283a0dec3c513560f3440f86ed0d4625fc20b81bd0dfa264a1e6c7890f160f4c2ae897307b20f4428d80d30aa626920ebc5cd0b962ef40eb896702b2264a1e2c3cd131612241e281af11450f361e6897f082f0c6c1e98972879b26ac2c985bb0dda1a8c1ff811511250f1625183c50936264a1e2c78b07a21e24530828112fe0f4c4b983cd13160c6c1e28b2d135212340de86a11d3212844d58ff717410fb629e8902879b163c24d84a30f2e25fc4c983c5097a12ec003853d1206235c4b38159171a3b421e2c3d312e625fc25d8b2d135210fc4c5849b09461e5c2c78993000e14f448188d712ce05640eb8ed081a30b7c06843c38b5a10c21dbc2bd026d0eae267854309f5092e128824b05ba350a1c8c4c90d25087e10f84ca8713101c09043879c3237c409f8cd28397072c67f4311862215b21b6c74313610d2e2c2829505261d6c77143498216136c7758b30868b0b8445343158a2e16547c6431185f20bdc2fe85c2825b0f0c09642ed82ca05ac0cf847c85d725a4190896a855f0ecc2588343079a1132111c22305a10a8e29c8535157909b616f8de284af0404122c19702cd0806529853d128906160ee8185053d07ce0258082837706ec7328e49040a34120ddc61719b6084c7194107929e284c0838aed057d04c608781310b2a169c547410f8262043c34d4131821e164c0988191953214e452a41858c6213920aec4d7069e142a098c1310b26165c4e88595153e13442c688331062164446d850b06a20d34517852700f22ed43d28f05030a33c2098c5930b2a2a7c2688d48821f164c0878a930b26165454f8551154605745da87a500b213442c688330b2e2744418859102620f4c5178527030a11fc6ba8191005e078429b8946832330247828224830b0aa40fa8d95032104c62c98595153e2a8c0ae8bb50f4a0164268858d1066165c4e888310b2204c42da8527145e0d3422c8329169230a45ab8d7503ea0fb454a41318b26165454f8aa302ba2ed43d2805909a21634419859713a220c42c88c2d026207d428381850323302454a41858b0e0a4414a8d531402350c0b28e791cd20b2470941318b2620cc2ca8a9f0b2e27444188591169211fc6ba813082bb164c2998a988263164c2ca8a9f069a28bc2cb89d10b220aec46d841d08963a02087c54f021d04b618583a28257178469f410f8b2a1b74547410b80560db2084c1150226260a07dc8df1199034613f82f680e7065c0d94031850e201a004c5850aee0ada003c10102cd00060038c6b0d0603d4000400388e2059a000cd230002001c32940019a26) (ReplayFast.packedGroup 6 0x2c042da871b00f9221603980271dc61e1c38e81e30fc7149c28e892b0fc628aa40ac0270e463b8c02c85c7102a0afa391c5850e4520de2c684ef09d6100c2be86df1b890ae62d8807301a20ae40998833038a20dc02c8815056d20de039883301a20714771883589aa208215cc2b9038a20c2419c02709de13ac199871c906337ac27546f58b0a1bd2414c1f319fa13ba413c51d0a4e22ca410c2b7103f07ec67f827d0ab920563b08cff10720792391c4d5057e1c4667f8ae90ab91bd60e284ea8d07134c311452384d206b2159c527148105762d980730f4a2ed402c84d10b5e1634013859902ba37ec1f08d950e4505762d7858d066e0c34231847f02ba0d3c159842a8097012c1c044b99dd6359217cc8dd0876232a08fc4850bb101ce03984b9023d06d61df855b07ae1ccc17d411f804e047c16d8a1300e62bb43bf83cf036a0f5c2d982f90e222da217cc073023e284c5768291129e067434341b585ee0be415a827d0369047e08f807309730f4c3bf411f823e01cc3bf881507c2115425c8a5f0ff209b41eb8ea50fa606ca25cc0270aae0b843f7411f80e61dfc01383d7068a1a0c3fc81a5101e148c410859313621bd432684b91332047c53b46838d06207c29e88ff1272212c4a448218a3a2ae240fc51d14b9205641c8a5e901f147407d477f8a46149c3bf480d8bae0bea2ccc5511ea104ae01380c7103202e2039c599142601cc1ec83d1101a178423f8c59025501ce2cc807314bd201e063855c80e70b6c5098291100e08a41eb80728b3316641ec83d114be203601388390aa602e40d787f88b33203c2cc8a5e900f33ec406459987ae09fc16f88070ae60a4c2cc84fe82571bf4095480f99f6203452f412b852204aa406c0271072154c07987f88ffb0f843fe412b929e284c612812a900f1fe403981b3033207d469f407384fe20e427f87f90aa601cc55843cd88aa0f323fec455081d10362c785890b9e10321f1c58f0b960f8c2c447f38b1e01b439147ef879e1fb61eb80b88fd30a8c531471385be093a27fc2490e2609321e1c5230a4e22c45108cbf12dd0ace28384ff078604d415984971f8d1f9e099811c8fc7164c2478a4c823f237408f8a028fbf21141e58b388fab0a44613894e8aff04cc2bf47cb89362d023e4c1f51bcd1ef62e383f085330a641ef47b988a620da10fc48907c21e5c229821e823f110c08f479982322f723c6c24d038e1c4a3c5c1d1045d1e2661282be8b3f115c2cf42cf85b616ac4228b39059e284a3bfc51d146d18861f086208bcf179c59c47799a8609323b8c1c717fd1dae75687f88e03170c2bd86ca81cf039c053401380261c02399c0130e6515fe009857e87df004c1f7431180260c421f8c01307e10f9e00983e68207004c08146178026185a1a5c013069518860098620868b004c1a2475b80263d6a39ec0131529001600980048e47004c5ab471d8026250a388c01317b11b4e00989a08d87004c65b40f3802603ca340c013114d197e0098d5a8b8f004c6ba429980260a622c3c0131955129e009875a8503004c14043e580261f7a069c0131041032e00987ca818f004c77640b98026034a017c013005d01b600983e480d7046408a888480d30c844544067894e2112018cd430b8500860108a170a66286a010c5390a6a28e200fc333163e104200ec11502f1004e018801f08b600840098b850192007a009c013003e00c42e384f10192019a009c0690026007c00e8b81024600c422d8b0b0f1101a600f80c90e39019e010801f05822d52018cb6b003f02e43f680c70172007c3f1844318821dc200fc0c7004202e40348799003e1fcc224859700621dc200fc48900d201ac03382c3003e1d1a034c0c7004202e42d88069019601b444887f300d60afc14287710b0e197c2ca85a70fd1161e3f980c7004202e43f785930cbd032e01087e3088616c45ad87b901961b743f787710b26047e08b87fc819716c4036806b00d2118c2c38430818f1c7405cc6c301720f4c06587f305862de45ad80c7023e1dac3bc86810efd047e1e980cb01720b0c0638b5b16f21fcc08f87bd102a112458587fd0b2a3894407411f887a045c41187d50c1620a2063cb7907a638e408f86d281730f4c06580c70172007400986c316f22dd2361c3d301961fcc5bc87110e46212c39e45878b0e0afa08fc01d0026047c58580b9018e06cc24687f300d6019c5bb84370f161cf43c681ab19ba366c64086c3040a144a3c5cb0b0f160074009811f0e4606ac594478b935e310466e87108da701b403486d2803f004c00f878b03c91f0609f8139158d1e2e16f88350026007c3e485d88f1301ac5bd8dbc8f0f121c4ed477d8b1a3ab2055c0ab00f51dbe363854c899b133466b454987c61522188c2db194a0c4228cc519156e149451f45198a3e146451d447988f207c466c476189aa07042754345868a1c0a3a1c04901011d062608d728cdf19bc3be473381262f4a337cb6502ea05bc69442d985b219ba2bfc5b108622ec42bf858707e114060468089011e3562209c48908250fc66738ad2864b0fdc021832487df172c2c483f107de00ba025c04b1d7202f45728f050382140427f8b668a031404553804b1d7202f43998ae48a03012c75c80bd15ca3c140e0850116cd1cce0e0873303d11c6e1cd800e8e2701440f442d982ce)) (q (ReplayFast.packedGroup 6 0x16e2436c31308611fae45688b9091e22ba3f2c4a3093e031a102c205171d17f62fe8145027e3602396ccf717122f5c39645218a422e3c1ad8cb300021f940b88d8e823703e408d8ba48fcb368c1ad8da48fc321c449f844110fd19be71a8ca88c43135427642058cde081431041439cb2050c6f844f389e613d427b8e7c89e739542798e5e8f7705b46a188388d9709f411586ca8d3b3ab434e4753913e14dc43643a78fd61f843dd8753074e1f92442c0bd019a06ca120c241198d00ce01a803300011cb65c48bc2824f1cb409381ea90ef03bc04248759cfa397c27b8e8485631c7415848738222146a437c5330a6a26fa2b1c11912790ff62b183fc8f33165c3cc424f812a0244127459d81c6334a267c4cf0a86167242fc53513d115ee2bd8030907b14d448b48378bae291241acc6f12810a5e14b8229107920ce29b853510e51e66143879887bf13441ef48279bb6340c0a28e289043027410e8d5c8eff27b448d415f8046057a341c4d10d0514663bf85188ba317441288077049d20660668c9e89af09a426b41a38766068a361cca50d8520560cb83e48fe70c7c71847ed8b120c3c2008e1c8f9710fc22588d2825b003c76c812d08691ef62cc8ccb19a91dae2438bc88ea30a1c14c473d9506212c5544723865a13ba2f1c4ab0bc5161e16f815c82bf0b7401580170d86161c113815f017107160e280730ceb16cc23b4621993634ac5348df88a3b14dc53242678782315c1c041c584ce14740e242f990ea0be20e2c33f038a2992287c5530a1d099e133894d14bd16662d68750878726ec29b890a867f14f429a895484cf149c133833f0a6a099c28e8a3c853304645914267804e01cc13385990c4213442758dfb0e5e19d41e185cd053119d62c785b309123b4416181f300e90f0e2cc862109a20f0c27544e581ca09321e1c2df04fe13941e18d768c43149c01045998a4e153e2a7891f0a6a24922a7c5370a7a286a23bc2c301a10f0e074824c862f163c310428182420002133c28107862ed43d2805900e6099a140cdc70785099e2f6826708fe0cda133c675103207e20aec15d049101f657683168097012c5a4407380e601f42e485ab05020f842c680271bf616640e382670b1a0ccc27387bc84cf01f41708633004e1fbc039807d0b920a042cc84770dba209c133854e8b33172423b84eb1066161426a873c88ef0f842c6802707da1662140c76b00fa11dc2d585c900e6163436e856d1b3e1f2c2a784e71aca0a0414981c1038e108c15f454f80fa16ac2b684fb00e6153c77184d30e460d4c0f9841b19ee22da3e5c07d08ee13ec170807309de33f4039807d09d62ce426a8cff004e031c296454f8a9e1dae03e80270c6f0b8427d86330fd9153e23b807d0b9201cc01386371bf6153c19985c715e6135438e873d903e04cc39e454f80e611dc31b83e100fa16ac2e4858d09de3b8c0e38585103e1cf4099854e8e7b16ac15f454f80fa1724039858d0c6e0f842d5847709de37ec01383e7139a211420d8814850301f431984fb05c216ac2e480730b1a009c02c81e50e7a0b7c5d48281052216842a78d968c6f11dc5118cbf104d18ce2ab8b388b331e940dac32b036911de2d3807c88b31bf41e087ca862f07ec1348248856716544ac41b589a20ccc3f9407d80fa0f4c039807d036a0acc18b433f8a3a286218bcdfb07c2114c3cb84f905730c5c08e42b387a20f6401384d10c6602e41f084530c6d071629a853710ed06d603e81b5038a0acc511424b8bda092c27742b380e6163416f8829104e110c3fc876b099212420e2c1c500e506d6039807d067e071415981b514b60ae400d81e51bd90ae6039807d067e071415c82b3036a139c52d881f026a0f6401383d1017220a413e852c836b04d41ec802707a202e403981c51dc613bc2698c5903aa1ba437e8c2504fa15742a08af1036a30bc2468bef06db289429b8870836b10dc0da433f80e601f40e285b107a20c3419f84bd13b20d4c75389b4838b134431985b10b32009c1ec830d057202e41a78458836b06d447b892906da045c4f6886e836b164c61c88f680fb06d403e807308ee0cb44d98dfb09de15dc40a81c50a3511de2d881b500e601f4013834b104211dc30b85ed0e22203e09982be88ef01cc03e81b510420754407892908ee23da410c02709de13ac198871d026617020dac07309a218cc03e87a5004e0d2c1eb87cf104220e413f82df0bda06d4558824c90431e941988bb50b5e07943b087508fc724ac21d89288d9b14d40de433f861a1a0c2188ee306120ae218bc5b11c0d0ae677186cd09d5099e224844b1461071607f811d00aa20ca0aaccdf02a90576424824c80fb0574039807d04ce1c6c15c87f9038a160c18b86db09ce103a18bc073026620ca15cc073104e1a0c039882910be009c6fd8ee306660ac62e38af2838b3b8c2758333038a1f6c08e82ab8b620f84206426780fa01cc414815d104e0acc2d9858d004e0c3421c84910572048438d8ca70ff20ac4155858909a613541338a130e121f8c09a833f062e120c2eb84a5018e0bea133c22b04ce02f46bb471b9d9e1a4a15cc0d10572296c69382b914b601cc0ae84eb0b0a15dc41042b980e6057477185850aee20d203ec07302ba0acc2d9858d086e118c6fd85b1057220dc40a86db026a04cc442840309ce) (ReplayFast.packedGroup 6 0x157a0b2c1df02ca11c43e380e90689077e0e281de840b1fa415185e483bf08140ef85390bc908160ef803d0fd1077e10281df02ca00f42d9816d08e2086c06882c3045608bc29c859107862022117c22f04da19b437686731dee08c47f5882f022633aa118c8a5140620f44fc422b844e253c3fc8ecf1029081633686ed1dee077c0b2816d08e208ac1188255040a164c13e82890886045c0ee8c38851316444f1427d9142387c45d42558a7208c60b281df02da11c4115803d040a08be58c8c31114a32fc4fa422b8b66089c11582c3129e1fe40a9819703620f9400b87930772059c46b849d0ae211f2115caff035e0f441f2420585be09fc0b68471078a2e6421982e9071d077e628803d189506d604e898082cb00f452f416381de35da073c04f11b900f60048723007a039c00488f308e21f8a073cbb500120bfc0e28163108a16ac27588f31b9e18cc2c28471103e08ac15f841b01cd058e00482ff038a163427588f31b9e161423881650d960b3201ec3d3001300f413f8008803f11140b140098012007c07841638896239202dc33306560ac200fc01f05fe12240048437176a077a01ec05b05fe00f45da82b2807b016c004843705fe00f45da871b101a077a01ec00905fe016c21b81630f2e13e43dc8231023a008c01e416389120b6c4a782fb035e152439a8d55186903c626f892a80b7007c00485b30872163416f811f1afa1fe4007877c803f0db4004cbb5003e09fc02d801f05fe07142c68283010a03c42e484ef09d6135c00486df08062f2a078c01f00b60bfc0e2816301e205920b1c16302cb05942c98c8e82c70bbc2d8816282cb30dc10240f185b6284c4a78de30bc2309415a405b803e09fc02d40e7824239b47238d6b1bb608ec3bb405b85fe007c078805b1b9e09f427681fb0011016e0da85b301e20bfc2768577003e15f42c685830a46161415f870901ce048417a805b08c60b2a02dc1b501e20bfc2768577003e15f42c685830a46161415f870909a6135409082ef05ea039c141811f010a0b2c20e813300b503c62d980f1003e296c0b2846304fa33f40fd897082cb03c477085ef036a007c2d98cfd08c6124417782f505fe039c5d4848b0596059430684750fa5081612a828881e3081400f80f105ea0bcc52d858d04fa047c25b81fb07360e7c5d484c512e108161028a5b003e0bfc13e81fb001213aa102cee114b617bc0da801f05de33f4073858d023e09f40b581fb040906d600f82ff1426328c52d8620803f2ed400f403d86660cac2d784d10b1a171c1f1839b001e06d401e81d38526074a01ec5af0bc208bc0c1878b039e192c2128d3e803f00f417f801f056708c40d6c71b0ff1007e00f82b90e360bf20b1c29114f2284c4a788b90f12058c243829118b616c40ef871d057e2ee420d850a803f0bfc01e82b30b9218cc2d58845074e175c17f858d07c2077c0d6841b057e1614276801f06561c5c2e343a78fbe364439482fa8567163417f82cd038a0acc2de86ed1dee0952159c2890b260aca0efc3e1136e35540ef42cd8b9a0b6c4a782fb032e1a7215cc2ff046200f2144c8f70efe0a2443e425591ee36243bf42318f2e13e41f0845303bf042c15c403d859a0bfc1d3803d05be09246e787f9110a08c201ec5b305fe0b341d384631b9e08bc41f8121038a13746a68777000236d46e08dc3007a06e412a80db04f2196c32c86471efe077c3ab8b2a874f16c416d83a704a2284c114810705b629e4148858d00fa234c15f83ef01423af43fc43a78b62253c50982db0522178415f8c2507d2324444f822a859b11642c684ed0afa0b3416f8ed1098e0bea02dc05b005e14841d342cd887611642c682ff09da16141668121093615dc3128f230946043224dc459024213b426984d5107e0f64042805b0e2e00ba21dc58d08760bfa166c2db023e0b6c45c82cc88b3296c1ec84b7103e14b221dc5b1023e121422c849b05b616ea1e1c11311410b36148894f184a1a1a147c28f05990bfe5da82ff08e210cc21d42ff85fe0f0c494443b9b9e09fc0fe85b3106d0f0e3cc88f1087e0f0c238843b11e70f5c3e784ee887726e429a89ba878723c421d843f0f320f0c1e9892a91e33104478455f8232157c5c985b691e31e64366895e8f332ed46e781fd0f3223dc13f8471086614b23ccc1c50f3123860768250906f0b0c08244df888a153a17fc72305fe137c5da82ff0b662c9c16187468f4307643d042ff838a16cc16182ff1c8239bc1078cf085ff33f4042856101d620dc17f48df833e02e2445c43b1115237605281ed017a08c2469c789168522e657682d08f971f2c5148443117121f6419887c907b123c111477f8efe27b441e48cd854a24320e6c1cd0e3a030c0fd43ef8e3a0fba45bc9ef071a27fa459c1c50b791ed646c838d1189000e5a180030ad91be60e386f88b37166c3da48b18b92074401842039cc6391c5e582030e6e39d2456c09d14a5229e07a83da913f221417d41eb813a07aa357c93f013a293a187c6af061e136a337c1830b8503360668c428bfb17f43378c98845b08b42ae489787b20882034c8ab00d222c2449ca111429029605282488eab27c404e891c8e2f1c5c3aa47d98eca08743ec489198b2120a07dc0fb11d5047e2e5811e9117110c472487f91d62a1c21e8aac8d371a6c479487193ae)))) (q (q (ReplayFast.packedGroup 6 0x7b46a88341007e04f46f8810306da130470c81711bfe383209ec2af1cb2026c7298357007e01043738cd30a9a1804347861b1cb613040d083dd1c31040e1578e590136394c1ab803f095e010436786951d92184435384511c1a05940808ac8813700fc0818485027a395404d839b1cad04f6081840907021da204dc2390136049634c8cd2813708e43e78d51055e3964020809a8207040c72a82af1cb23c14669835f1e0a334c63c8d5100ae01042a686010c0e3d24308822b07e6049407f8101027a37c2115c2af1cb200fc25780410899040e1c0876908023a9c2d6805717be08f45d4822b02050e061c08c791aa10e0607f8df10202383402080f706aa0dc43b78cd281ef03fc6f881011c1a062c07b82af1cb201047ce8ec90c0e05c470c8f8719a60f942a642af871e00fa153c4331aa1060666980410a9a0602115c0271cb906066a886b3054e1d1a01fc03f024105261b686ce828f1d0c66941438a9a34d46a8403f808208e40a18e53028e395c182803f0d7a0f6c6b98e5b0a160524282875909f61faa0a4ce5b1caa0fcc0208e5906ae0abc1158e18807f050c0a38e5706aa394c18283f300821b8c6a8803f074a0c8c34486150d1e18243cd854d1caa0dd4669414784720ee41ed814708aa39620a3c23907720f6c0a183f3086e13841d18ed900560c043718d511caa10dc1aa804107021ecc70c82af073e396a0a1cc5702860dec6698239175639542038e5900ae395c020809b0d6a35420a1c239175639542038e5900ae010467d86d10eb6395c35a8d5101360204669413d8d4e383204dc35f00ff0c1c1d685a50a99010611c81471c320104669807f028606640d9807f0082334c0a18e59029236ec07f862e80ff026c6a8804119a6035c02f8089028e386411c84c9036601fc0c08e51027a0d541b983791caa0db4729830306863dd47bb826504b2397c1c3c55b1c9904f60a38e190472132467d81b2808319a40a38e19027a130472d8e591e0a394c1c383751cba395430d86910be21ecc0ab8dbb008238ba09ec1471c3204f43d98dba827b39640a38e19027a3afc6f8409b828e386411c843319a6114c0d984c91cb2050c0a4809b1b75114e2198cd3028e38640cc8df102761a2c6dd438f88a604820cec41d1ca9051e11c819d19a6051c6f881390d3236ea0a3c19d19a619a40ce8cd3047239640a386611b750e1e11c8084833b01bc0d281451b760e1c07f819d1c1a047402781711aa1067603781a5071e05146dd838701fe06741db438f80de06941c385491aa20e3c14881710e1238321c7c5491aa201bc0d283871b3a0e3a2a4c06f034a05146dd804f1dae0e1a2a3c1751c3113960b98e0c87bb05d41ee8dba89c710a46f844df86ce3972266ccd31caa0ff61b08e5c87cb0da472e43dd82e238340808be4873f05c45bf8e0c871f05c470642c9883637c211cc0ef19a603d42bc8e4c845b05d46dd421d8ec2332a0e7cb51169e17620c1c183045905fe31980b880d701ac455811312d503966e985d8813b039404e847682fb044c3e281ab02fd056632483fc81cb255c29b8abe813b299c04e853d12ad02760728a0d134e299c47581131fd6199c31e864d013a05440ac8a9d04da281c556887f17f105e65cc8633039e1f7c42280310cde0afc0d081c30ff20f9423840e58b62039204ec17902fa069404e87f912ad03960838abf129e0b6c2e689a701ca08743fc853712ad08764d388eb129e05440d281130dfe0a7a072c1d503b207744ab8ab70ff211c45d480e507b907e658c8289058d05a65398a53063628b2041c595099a2cda03bc07712260774482407792262542006c01b010601dc007801b005600b41c1865f001a0e641ac822480ef006c04185cd005a07e41bb807709ca137a03bc01b010600b427181f906ee172c2be8575071e01dc1cf854704720e1476c800d0592144427b827f02d20874491438f89c6006c041820b071d07e62fb8dfd03f113960f7847e89c7006c041822489bf26b40f889dc89af106421344b39dee1a8c259427d8d463bdc13e44c583aa059225bc1130356386a259c29d0ace304224ec4cf0379126e0f181e1005d00ce019807a843715dc2c2821b1bd5124615c869a88fb250404e8a50836b06d448344758ff20b7c0ae4459947e291c2a18a428877019404783ad1eed04de22e8085010602ec00b8136884b24e40ec89868807154428a401d951a29bc46a81ab00390fbe2cb89310ca21bdc1f1c1c50b7105066538857028212cc0a38c9c8283215c0a08c8087872aec29642d38866238404240cd819a059c16943a780be0194676436d9caa0ecc72d432b8fb22172114c027012e0254297885c83a708a40e9406d8b061cbc036415d89ca0572167c5b1059d0bfe14a8c0485fb22b44a242ef8fb60b92174cee309d601641f8417f9dde05fa0edc1db03ba21aa167c2951c050b3618f897685970f9412641d183a2029215cc88b11c50ad60168bfa8567079c0b242a38056059a144c1c518a214e40b281d50a66177c4e040e781ce372a13ec119053e138c5c540038b560a44372827d0006273213ec58f0b560a441f086e50bae179a034c7f300d1073e0e7857a83a713640e942559db2003a081c1030f49063e0c78612846309fc2c3422f859e253a115c3e11699086e29182be80cf019c46941df887e) (q (ReplayFast.packedGroup 6 0x396c2338e0d006638640cb835502ce005c766402b9caa004472b80370106187c807839308ca01240198e190472066c04c8013008e38340b3867f002e00ac16d86c2808f00cc70c803f1b7605cc6a8804701a22cca04cce550022395c18383ad006e020c30f900f072a14a472f40839be200fc6dd804100f501fe01f8dbb00821a54764807b950a3942024cdf11caa004472b803f1b7601046698035099a01243cd4037807e36ec6f880111cae39541d68041006e394c1d28d510866334c3ac80430d9e012634a86971d9218240558ba4806f39540198e19047231e46a8803719a612641bd8741085900de0088e5700820ff403f4033806606240088e57007e36ec02080d91ca6010c01b804901060d541bf837319a6395406e807b0c0a10ea041c03f1b7602c402480d90106395404c870b0eb1020e02480370022395c01983af0312023c20e80f71be23b2403080830929026601b80330312004472b8099150210ea041c0dd0b39012601b80111cae03647298033075e062404780db1cb100de056803f1b76036472980430022395c02080491be2020c669809b013e107472a8759006d027e6698e53006600fc6dd80411cb212c41fb8365115e104c455409b807e36ec06c8e530086004472b8033075e01041aa807b0c02181c34786110d9e39541b98e5909622ad2041c0831c9a026c725825f0ab6397a04dc0831c9a00fc6dd817504863542041c2591ca1012606c8e53007e36ec0198be30092334c0808d5101c600fc6dd80f90022395c1d7804106aa0dd40418e5480933b2430380ad01b2394c020809e80770da41b0819d1cb100ce0088e57007e36ec72d80331cb200ec1d68e550092026c66980350bfe18047a484290205026e0088e5700760eb472a8375007e36ec07180b0809339641f28cd31e0a0494729403b8066396402483e519a6046c01d40498286397c72881870066396472d80111cae023c01f8dbb04720124669803501ba051c130809b002501260a18e5f1ca2396c01f8dbb047205240b880a304c2004c0cf804882e3396c0328e5500c2138a0a4c0e1070d028e72d81431cbe0f2c72881870022395c047803f1b7608e47f985f502023544048804702de028c7068233033e02e413582791c99051e02f81468287050c01d41479e3e17fa0a1c14318f2394a0a1ce5104ca061c0198e590022395c04780db807e36ec06d8cd302ea0a9a08dc35501c5036e02f836501ba3c7c01c40d9807e36ec63c80b08067396c1de8033097a08e41ed40b182ea354204cc0d901ba16746a84033883239540088e57007e36ec1aa841b0f3600cc6f8403b82023542019cecb17c5004611c80110eba3542008c0110cd2026401d8e530022010466980d70066106472d80f71d92181c04fcfd51cb900ce669803b1ca6004401f8dbb008239543ac80330c021a3c7a486cf01620db45d282c881072dbc31386970d9d00ee04f80118022354411c875c802300fc6dd8547007e36ec272801119a6010472c803b1caa0d7c2a686070c22180c2f886010d1e0e0c0a18e5b007e36ec23d839b1ca60fdc1818b3f068e113c19283b50a2e020a01dc3830022050c72d803b1466383201dc03f02e636ea008c3c11caa004472c803f1b76010411c8081009a394c4e6853e8023395472c803f1b7601041aa80db1ca639741fb80111be200ec72d861b0d2a18440b9844f1c1a01cc6ce403b89823afa008ce55060600fc6dd83f700ca00ec0448041047203e40a38e5b0336052459f8347016213cc5d2811b0022004c30f86270516392c2f8861d03720c9418a844e82930fdc01d86910be20ea419141478a8a3b2c30d414399a6035c72b803f1b76334c01a804104720ee40a183db06aa01ec300868f18ae3964729861b078239520a1c3b919a6050c2578e59007e36ec01a80411ca60d941fb83f482870c2c1ce4037806e01ea07bc03f1b76010420e80f6813f0de41e083b9013e0e4470c413d811200fc6dd8041047203e40c98a9b04a61ccc2a3410397c637c204fce55077208e4081813d19a60dfc38c83db1cb6027c153413d8206395401f8dbb00de04f4300868f02ea354438a8c7908f6394c3ac8148827b037401f8dbb006a395402083fd00f5040e01f80491b75036e185804d06f62f1204fc3b9095e08e40808e190992065c3998253013e0654728409f9cb2022404b809f01b639340028e5f1ca2176c0d18c571ca5027e1d980651eee027c7ba84650c360e6c7294101807e08b207bc79d1be1026e01f8dbb0336067c70c804982de383201fc09b007e03dc3dc80491be203fc04d8e53055e39643738cd306ca04f207bc0491be2026c72982af1cb200fc25780410c0e18443dc86e719a60d94228809b009237c401f87b901fe2b240b24049808201240808e0d028603dc363818081ef08e402481031caa0dd407b81ed1aa1050e04d8e53055e3964092c3631cb9012604d8e53055e396411c804906aa0d940a34049809238341578e59007e12bc02082390d4e189c764861d0c0e11341f98125027b01040a140498092026c157825709c20482024c2af1cb2040c72a809b1ca600fc2578041047238640248cd30072181c308844d07e60482024c0490da900e601c85fe820700fc081809b0f71040e0818e57047207b46a8809b1ca60abc72c8357008201fc09241038472) (ReplayFast.packedGroup 6 0x8941ec83d3029602ac24484c30242376a055c58d17522c0416f80a7030602ac05cc079143902ae05580ad80f2290a055c8b7071a20844a240a98f6a23ba012c0b10241000604287f90dba00f417780ab004a275c1e98015038a002404280ad017a0004413844b0a9d000601e80a903aa071421b85b70dda3bdc05c8000817b0214058c489114502b6055802513ae0f4c01e81d50012087c0568833144902b60e285b70ea61bb477b893111ed00960558009043e0092000c1c5015a000414f81b4804b134401287a5007a0f4c67140ab87a600540e28225007a163405884d10f4a00946b2811d015502c61e9803d012e284c00a808505de02c4186803d01520714112858d0fb63c24383816b0dd216c42c484e70a4201ac4b140b99252045c47b40b1807a0bbc3cb40ab8f2e339204fc8d914e6110451640259b4213aa00ac3d3112e3c1427740118522234a004c4a100120054012848d016207143f28085093e00442ae86ef07a600f4784835309460f6405c82710b1a12ec5808d2f044219fc05384bd015633bc04f8a6b03d6257204fc09f0a6e249a04fc72d087e027c093847c81571d544f0809f1ad50096596801512b5004624f84a309a216b406985530022157200ac49f0b1a12ec055400999ea2cb41e980b7012a08c40488015004a0794004882d100621743c887a10ec902c605885410aba005401280bd0cf62ed205ecb2d0942005401280bd0cf600f205ec85910d2150c42e40b18fca3fda056c66d0dda3bdc14f88f681570b7c07240a3938a2624637893a810b028c17885d707a60f441ec80850b1a08840d782f3160215740558727017209c435940ab81a21c1c15e81c119fe23443694085810a13244fd4085810a0bcc0514085815600f404240ab85e2028e2c6811f07a2131c072408587a606c40428bb5013a06bc2c686dd01460f4426084c7160201d40338dc90df6041457680ab11261164316863500f23802055ce711c86083c67940a387a606c404280a304e20412051cbb50dba22540d780f2813f027c6b3835f18f5027e1ae836918ed026e63388c48133163461f409783861c12041c6a112a607644d1407f80ee2efa015c1db005501ee163828080cf16347684063862610aa024c1f305a501063d28bb5084e0164358403394fa01044f9894f02a20a445098033126e1fe446481a5130a012453f85a70b562bb4033404980e63154336404194fa01cc0198937058a010c53f80410cd9011e53d85351491010e13f82df0fbe21142d586330ff2066c0bc82ca80831bb44c28ef716963faa019c53714f500ae43c81d9111d0016015813500820014167834b076d00ae02080050b620d2c15d400580820014150802b012602540438091012e009c6b18cf11cd239fc70980d704b61acc019855b1be63a140c580fd076100ce01580410b32010c0028095004e39a412d8cf10122358c06b80931c26025c73f806301921acc2ad8033045214bc20e84290e763a047418449031d010e04b8027012a2154359855b0a5d01060158355008213c41a683a70086024c04a8091012e009c6b18cf11cd239fc73d8e1301ae3a241d68f751cf206345b640438b1a0104268803703821ef401580751aca129c3d24041806e07043884037805613bc2758bb50662010c01b8747106204cc0e64037808613ac5da84ef005600dc29682ad0b8100de0208037019200f45da809d09d615f42c1802b0b1a148c02380c3018a21742ac85430375011e5da84eb0b0615f42c68523008613bc19885770b0a203c38e4043805613ac26a8bb503fa1d1c06482c2808300f4064803714da14d4560403789d613542778329176a00f401580c909f60e7440f852d006e0b8406380950122009c42e880315ee20b44678713071a0cac735403789d616141eb8037068900fe29681cb007e0104682820f1c91010610a8211199d00fe73b8ce9042638f201dc2df04a100ae7db80c90b1a13bc2758bb506e20cc41be85830afa15dc015871d1c221eac1618eb901da34ca015cfb7004600aa01bc8890e4d00d601180290afd00ce3fa8874805713bc275833101aa02dc38e4011817a09ac2864005800a00ac008836f1ca500460028355006e00443018180802300fc6dd80331cb20fdc01b8cd30022395c1828005006a0d5472e82131c5e08e42f88323074a21246a84033800a0dcc0154005806e334c0028e5309be00cc72d8037005600ec07b8ec90c0e060201dc0051ca600fc6dd80411cb227341fb88aa80670014729803719a600ac01f8dbb008210642108e59081e0fdc1b288aa800b00dc669802b0022395c01f8dbb047239741dd80051be21f3c6a880d700660da472c84191cb60ebc09e84e4806700fc6dd803719a601042a686011e9201ea002c02b1d4e3974013803719a600cc70c81990076010c00286b2808735242688020806f19a4782802b06ea00cc70c8011007e36ec01b8df11d7e038c37e8d51184a139201bc03f1b76396472983f70022395c182804300560dd40198e19047239741b180e31aa20e9419186891e9215143a08e5a805700ac0198e19006e132426084c71cb6011c0088e57007e36ec6ce89b70dfa38342338108808f00cc70c8037098213246704037806638640158199047206ca015c049006e37c40088e571caa01fc3cd80830c3e403c1c984650056))) (q (q (ReplayFast.packedGroup 6 0xfb42d8804b00221eea026c045005e0f842c7804d03ea012c2e687ba809b011401a847f0672014c238404585be00bc0038797006a16c41f0858f008a10443c385cf15e612e4060801b0da233ec0528167129e2e42022c007006a17ec017804d0a320112026c5b10b1e0c3c579404585be0f842e78225082201340404007806a00bc2d882df07c2163c00380450032006c0278dcb0ba2316c26d8509008a006416f804f0ba2001c2d880608097098c41c404580b600bc0228af3006a0f842c7807d0096136c27e88388097001c017804515e6016c16f858f09b2012c311407d800e16c402282df00c30f842c7804b0861016e0178045000e0b7c2d8858f017a012e20285d8808b001c16f808100960a84171839904ee0114030805b06023f5c1cb82470d0a03f430f85eb036e06e41bb8efb0709016e2e5805b0b9616c41f082550869016e763800e809700d42d883e1080e10c41848338800f001c02b80368077012c0734007826a0b7c01d80070fce0064027894f1b9500ee24384e108361b042da4035805e16c416f858f01862bcc26a84d301a200d4127807d02660ab4158805b009e372c01d8011090e1b7a02dc02f01862bcc01a82df049e01f4099805b09a60ac427c80d1055a04d426a85b10f0e00446e580a103661fe203ec02f07c2030c04c8af3006a0b7c26a85b100fa0afa01ac02f01862bcc273803509a60f8404c80db0f0e02e43e3849a817316c408380b905fd036e01a802f01862bcc16f86db0d0610145d44035805e030c57983e1013216c416f858f0a360cb422a845f006a1dac06d86db1a6e1e0c0cd821b05f5036e3b5851b005e030c57984d507c202642d882df00fa004407340c3801e172c60d4037806e0472060c4db0df2012e00c81d0805f1fe401784f90b0a1cbc13f80c0805f0a5414987c7005e012c085879680970b7c1498291009622142d081e90149030614982910b0216c416f83e10b1e13fc4428b9080971f1c2c082df052a0a442c2805b09da1a3406882f5110a012a040c0e311c2020205bc3270ff900c61bc85b1026600c201bc037026616c4018866b006f2dc42c68133052a16c41c488470d060f0400787ec80630dbc4234009806a00dc00480db01ea03a401880b701de169c2d585c90b1a15742a084eb0b0600fa05bc5c900b23c243ed805b066d00c62d585c90b1a0b7c01d8ba903c2365c27382e9052200c2004c6330b4e00240fd8ae50c41002601a8037016e036c07a80ef0b5617242c680c1108a0afc211841b02663b8c277872d09a60f9c4e680088183161477140b78b4e13ec01a84a9136a0d4a025c5a10499008e01384630872008a01bc0b709f60f6c01ac6370f8e2c7401b40058b6216341a6804b0b32134466a80350186001425382a9055a030424b842d0b4e3f1a07bc20713ed03b60ee81d9125903960d58446812337a465e813b1b45008e04980911c2a35ac01181731bb5008e74080231bea0ab436d8202804702446b580951cda024c70a802305421a1430f8f7f01ca376c7438cef04ba2a241728e4681cb024c70a809102e635aa06dc4fb05c205fa06cc0730b71035e18d80d280db071429a806d02ca0364450406d8b9a14d429980d71dee07144198165117e1c840ea81e1002a19b442585df05361bac45d889b050a3a64036894b1182150c2ee8de1091a1b0445e40d9802a07546ab40d78b26071460f40d583ba0a7c0c281590ccd034e45a8535115100d600b803480730d9401c40c389b21f2205ec3eb10d902e633f810c81630aa445c40af86aa1f82025c04b197502b60898c68801b172c00683a0815701cc33640a98f5e059a053c1ad07ae1f1c30b88390bda005c1df827f05be1fe40af81530ef1027e0e2866c80f706f429a897a80932234064807b05be0124064896d00f203244b6809f1336147c2a5847912c1027e064870f058206f4295853300822662042c52b008d01ee47e8537037901c64f38535140901ae49881d50079019e627835b189100960e2809c802b1b3444340018b1a000408f86fd05be0f446e44001965a0002004c06b0bd100060008085001202c2000c08500120f4c00080ab015204841638067013e0054139802507b21634257807b034e04fc0538a2d00e20d846ec8d7f083a3742053c0ad071a02e2038c3af00be023c5298aa1132a28b40b48a7309260e2c03882990d760a2c146407b858e04846d58da9173e0b7c053807b0d5e0bf42338bcf015d027e04f8857029630946d584671b05019e00082c7024202ac054808f002a0f4c00480851902325c0d381a9075e019c64a8141013e30942338c7e80cf04841638c8b04e60f642c684c300ce2c0436f80a703063234644807b190e097411b87630cb902ae0b08001002a002404280ab016204841638c92815705840008009010a02ac0588121058e369a055c00907a600040128161013602142c68145027e052c0558a2d12ea02c40908a271baa182c2618b0113bd02ae1b080b1024237546e6841d1af5026e4778535118900960428161004a389c00a8d0107b200043fc80a71ad2026c0a2814b1bae0e3c7484025802a00240558085000202a405e8025193102f6661811102de17f46128cb4815700040548015001202140558111028a17f47158c251c12044c35540ab810a02ac6d68009004902ae00080a9002a) (ReplayFast.packedGroup 6 0x112451a4071811201cc2de843701b216543368071155e1124476407187c20f341a680b500e204d43f780c508c212b2044c0730b7a19b415c408780020aca042c7f9032e02060798838802f16a416d8853082e218c40c84ab02ce2fdc00b4007800e2b5a03ec0070c3101d60038f7680e307dc287406b85b61c1c168406385d60c74166405b952e14cc55040538aae09ec2ae404f80020f4c010404d9522212c5384045838a16e43768ef71fbe27f429a89e4802302a44a74005800a2a9402680c9145d00164cb8011128e001429d8a98800b01345178045038a013c53a8873008a07142ef89d1009a28bc636829f086e194437b85b90b2a043c0028a9e808b00440ec8946802307140228a99002229d44258052809f0464425829f02623e2a008c04d002228ba022c1dd008a177c53a800313a101360c8804d154a149c02785bd0dda3bdc02d806303aa24c44cb4063809a00f4552405b809a2a9401e804d154a013c0ea88db132e016c54f8595022630e202dc9d109a201345528527009e16f43768ef7007a07544cb8fdf1402016c62d8a7480b701345528527009e157c4cb404d86aa265c031805b0a962744143867d0f4a0c6422b804d14e9018e54c805b008a14ac53a405b80b6236c03c8a9f0a3e0d544148063054211e2031c54b13a1018608b84b2809f075c552843f088a29d4549804f051214ec001894680b72a6402285fb14e9014e0008a92809f000454c404d91b624846984045932e01140648a2f063e149406a811711b501164cb8119154a0a244118073026216e413e86ec8087010c11d823f17e5010e5db8237177500c6163807303f100be1de88de802f3c8c0b38017006100b60008008800f001c016802f038a01140218c330f590116003802d051214cc05588610b4e0112021c007005a02ac039802f10a2169c026402f8086000401680070b66013c32b87fb1c4600bc24888b2809f0f5c04383448087000401680070cae1fec2d380430fe23a544214043800e164c021404d8b7216543fd4045966e1fea021c3e3000d00be003809f005b1bb4017802d008609b452f40438c72010c299808b011206f444c88108087022c04487851132202a016c6ed000e010c01682888087213429a87f6805b010c3398533005a14ec4a7875f0f5e091425a404382ca001a017c02f0002029c0038043008a025c01e4045800e0714047808d1cd5010e3a68154806f284c1208037104900be37685f90c72022c0478089005e013400080710eda013c16f80430fba1adc3e18de30089013e3a785370fa1013600086ed0ce62e8c03d8639011602240bd81ab0029012e00080a6808b22643df402f8ce6022c046802f0ece0a3c3b6402f8ce62e8c77b800700d61e52016c1bd17461f42003c007165a0112003c007009600b439f8007009600b4415878f009a00bc40b404d822e10f4237402f8096001c016882b0f1e02242c7804d10ce00bc0be84b70f6e08bc3eb404d8116023c02986b6805b19f4026804f005a115c392402d809e00b4047808b00b611b435b848d0cfa115c2d1856d1035016e04580538d7218fc056404f8cfa10dc237804f022a0052027c67d086e0464237404d81121e04395854b02fa1e8a025c0071082207433e843708ae01240238731022e11ba003c863008a012c00382db1bc60054392867d086e022c0448119113218ec35283ff08ba035c38f404b8a9619f421b808b0112012c026845d035604540bb863b0cc61a9443283fb0ace0a743b9831b0ee90136045808900922e5c3d3404b8cfa012c2a5867d08ae02243bd817d0f3d012e22b8046805b19f422b877a800f022c0478089011a001c024884300e220ec5d186770cf2191431e8531113202143fd40078096297c13f82df1072001c6a18019005a054c3fc404b809609fc41c85ed02c2092c6a186d70a01012e2a58089009614dc0de87b102fa1ce2025c54b01121d143a4817d0e190116400853510b500ee2d38aaa806f221458740358f1a0922017c59f00060b0c01740318d860a8c16a402f85be16a41f0858f062222c413f815d15fd0046008800308ed00b67dc82508023115433e400f9552088c473400784fe11d2001c3e10b6200bc01a8003000e1154007857d0ce21032007c0030b1e00bc01a8007001e16c41f08770801f1b943fe85cf00aa2bcc1a4845507c21f9c05a40078b1e0f842d8802f006a000c00385fb001e14640f98224801f0ad437c4007800600d42d882df07c2163c00381c7001e00b400b84f918a600440b5827f09fe1fe44428b44805b0f842c78007006a16c435f8002801f0f84003802f0b1e012a003c003006a16c41f0857d0b9e001c0078403006e3794208400f80060f842e78035001e37946ca8410801f000c1f085cf000e00d4018802d0afa17342d882df0a2a02cc6a187cd049a10441b5800e80630f840188ba7006f172c2be85b1017e088403a8403055a04b2018c5cf0afa16c41f08411174e37942014007869e0d445d34003800e00c422a83e10006102c6aa80368007001c0188455006a00bc2d882df07c2163c2e78489090e1024579803b00060a5c02284db017a2b34031404588aa0f8405a8acd079900c622a8035005e16c416f83e10b1e351405b87fd0556173c1978031049e0c5c0604007805e0f842c78007008a013420887870b9e)) (q (ReplayFast.packedGroup 6 0xba011c007033e00a42b7856b004e14442e9858d0ae617542c5857100721504168805715de2b640128059000e123400c85d515aa092401140598f5e0bb416c4057805215bc2b580270a2200642c58057182630845ed802589ee009202bc027041208545f6403980321572013c0190aba002c1eb80070ae609c40138095039200bc5584027800e09c42a0848d0032175404582490072009c06582fa80732f44011c58d0b1601dc00b8022805300e457e8029011d00e600c855d00723084109820d177615945ed40398032157410a803880530064005855d04e20dbc1b987ff07ae001c1e383c9160d008e37780828017002c01180288017002c010802906d2015a014c00b005201d456540298042002c21b812900522bac0408afc8053002c21b858d0ad6163c2b8805d086200a4563400b80162bd402f802100fe16342c7800b08d6006456f8ad504222bf2005c0190b1a163c011805900be30640058c4480bf1064003405980420d9c003802308323172011c02100ce008c00c8c13041e01645e3402380420d8400c8c21041e01645e8400b86122ff40114007800e16342c783350015008e10a820f17a1002e0038065001600841b3835b0032008c2ae8c4f007308241078bed0aca2f42011c0191841002e00c8c0f042a3122003c06f00ca0064005803900320de41b983d307ae0d545f08023181e304c605830307660d0c7ba800701ba3af45ce4007832a017c00c8b6d000e2fcc1568aba8047017c06f807d076608546248c3b0d9e065412c802280fb0854627400b8ad615c4215856b0ae210bc00c8065001600e660e821518c5002e032803907a60f5c0058ebd1759002e03280190aba0f5c0138215173a002c04c8bda80730dbc00c8039170608546074039803200e460c821518b900e6258814b0072181c307808c80cb15ac2b88065085e01945f083730032157457e807d0a0e023e04c8ad880fb2bf42c6858b0a31019657c801915be162c2c7807515ea107457780650766026c231835507ae0f3c1bc855d15fa2bac01386cf0d2e2b9c12c819500fa0384568819901e604ac13881c5011e2b6204dc58d0b1e0f4c010833500ff01fc57e407580322b7c2ea858b0b1e017456380ff1a6a2b24561825115aa08fc40980af009d001e00c8195000e01d412c8bda811b0624402408b803216342ea81c1011902061b1836715e9010e00c8043162e2c3411a8b1280af174c2ea80210102022c02b805d039d026600c820d04162b7a047c4f70139023627f81e6811716342c7836f0d3d016602c858d0b1e0ad419e406f8032175417b406780de01fc033408186d20d94624407f80fe0b9c577407f86b20d84575407180e60b0a011c69700f90066038857300fe15ac15b82f5010204d400c85d30ade162c2c7874b0a220d4420e84290996008c063408180fe01c400c85731a7d01fe03881ef054209d42c6858b0b1e01fc17a82ad010230ec5d68b73030e022c04d8015025e007c7aa86f30c86193c10b821903ba201442588ca8117174c2ea813f02722bf439b81ce810301c403f82ad05ea16342c58073013609fc0f38077172a2d7409f813915aa1cdc597407f80e230ac039827f0b1a162c0f3807e80e3163413f81e70b1601c46158bbf038a01da038c58b058501562c6858f05f214ec427402b80ee2cba00cc0190b1a09fc0f3858b0ab60acc04e807717662f4427a8bd48053015c34f401984fe015457482690b1a163c0ff81fb003200a4091807115aa2b8c01582ad05ea2b2c3e08ad080e309fc040807300e1020613f858d0b1601dc04d8bbf165e051409d82f5055a2d62038c58d18562f4415682f50bfa00aa02ac15b037d00862a7804b0041014e39e81bc808310fc4414017802e012c020403b838a06f401d865311e9005e00b804185661fe4159805305be19941708080803713142ef400d8a960324006804b002e19f426b804100aa033c00d4055801a00047514041801a19f402584d7002e129400dc00107b6229c6b8400d8192152c33e804b00361bd4000804100e2115c2e285bf0b1a003418680550dbd01c63748351082a2e9c04c4055886a367402a40418cfa03242a584570082012c00b855d077e000436885588037006c7848dfb1bd9015624588911782120a028c01f10e100ee0de8537120100b603884d105220b5c2e6858d00760fc200bc051011a1bd4045802d001217242c685a9002e05341a283d705061bc402c852c80a313bc58e805101760d12028c4ef163a3b8c2bb808f0fb61c74028858d0b060154370808d0116000406383d70d2611a2047c6810b8502362d48f050b9216342778ee30b061952045c7610b4e207a01fc4eb000213a40b140098b520234199800107c2002400b814d0b4e0d14141855d0a8203bc2e4858d011600fa046c5c90b1a16a41f0808d0a0613ba02ac05501150236000808d0aaa005c004814d068a0f5c34983e10822273422b8001002e00240a6834505060b0c57d408d810e2fac3808b39029a13ec2f1880681171724638408991ee1b643bf40878aae1c0a038c1e103a500ee0f1803c803f01cc2de866d003e00ec03883d30f9501c60018087003d00ee36e801f80e616f406c8595003e169c01d844901b2165403985bd0b6603ec47480030a6e21ea01dc03b0a6a296200fc0730b7a19b4038801f01a6) (ReplayFast.packedGroup 6 0x80c90002000c0908009001a20e4003827f002a00642f48b19001e0004001800904fe001c0908015107200642f48017000a3984739820919f10026000800d00260024008800b003603b2008c0010012079c00181210cfa007400b80110cd2320a00ec1e70006048400e40098002079c00181210cfa007c01186c90676002400ecdb7163214ec3bb40098002008400e800302420b0400b8009042a17dc6d84023800604846d980171c89008600181211906005c666401f8002007416080130cfa10dc356875100150066000801d0582107a00ac00104fe007400382c1078605b2005c0130006002a009c001001a00540648013003219f400f80030a9604dc0108987066a25f400d8cf88043000400a80c90026000c002806319f10066000867d08b601ec00a80c9086e000c00c800d163206ac5fc80010d8a18ac00a867d019210dc009814e803f000433e845b01921c6c00080150cfa116c03d80030242032400f85fd000a06ac00b8c8100220242002c0010192000c002401f800e000200ec5c50001002607b8008802f000400c800d16310016000800d0669000e2fd80030bf6012c002400f80c6044c007401380f20082008c3670041003e26e80688013320c1068dae800f19a433e400180020014025859a800b00044ad40038b360006001800509a200040048cb9043a1662002c017000a0004001804b000e003c29b89ed191e14f415289c0801f0714007895d122a0a9448d400f80a21bcc320800f0a6a233449a400f923a133c4844007800e0cfc4974007867e1472002c0030096000c01e809700d5000600280030002012c00f86ed1dee00f40ea80371fbe1dfa002c003009623da000c00100070acc00b8003003a1fa2001c01d000e000c0088a83003a2aa40e2826d000a123c0074011800e007400183f300a5000e003804f003a071400881bd03be000c5414007800e05940ea80170045001e00381c50cda1bb477b801d0b9a0b741e2816503aa312c14f81191495001e00e80070a6a295a003c011004a009c00285cb07d216c416f827f0ff2001c4428012804f0714247822300d9009600882d71426253c11380848047071400e8c4b040a355c42f8a08803b0a2400e828902ca14cc23981d500e6007c3768023064214cc6288513022e230a011c53307aa06f200ec00309ba0aca00dc31b0041001e00380348027001c5c8400b83ba1092004c0110012002c008804b038a002400b8021000201044eb85b70de6190400981bd0a6e2cf401d40138082071400b89d70b6e310437986410dda3bdc0e280170146006c009849d131d006e4e38537121d004e37986410dda3bdc0e2801703e220d42b48c6f0756158a004c0110cea1bd400484d1038a00fc11283de8013004433a8009007a025c0e281d513ae000403580f1011100460088289038a05940ea85df10de274a008c2891895001601380110026008c00d801f0dda3bdc00b80050b2605940ea829b008a0a1416d8a1303861f6c06640118026009400e894f0046006c0b284b5032e00040084025804a012c4c8853912f1007600e807b0026008c00d801f0dda012c546827d000600ca00ec01d004f06f429985371322012c47d401d895e0074012c0230036005c0028593098a011200ec0130b62008c00d801f0dda18e4148894f05b61f540a88c25057e02c46308003005a0134299801c8047152c009401b804a016a00cc5250041004e00c801300460a244e581c50035004e011801300b5008e0118013004b012c1004023803205940ea804b07de244429e89bc8033004c4ca82891322012c47d853d12f1004e33e845b0192008433e843708ae006402489c9008e0a1c14c831f0025006633e84570192008421b80230032260c08481ab001a264418f80790d5100660648021003219f2011c67d08ae03240108437002a231c44e828705320c7c00688d4803310dc08480e50c523bdc03087a91385004e0068a8c80171e945da804b19c9001e01c80070016055c013400b8026001c1bf800b00ba317400c8023183208445e6402380ba002e2c78121003217540118251001616342c5802a804710cc00340138016001c00c858d0baa162c2c781f301c6094416380230055002e0038013001600941bf8c5c804b01bc2c580708017001c69c800a8027004c0038877086e001c2b585711e55004e003800b02ae03ac2a080190baa12340cd8013049200945f784c100a9009600c85d5000e002c0ab80eb0336004c124858f004a00a42f980428053005c4408443128100960148007001600943d98b46804b001c012800a8053001c005815701d6066c009848d005e00a4012c4bf06fe0092017c54100ba2fba014c0190baa09242c7801700ba30645e68c01046a22044a08117120d009e00c85d505f5002e0e280270016123400b85410dde163c31840278ba6175401181c5039d002e003856b0ae2002c1bf8f2a8047163c090400b8016008a012c58b0b1e118a011c58f0042010400385610b1a162c2c7846318ba00c45a3400b800e174c33484ca800f15cc011800b0ad6009c00385d30b1615c4012848104ce106c15f82c300dd009600c85d5000e3f4c005801907ae009c2c68345162214b2011c0070046024c00583d707a600bc04383f88047008c049800b000e00642ae83d704de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28301 : (runProg 6 (evenMask 217) (s28301,get4 s28301 0) p28301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h54 h64 h76 h78 h84 h90 h95 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s28301 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4547 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5565,Z969,Z969⟩,⟨Z2171,Z6478,Z2171,Z2171⟩,⟨Z3351,Z7299,Z3351,Z3351⟩⟩,⟨⟨(R Z190 u84 84),(R Z4783 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 Z1224 120),Z5774,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2346,Z6733,Z2346,Z2346⟩,⟨Z3610,(R (R Z7764 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z418 65),(R Z5203 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z6028,Z1659,Z1659⟩,⟨Z2655,(R Z6872 u116 116),Z2655,Z2655⟩,Z3881⟩,⟨⟨Z705,(R (R Z5372 u90 90) u102 102),Z705,Z705⟩,⟨(R Z1868 u116 116),Z6252,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2960 121),(R Z7051 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4630,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5666,Z1046,Z1046⟩,⟨(R u107 Z2226 107),(R Z6526 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3425,(R Z7442 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z285,(R (R Z4815 u76 76) u102 102),Z285,Z285⟩,⟨Z1341,(R Z5833 u117 117),Z1341,Z1341⟩,⟨(R u107 Z2433 107),(R Z6754 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3707⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z5248,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1729,Z6080,Z1729,Z1729⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z5406 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6316 u95 95),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z3046 121),(R Z7073 u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4667,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,Z5701,Z1103,Z1103⟩,⟨Z2257,Z6602,Z2257,Z2257⟩,⟨Z3469,(R (R Z7529 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4854 u76 76) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1427 96),(R Z5871 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u104 Z2489 104),Z6789,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3757⟩,⟨⟨Z553,Z5276,Z553,Z553⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨Z2825,(R Z6937 u95 95),Z2825,Z2825⟩,(R Z4046 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5460 u102 102) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z6364 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7114,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4719 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5741 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,Z6700,Z2285,Z2285⟩,⟨Z3564,(R Z7610 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4885 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,Z5988,Z1566,Z1566⟩,⟨Z2576,(R Z6829 u28 28),Z2576,Z2576⟩,Z3825⟩,⟨⟨Z641,(R Z5320 u90 90),Z641,Z641⟩,⟨Z1828,Z6184,Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z6990 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z897,Z5531,Z897,Z897⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6416 u95 95),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7179 u95 95),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4472 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),(R Z5573 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2180,Z6492,Z2180,Z2180⟩,⟨Z3359,(R Z7305 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4789 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5785 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),Z6737,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3632,Z7799,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z427 65),Z5208,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),Z6040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6885,Z2659,Z2659⟩,Z3886⟩,⟨⟨(R u7 Z714 7),(R Z5377 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1876,Z6268,Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z7056,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5671,Z1054,Z1054⟩,⟨(R u107 Z2233 107),(R Z6556 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3433,(R Z7484 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4838 u76 76) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1369,(R Z5839 u117 117),Z1369,Z1369⟩,⟨(R u107 Z2444 107),(R Z6762 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3715⟩,⟨⟨Z493,(R Z5258 u102 102),Z493,Z493⟩,⟨Z1741,Z6104,Z1741,Z1741⟩,⟨(R u54 Z2722 54),Z6918,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u14 Z769 14),(R (R Z5413 u90 90) u117 117),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u54 Z1943 54),Z6336,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7078,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4677 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u118 118),(R Z5710 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2261,(R Z6622 u116 116),Z2261,Z2261⟩,⟨Z3501,(R Z7566 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z328 71),(R Z4861 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z5960,Z1461,Z1461⟩,⟨(R u104 Z2498 104),(R Z6796 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3763⟩,⟨⟨Z561,Z5292,Z561,Z561⟩,⟨(R Z1790 u43 43),Z6156,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2842,Z6942,Z2842,Z2842⟩,Z4195⟩,⟨⟨(R u65 Z849 65),Z5481,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2022 71),Z6376,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7145,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4397⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4732,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5748 u102 102) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6712 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,(R (R Z7650 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4894 u76 76) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1577 u32 32),(R Z5996 u95 95),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6838,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3854⟩,⟨⟨(R Z649 u78 78),(R (R Z5352 u90 90) u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1838,(R Z6200 u95 95),Z1838,Z1838⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7025 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4256 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5536 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6436,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7194,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4575 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R Z5582 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2187,Z6504,Z2187,Z2187⟩,⟨Z3384,(R (R Z7353 u28 28) u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4794 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5819 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2415,Z6741,Z2415,Z2415⟩,⟨Z3644,(R Z7838 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z440,Z5214,Z440,Z440⟩,⟨(R u65 Z1698 65),Z6052,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6889,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5391 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1888,(R Z6288 u116 116),Z1888,Z1888⟩,⟨Z3018,Z7061,Z3018,Z3018⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z35,Z4646,Z35,Z35⟩,⟨(R Z1075 u117 117),Z5688,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u107 Z2239 107),(R Z6572 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3443,(R Z7499 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z315 7),(R Z4843 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1377,(R Z5849 u117 117),Z1377,Z1377⟩,⟨Z2461,Z6772,Z2461,Z2461⟩,Z3732⟩,⟨⟨(R Z519 u43 43),(R (R Z5264 u102 102) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1754,Z6116,Z1754,Z1754⟩,⟨(R Z2745 u61 61),(R Z6923 u95 95),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u96 Z804 96),Z5424,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1993 7),Z6348,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7084,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),(R Z5716 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2267 u43 43),(R Z6648 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3519,(R (R Z7588 u28 28) u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z332 71),(R Z4866 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1495 u95 95),Z5970,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩,⟨⟨Z599,Z5301,Z599,Z599⟩,⟨(R u107 Z1808 107),(R Z6164 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2857 120),(R Z6961 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4200⟩,⟨⟨(R u65 Z856 65),Z5487,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6394 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3199 126),Z7155,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z156,(R Z4772 u76 76),Z156,Z156⟩,⟨(R u71 Z1174 71),(R Z5764 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2325,Z6716,Z2325,Z2325⟩,⟨Z3589,(R Z7696 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4900 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1644 96),Z6004,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2613,(R (R Z6846 u28 28) u116 116),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u14 Z654 14),(R Z5358 u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1848,Z6224,Z1848,Z1848⟩,⟨(R u121 Z2952 121),Z7040,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z5541 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z2128 121),Z6448,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4584,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5658 u102 102),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u107 Z2220 107),Z6518,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3390,(R Z7413 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z247,(R Z4799 u76 76),Z247,Z247⟩,⟨(R u121 Z1280 121),Z5827,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2427 u43 43),(R Z6746 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3654⟩,⟨⟨(R u14 Z459 14),Z5227,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨(R u20 Z2670 20),Z6893,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z3994 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5397 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1897,Z6300,Z1897,Z1897⟩,⟨(R u57 Z3029 57),Z7068,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4658 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1080 54),(R Z5694 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2253,(R Z6592 u95 95),Z2253,Z2253⟩,⟨Z3452,Z7518,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z319 71),(R Z4848 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1390 u95 95),Z5856,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6782,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3741⟩,⟨⟨Z547,Z5271,Z547,Z547⟩,⟨(R Z1761 u102 102),Z6128,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6928,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5443 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6356,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7096,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4704,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5733 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2273 107),(R Z6668 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z336 7),(R Z4881 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1499 u95 95),Z5978,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3817⟩,⟨⟨(R u14 Z609 14),Z5306,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1821,Z6174,Z1821,Z1821⟩,⟨(R Z2877 u117 117),Z6976,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4224⟩,⟨⟨(R u20 Z875 20),(R Z5505 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6404,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7167,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4416⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4778 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5769,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2334,Z6727,Z2334,Z2334⟩,⟨Z3595,(R (R (R Z7739 u28 28) u95 95) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z389 1),(R Z5198 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6018,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2632,(R Z6861 u116 116),Z2632,Z2632⟩,Z3866⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z5365 u90 90) u102 102),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u104 Z1855 104),Z6236,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2956 121),(R Z7044 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4274 u90 90)⟩,⟨⟨(R Z964 u84 84),Z5560,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6460 u95 95),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3331,Z7294,Z3331,Z3331⟩,(R Z4534 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4548 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),Z5566,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2173,Z6480,Z2173,Z2173⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4785 u76 76) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5775 u117 117),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2347,Z6734,Z2347,Z2347⟩,⟨Z3611,(R (R Z7766 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5204 u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z6030,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R Z6879 u116 116),Z2656,Z2656⟩,Z3882⟩,⟨⟨(R u7 Z707 7),(R Z5374 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z6256 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z7053,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5667,Z1047,Z1047⟩,⟨(R u107 Z2228 107),(R Z6528 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3427,(R Z7454 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R Z294 u78 78),(R Z4818 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1358,(R Z5834 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2434 107),Z6756,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3708⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5253,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1734,Z6092,Z1734,Z1734⟩,⟨(R u20 Z2681 20),(R Z6899 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z754 u95 95),(R Z5407 u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1923 u117 117),Z6320,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7074,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5703 u117 117),Z1105,Z1105⟩,⟨Z2258,Z6608,Z2258,Z2258⟩,⟨Z3471,(R Z7530 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5954,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2491 104),(R Z6791 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3759⟩,⟨⟨Z555,Z5287,Z555,Z555⟩,⟨(R Z1787 u43 43),Z6144,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2836,Z6938,Z2836,Z2836⟩,(R Z4048 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5465,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z6368 u95 95),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7124,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4720 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5742 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2294 u76 76),(R Z6702 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3566,(R Z7628 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z361 71),(R Z4887 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1568,(R Z5990 u28 28),Z1568,Z1568⟩,⟨(R u54 Z2579 54),Z6831,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3830⟩,⟨⟨Z644,(R Z5321 u90 90),Z644,Z644⟩,⟨Z1832,Z6188,Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4245⟩,⟨⟨Z909,(R Z5532 u102 102),Z909,Z909⟩,⟨(R u121 Z2115 121),Z6420,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3258 u128 128),Z7181,(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),(R Z5577 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2183,(R Z6498 u95 95),Z2183,Z2183⟩,⟨Z3372,Z7313,Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4791 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),Z5788,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6738 u28 28),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3633,(R Z7801 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z430 65),Z5210,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z6044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z6886,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5378 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1877,Z6272,Z1877,Z1877⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4643,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),Z5682,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 Z2236 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3434,(R Z7486 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z304 7),(R Z4839 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1370,(R Z5843 u117 117),Z1370,Z1370⟩,⟨(R u107 Z2446 107),Z6764,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3725⟩,⟨⟨Z514,(R Z5261 u102 102),Z514,Z514⟩,⟨Z1746,Z6108,Z1746,Z1746⟩,⟨(R u54 Z2723 54),Z6919,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u14 Z771 14),(R (R Z5414 u90 90) u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1977,Z6340,Z1977,Z1977⟩,⟨(R u121 Z3057 121),Z7079,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4678 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u118 118),(R Z5711 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2262,Z6632,Z2262,Z2262⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z329 71),(R Z4862 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5962,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2503 u128 128),Z6799,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3764⟩,⟨⟨Z564,(R Z5294 u117 117),Z564,Z564⟩,⟨(R Z1791 u43 43),Z6158,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2848 u56 56),Z6953,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4196⟩,⟨⟨(R u65 Z851 65),Z5482,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),Z6380,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7150 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4768 u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5749 u102 102) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6713,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,(R Z7676 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z365 71),(R Z4896 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1578 u32 32),Z5998,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6839 u28 28) u95 95),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3858⟩,⟨⟨(R Z650 u78 78),(R Z5353 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1839 u40 40),Z6208,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2949 121),(R Z7032 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4258 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5537 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6440,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,Z7195,Z3319,Z3319⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4576 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R Z5583 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2188,Z6506,Z2188,Z2188⟩,⟨Z3385,(R (R Z7360 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5822,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2423 u43 43),Z6742,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,(R Z7849 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u14 Z452 14),Z5216,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u65 Z1700 65),Z6054,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6890,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5393 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z7062,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4313⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5691,Z1076,Z1076⟩,⟨(R u107 Z2240 107),(R Z6576 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3445,Z7500,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z316 7),(R Z4844 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,Z5852,Z1381,Z1381⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6775,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u107 Z535 107),(R Z5266 u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1758,Z6120,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6924,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5426,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u7 Z1995 7),Z6350,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7087,Z3071,Z3071⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4695 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5730 u102 102),Z1129,Z1129⟩,⟨(R u107 Z2269 107),Z6652,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z333 71),(R Z4867 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1496 u95 95),Z5972,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨(R u14 Z603 14),Z5302,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1814,Z6166,Z1814,Z1814⟩,⟨(R u120 Z2858 120),Z6964,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4208⟩,⟨⟨Z859,(R Z5495 u117 117),Z859,Z859⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6396 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3205 126),(R Z7156 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4773 u76 76) u102 102),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1177 u95 95),Z5766,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2326,Z6718,Z2326,Z2326⟩,⟨Z3591,(R Z7710 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4903 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u96 Z1646 96),Z6008,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2619,(R Z6847 u28 28),Z2619,Z2619⟩,Z3862⟩,⟨⟨(R u14 Z657 14),(R (R Z5359 u90 90) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u104 Z1849 104),(R Z6226 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2953 121),Z7041,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4267 u90 90)⟩,⟨⟨Z943,Z5544,Z943,Z943⟩,⟨Z2136,Z6450,Z2136,Z2136⟩,⟨Z3325,(R (R Z7255 u28 28) u116 116),Z3325,Z3325⟩,(R Z4526 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4587,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5659 u102 102) u117 117),Z1023,Z1023⟩,⟨(R u107 Z2222 107),Z6520,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3413,Z7416,Z3413,Z3413⟩⟩,⟨⟨Z259,(R (R Z4802 u76 76) u102 102),Z259,Z259⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5828 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2428 107),Z6748,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3656⟩,⟨⟨Z464,(R Z5231 u117 117),Z464,Z464⟩,⟨Z1723,(R Z6068 u95 95),Z1723,Z1723⟩,⟨Z2674,Z6894,Z2674,Z2674⟩,(R Z3996 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5398 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1919 u102 102),Z6304,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3031 57),Z7069,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z5696,Z1082,Z1082⟩,⟨Z2254,(R (R Z6594 u95 95) u116 116),Z2254,Z2254⟩,⟨Z3454,(R Z7520 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4849 u76 76) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z5858 u117 117),Z1391,Z1391⟩,⟨(R u104 Z2482 104),(R Z6783 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3753⟩,⟨⟨Z548,Z5272,Z548,Z548⟩,⟨Z1762,(R Z6132 u28 28),Z1762,Z1762⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6932,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5450 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6358,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7097 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4376⟩⟩,⟨⟨⟨Z87,(R Z4715 u117 117),Z87,Z87⟩,⟨(R u7 Z1141 7),(R (R Z5734 u102 102) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2274 107),Z6672,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z337 7),(R Z4882 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5980,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2556 u117 117),Z6817,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3820⟩,⟨⟨Z615,(R Z5308 u117 117),Z615,Z615⟩,⟨Z1822,Z6176,Z1822,Z1822⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6978,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4228⟩,⟨⟨(R u20 Z877 20),Z5524,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6406,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3231,(R Z7168 u116 116),Z3231,Z3231⟩,Z4418⟩⟩,⟨⟨⟨Z163,(R Z4779 u76 76),Z163,Z163⟩,⟨(R u120 Z1212 120),(R Z5770 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,(R Z6729 u116 116),Z2336,Z2336⟩,⟨Z3596,(R (R Z7752 u28 28) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z392 1),(R Z5200 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6020,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2635,Z6862,Z2635,Z2635⟩,Z3868⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z5366 u90 90) u102 102),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u104 Z1857 104),Z6240,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2957 121),Z7047,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z966 u84 84),Z5561,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6464,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩,(R Z4535 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4562,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z5568 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2175,Z6484,Z2175,Z2175⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4787 u76 76) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,Z5777,Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z6735,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,(R (R Z7768 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z422 65),(R Z5206 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z6032,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R Z6883 u116 116),Z2657,Z2657⟩,Z3883⟩,⟨⟨(R u7 Z710 7),(R Z5375 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1873,(R Z6260 u95 95),Z1873,Z1873⟩,⟨(R u121 Z2962 121),Z7054,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4633 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R Z5668 u117 117),Z1049,Z1049⟩,⟨(R u107 Z2230 107),Z6532,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3428,(R Z7466 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4820 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1363 u28 28),Z5837,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2438 107),Z6757,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3710⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5254 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1736,(R Z6096 u116 116),Z1736,Z1736⟩,⟨(R u20 Z2682 20),Z6900,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4011 u76 76)⟩,⟨⟨Z758,(R (R Z5408 u90 90) u117 117),Z758,Z758⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z7075,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5704 u117 117),Z1108,Z1108⟩,⟨Z2259,Z6614,Z2259,Z2259⟩,⟨Z3472,(R Z7544 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4857 u76 76) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,Z5956,Z1447,Z1447⟩,⟨Z2493,Z6793,Z2493,Z2493⟩,Z3760⟩,⟨⟨Z557,Z5290,Z557,Z557⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨Z2837,Z6939,Z2837,Z2837⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5468,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),Z6372,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u128 128),(R Z7126 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4730,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5743 u102 102) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R Z6704 u116 116),Z2295,Z2295⟩,⟨Z3568,(R Z7632 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z362 71),(R Z4888 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1569,(R Z5992 u28 28),Z1569,Z1569⟩,⟨(R Z2584 u58 58),Z6832,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3833⟩,⟨⟨(R Z646 u78 78),(R (R Z5323 u90 90) u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1833,Z6192,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z7014 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5534 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6424,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7184,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),Z5579,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2185,(R Z6500 u95 95),Z2185,Z2185⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4792 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1245 57),Z5817,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z6739 u95 95),Z2401,Z2401⟩,⟨Z3641,(R Z7813 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z431 65),(R Z5211 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),Z6046,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6887,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5380 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z6280,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7059 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),Z5685,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u107 Z2237 107),(R (R Z6564 u28 28) u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3437,Z7490,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z305 7),(R Z4841 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,Z5845,Z1375,Z1375⟩,⟨Z2451,(R Z6769 u28 28),Z2451,Z2451⟩,Z3727⟩,⟨⟨(R Z515 u43 43),(R Z5262 u102 102),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1752,Z6112,Z1752,Z1752⟩,⟨(R u54 Z2729 54),Z6920,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z783 u32 32),Z5419,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1990 7),(R Z6342 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7080 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4679 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),(R (R Z5713 u102 102) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2264 u43 43),Z6644,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z330 71),(R Z4863 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5964,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6804 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R Z567 u28 28),Z5296,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u107 Z1799 107),Z6160,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2850 u56 56),Z6955,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4197⟩,⟨⟨(R u65 Z853 65),Z5483,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2061 104),Z6386,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7152,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4769 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5752 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6714,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3575,(R Z7683 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z366 71),(R Z4897 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1579,Z6000,Z1579,Z1579⟩,⟨(R Z2611 u118 118),(R Z6841 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3859⟩,⟨⟨Z651,(R Z5356 u90 90),Z651,Z651⟩,⟨(R Z1844 u40 40),Z6212,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2950 121),Z7037,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4259 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5538 u102 102) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6442 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7198,Z3321,Z3321⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),Z5586,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u107 Z2217 107),Z6508,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3386,(R Z7393 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4797 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5824 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2425,Z6744,Z2425,Z2425⟩,Z3647⟩,⟨⟨(R u14 Z453 14),(R Z5218 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1701 65),Z6056,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5395 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,Z6294,Z1894,Z1894⟩,⟨(R u57 Z3020 57),Z7064,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4315⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4650,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z5692,Z1077,Z1077⟩,⟨(R u107 Z2241 107),(R Z6580 u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3446,Z7508,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4845 u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1388 u95 95),(R Z5853 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6777 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u107 Z538 107),(R Z5267 u102 102),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1759 u102 102),Z6124,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6925,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4030 u76 76)⟩,⟨⟨Z811,(R Z5427 u117 117),Z811,Z811⟩,⟨(R u7 Z1996 7),Z6352,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3079,Z7091,Z3079,Z3079⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4696 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5731 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2270 107),Z6660,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3522,(R Z7590 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z334,(R Z4877 u76 76),Z334,Z334⟩,⟨(R Z1497 u95 95),Z5974,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨(R u14 Z605 14),(R Z5303 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1818,Z6168,Z1818,Z1818⟩,⟨(R u120 Z2859 120),(R Z6969 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4212 u102 102)⟩,⟨⟨Z864,(R Z5499 u117 117),Z864,Z864⟩,⟨(R u104 Z2074 104),Z6398,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3206 126),Z7159,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4414⟩⟩,⟨⟨⟨Z159,(R Z4774 u76 76),Z159,Z159⟩,⟨Z1182,Z5767,Z1182,Z1182⟩,⟨Z2328,Z6720,Z2328,Z2328⟩,⟨Z3593,(R Z7728 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5193 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u96 Z1649 96),Z6014,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2620,Z6856,Z2620,Z2620⟩,Z3863⟩,⟨⟨(R u14 Z663 14),(R Z5361 u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u104 Z1851 104),(R Z6228 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2954 121),Z7042,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z958,Z5545,Z958,Z958⟩,⟨Z2140,Z6452,Z2140,Z2140⟩,⟨Z3326,(R Z7288 u116 116),Z3326,Z3326⟩,(R Z4530 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4623,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5661 u102 102),Z1032,Z1032⟩,⟨(R u107 Z2224 107),Z6522,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3422,Z7419,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z267 14),(R Z4805 u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5830,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6749,Z2429,Z2429⟩,Z3663⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z5234,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1724,Z6072,Z1724,Z1724⟩,⟨(R u20 Z2675 20),Z6895,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5399 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6306,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3033 57),Z7070,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4660 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u54 Z1086 54),(R Z5698 u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2255,(R (R Z6596 u95 95) u116 116),Z2255,Z2255⟩,⟨Z3456,Z7521,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4851 u76 76) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1392 u95 95),(R Z5859 u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u104 Z2485 104),Z6785,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3754⟩,⟨⟨Z550,(R Z5273 u117 117),Z550,Z550⟩,⟨(R Z1763 u102 102),(R Z6134 u95 95),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6933,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5456 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6360,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7103,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4382⟩⟩,⟨⟨⟨Z88,(R Z4716 u117 117),Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z5738 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2276 107),(R Z6694 u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3550,(R (R Z7595 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z339 7),(R Z4883 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),Z5984,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,(R Z6819 u28 28),Z2560,Z2560⟩,Z3823⟩,⟨⟨Z625,(R Z5309 u117 117),Z625,Z625⟩,⟨Z1826,Z6178,Z1826,Z1826⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6980 u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,Z4230⟩,⟨⟨(R u20 Z879 20),Z5527,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7170 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4419⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4780 u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5772,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2342,Z6731,Z2342,Z2342⟩,⟨Z3608,(R Z7753 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z398 1),(R Z5201 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6022 u116 116),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2651,Z6865,Z2651,Z2651⟩,Z3875⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5367 u90 90) u102 102),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1859,Z6244,Z1859,Z1859⟩,⟨(R u121 Z2958 121),Z7049,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4276 u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5562 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6468,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R Z7297 u28 28),Z3339,Z3339⟩,(R (R Z4540 u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z974 20),Z5572,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2177,(R Z6488 u116 116),Z2177,Z2177⟩,⟨Z3355,Z7303,Z3355,Z3355⟩⟩,⟨⟨Z194,(R (R (R Z4788 u76 76) u90 90) u102 102),Z194,Z194⟩,⟨(R u57 Z1239 57),Z5781,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),Z6736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3620,(R (R Z7792 u95 95) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z424 65),(R Z5207 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z6036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6884,Z2658,Z2658⟩,Z3885⟩,⟨⟨(R u7 Z713 7),(R Z5376 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1874,Z6264,Z1874,Z1874⟩,⟨(R u121 Z2963 121),Z7055,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4636 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,Z5670,Z1051,Z1051⟩,⟨(R u107 Z2232 107),(R (R Z6536 u28 28) u95 95),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3430,(R Z7477 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4822 u76 76) u117 117),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1364 u28 28),Z5838,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2439 107),Z6760,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3713⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z5257,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1740,Z6100,Z1740,Z1740⟩,⟨(R u20 Z2686 20),(R Z6915 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u14 Z759 14),(R Z5410 u90 90),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u54 Z1934 54),Z6328,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3055 121),Z7076,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5707,Z1114,Z1114⟩,⟨Z2260,Z6620,Z2260,Z2260⟩,⟨Z3491,(R Z7562 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z327 71),(R Z4860 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1459,Z5958,Z1459,Z1459⟩,⟨(R u104 Z2495 104),Z6795,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3762⟩,⟨⟨Z559,Z5291,Z559,Z559⟩,⟨(R Z1789 u43 43),Z6154,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2839,Z6940,Z2839,Z2839⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5469 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),Z6374,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7141 u95 95),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4731,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5745 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z6708,Z2310,Z2310⟩,⟨Z3569,Z7639,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4890 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u32 32),(R Z5994 u95 95),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2596,(R Z6837 u116 116),Z2596,Z2596⟩,Z3835⟩,⟨⟨(R Z647 u78 78),(R (R Z5336 u90 90) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1834,(R Z6196 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7020 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4255 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5535 u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7192 u28 28),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),Z5580,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2186,Z6502,Z2186,Z2186⟩,⟨Z3382,Z7346,Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4793 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5818,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z6740,Z2404,Z2404⟩,⟨Z3642,(R Z7828 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z436,Z5212,Z436,Z436⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6888,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5381 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,Z6284,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7060,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),Z5686,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u107 Z2238 107),(R Z6568 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3439,(R Z7491 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z306 7),(R Z4842 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,Z5846,Z1376,Z1376⟩,⟨Z2454,(R Z6770 u95 95),Z2454,Z2454⟩,Z3729⟩,⟨⟨(R Z518 u43 43),(R Z5263 u102 102),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1753,Z6114,Z1753,Z1753⟩,⟨Z2735,(R Z6922 u28 28),Z2735,Z2735⟩,(R Z4022 u76 76)⟩,⟨⟨(R u96 Z794 96),Z5423,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u7 Z1992 7),(R Z6344 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7082,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R Z5715 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2266 u43 43),(R Z6646 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3512,(R Z7586 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4864 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1490,Z5968,Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6805,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R Z572 u28 28),(R Z5299 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u107 Z1805 107),(R Z6162 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2856 120),Z6960,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4199⟩,⟨⟨(R u65 Z854 65),(R Z5484 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6392,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3198 126),Z7154,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4770 u76 76),Z141,Z141⟩,⟨(R u71 Z1171 71),Z5762,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6715,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R (R Z7695 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4899 u76 76) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u96 Z1643 96),Z6002,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6844 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3860⟩,⟨⟨(R u14 Z653 14),(R Z5357 u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u104 Z1845 104),Z6220,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2951 121),Z7038,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4260 u90 90)⟩,⟨⟨Z917,(R Z5540 u102 102),Z917,Z917⟩,⟨(R u121 Z2126 121),(R Z6444 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R Z7200 u116 116),Z3322,Z3322⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5657 u102 102),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u107 Z2219 107),Z6512,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3388,Z7412,Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4798 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),Z5826,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2426 u43 43),Z6745,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3651⟩,⟨⟨Z456,(R Z5224 u102 102),Z456,Z456⟩,⟨(R u65 Z1704 65),Z6058,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z6892 u95 95),Z2668,Z2668⟩,(R Z3992 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5396 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1895,Z6296,Z1895,Z1895⟩,⟨(R u57 Z3022 57),(R Z7066 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z5693,Z1079,Z1079⟩,⟨Z2242,(R Z6588 u95 95),Z2242,Z2242⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z318 71),(R Z4847 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1389 u95 95),Z5855,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6780,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R Z540 u76 76),Z5270,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1760 u102 102),Z6126,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6926,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨(R u1 Z814 1),Z5430,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),Z6354,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7093 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4702,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5732 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2271 107),Z6664,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4879 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1498,Z5976,Z1498,Z1498⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨(R u14 Z606 14),Z5305,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1820,Z6172,Z1820,Z1820⟩,⟨(R u120 Z2860 120),(R Z6972 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4216⟩,⟨⟨(R u20 Z866 20),Z5502,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6400,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3209 126),(R Z7161 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4415⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4777 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1194 20),Z5768,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2330,Z6724,Z2330,Z2330⟩,⟨Z3594,(R Z7732 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z387,(R (R Z5197 u90 90) u102 102),Z387,Z387⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6016,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2623,Z6859,Z2623,Z2623⟩,Z3864⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R (R Z5363 u90 90) u102 102),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1853,Z6232,Z1853,Z1853⟩,⟨(R u121 Z2955 121),(R Z7043 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4272 u90 90) u102 102)⟩,⟨⟨Z961,(R Z5547 u117 117),Z961,Z961⟩,⟨Z2151,(R Z6456 u28 28),Z2151,Z2151⟩,⟨Z3328,Z7293,Z3328,Z3328⟩,(R Z4531 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5665,Z1044,Z1044⟩,⟨(R u107 Z2225 107),Z6524,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3424,(R Z7421 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z270,(R (R Z4809 u76 76) u117 117),Z270,Z270⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5831,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2432 107),Z6751,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3665⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5247 u102 102),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1726,Z6076,Z1726,Z1726⟩,⟨(R u20 Z2676 20),Z6897,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R (R Z4007 u76 76) u102 102)⟩,⟨⟨(R u71 Z746 71),(R (R Z5404 u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6308,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z3045 121),(R Z7072 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5700,Z1088,Z1088⟩,⟨Z2256,(R Z6600 u95 95),Z2256,Z2256⟩,⟨Z3458,(R Z7527 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4853 u76 76) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1393 u95 95),(R Z5864 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2487,Z6786,Z2487,Z2487⟩,Z3756⟩,⟨⟨Z551,Z5275,Z551,Z551⟩,⟨(R Z1764 u102 102),(R Z6136 u95 95),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u54 Z2795 54) u56 56),Z6934,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z5458 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6362 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3107,(R Z7105 u116 116),Z3107,Z3107⟩,Z4383⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4718 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5739 u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2279,(R Z6696 u116 116),Z2279,Z2279⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z340 7),(R Z4884 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5986,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u54 Z2573 54),Z6822,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3824⟩,⟨⟨Z637,(R (R Z5316 u90 90) u102 102),Z637,Z637⟩,⟨Z1827,Z6180,Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z6988,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4239 u117 117)⟩,⟨⟨Z889,Z5530,Z889,Z889⟩,⟨(R u57 Z2089 57),(R Z6412 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7178 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4420⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4782 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5773,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2344,Z6732,Z2344,Z2344⟩,⟨Z3609,(R (R Z7757 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z415 65),(R Z5202 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6024 u116 116),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2652,(R Z6867 u116 116),Z2652,Z2652⟩,Z3880⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R Z5369 u90 90) u102 102) u117 117),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u104 Z1862 104),Z6248,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2959 121),Z7050,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4282 u90 90)⟩,⟨⟨(R Z968 u84 84),Z5564,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6472,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3341,(R Z7298 u95 95),Z3341,Z3341⟩,(R Z4546 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28301 ok28301)
