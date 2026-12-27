import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s40599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138794) (lf 1071975469576552484) (lf 90117)) (node (lf 88859811120685952419553286) (lf 1080963976596946998) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707800064226900869260) (lf 1080990366889279590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 16846274592) (lf 2056437) (lf 2056437))) (node (node (lf 106507) (lf 112159514902604) (lf 106507) (lf 106507)) (node (lf 11216124826914795094032) (lf 126455380754472) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 8486466160781729382484) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 1103492971191943216) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 737320) (lf 14026940557) (lf 14026940557)) (node (lf 4228309039) (lf 1116992774689718326) (lf 4228309039) (lf 4228309039)) (node (lf 1558297154224275482) (lf 1130488177992351752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244351) (lf 138004682965080) (lf 3244351) (lf 3244351))) (node (node (lf 120956816408716) (lf 125358553464916) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736550504384708614) (lf 954868686333313078) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 195719848296484) (lf 1130514567077117972) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441003) (lf 7674638245168773726220) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597573) (lf 136349911810059) (lf 8191291208715307974694) (lf 1597573)) (node (lf 1342097980609806346) (lf 123158188490848) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972619) (lf 1026938375670366294) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 1130517866685792292) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 117654858416139) (lf 95118293049477) (lf 95118293049477)) (node (lf 450611) (lf 112163071557672) (lf 450611) (lf 450611)) (node (lf 52232775721031) (lf 1080980466318524500) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 134704134553680) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 15436447846) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 126456723505254) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 1103490769484300296) (lf 6510338079) (lf 6510338079)) (node (lf 3195211) (lf 7305649318299359805448) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 16107044954) (lf 14966579355) (lf 14966579355)) (node (lf 14564253833) (lf 9150548930943806783542) (lf 14564253833) (lf 14564253833)) (node (lf 131407143526599) (lf 1130507970141470742) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408249) (lf 7305658332095684329492) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 112161729380363) (lf 8191327243009885143088) (lf 4630585349)) (node (lf 130303739125901) (lf 1080980469271363668) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 1117018064799334500) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 1130512369261789222) (lf 16577781975) (lf 16577781975))) (node (node (lf 385055) (lf 123152416636939) (lf 385055) (lf 385055)) (node (lf 11437512780695877238806) (lf 963886874261880872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 1080981565830152278) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 1103490773510832196) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856606773254) (lf 13691732044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1080980470345105492) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 137998104789004) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 130854232850440) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 11544002600) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 123158188736608) (lf 58829979639883) (lf 58829979639883)) (node (lf 199018785882154) (lf 1130496975293464602) (lf 199018785882154) (lf 199018785882154)) (node (lf 1277963) (lf 7969876227838769135638) (lf 1277963) (lf 1277963)))) (node (node (node (lf 7231862348606289805445) (lf 102266796335158) (lf 7969885260326791331908) (lf 7231862348606289805445)) (node (lf 4228243495) (lf 1035953269090599012) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 963882477557563468) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 1103490771766001706) (lf 1941725) (lf 1941725))) (node (node (lf 1695903) (lf 14228357204) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 1035951066443415592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486510676) (lf 1026943867457142880) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3195179) (lf 134706147934278) (lf 3195179) (lf 3195179))) (node (node (lf 1270064574955216906) (lf 15436611686) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 125908377182403) (lf 123156845903968) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 138004682342412) (lf 6778806307) (lf 6778806307)) (node (lf 3440993) (lf 7010429357724455305228) (lf 3440993) (lf 3440993))) (node (node (lf 94569074278532) (lf 112161730035788) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1008923976758198358) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 24696987728) (lf 134701985955872) (lf 24696987728) (lf 24696987728)) (node (lf 13690830859) (lf 7305658340891777351716) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 155655) (lf 16644104312) (lf 7969786164642314584102) (lf 155655)) (node (lf 819750800901554310) (lf 117660227698774) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1026932878112227404) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 963886877818667092) (lf 1155211) (lf 1155211)) (node (lf 132503030849709) (lf 100061598367784) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 1080980466318393428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 1103500667773452336) (lf 3260681) (lf 3260681))) (node (node (lf 936845489248239752) (lf 868392) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691405487) (lf 12483657818) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 1130493675550572552) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7453115184498247565320) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (node (lf 14430101703) (lf 8265060179407863906358) (lf 14430101703) (lf 14430101703)) (node (lf 9003074083391570215076) (lf 1103503964429336596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375473) (lf 936849886958714892) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597575) (lf 100059182333963) (lf 7969903260431649685546) (lf 1597575)) (node (lf 102815948431523) (lf 131954281513072) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 125357211287642) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 134706147655716) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 9060565082) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 123158187999272) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 1080981565830021206) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 16443621560) (lf 3195157) (lf 3195157))) (node (node (lf 5704425477) (lf 12483739702) (lf 5704425477) (lf 5704425477)) (node (lf 12953567408) (lf 954875282731991116) (lf 12953567408) (lf 12953567408)) (node (lf 6376054863) (lf 1103496267042521096) (lf 6376054863) (lf 6376054863)) (node (lf 3457357) (lf 7969741112153366380552) (lf 3457357) (lf 3457357))) (node (node (lf 999903581552459926) (lf 15033253984) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027366537) (lf 8412724203990356328502) (lf 14027366537) (lf 14027366537)) (node (lf 16175128805) (lf 1130514567211335702) (lf 16175128805) (lf 16175128805)) (node (lf 3506553) (lf 6125057705276382412822) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 11543830618) (lf 909834889216999492) (lf 4630683653)) (node (lf 130303739076749) (lf 117658214023254) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 131954281152618) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161176) (lf 1130517866820010022) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 1117015860944044043) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 116555346772008) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 123152416637018) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244321) (lf 1130517868833275972) (lf 3244321) (lf 3244321))) (node (node (lf 100615985488019) (lf 15033909344) (lf 100615985488019) (lf 100615985488019)) (node (lf 8338874188302428700867) (lf 1026938374328189014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 1103478675124649996) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227993) (lf 8191291192222633558024) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 112160655638568) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 131954281758832) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 1130507970409906202) (lf 16175177901) (lf 16175177901)) (node (lf 1409159) (lf 1071978767171960854) (lf 1409159) (lf 1409159)))) (node (node (node (lf 319495) (lf 100061598367751) (lf 1071967775276744774) (lf 319495)) (node (lf 16040468655) (lf 1080990364876013670) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 112157300310092) (lf 5704933395) (lf 5704933395)) (node (lf 210014640521278) (lf 1130517867088445482) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1140957193) (lf 15302099044) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 1035953265466703912) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043093) (lf 8855473106447699329120) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178801) (lf 1103500669518282826) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 116561923440716) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369674949) (lf 1117018063457157220) (lf 15369674949) (lf 15369674949)) (node (lf 7181459491) (lf 137998641659924) (lf 7181459491) (lf 7181459491)) (node (lf 3375461) (lf 7674512144379207122956) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 123156846313568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 1117010367815286870) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194289) (lf 134702925594656) (lf 16175194289) (lf 16175194289)) (node (lf 14362402902) (lf 7453250307880231714852) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 286739) (lf 12483526795) (lf 909828290939273254) (lf 286739)) (node (lf 8486322024707295297670) (lf 126456320720998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 116561118183508) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1103486373316771876) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 116557293109332) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 12886425640) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 1008922871877861460) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 138004682637360) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 1523884) (lf 1812127763) (lf 1812127763)) (node (lf 105015911309487) (lf 12483657834) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 1130496974085505032) (lf 14832803997) (lf 14832803997)) (node (lf 3260741) (lf 6124985639985762959368) (lf 3260741) (lf 3260741))) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 8265096208204882935862) (lf 14027382981) (lf 14027382981)) (node (lf 1612353544697692198) (lf 137998775877654) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3482023) (lf 8191327223218675843084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 116553870016523) (lf 891813893100847152) (lf 1335443)) (node (lf 837765199746654346) (lf 1035940074951065676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192781) (lf 136352327729242) (lf 62128917192781) (lf 62128917192781)) (node (lf 974935) (lf 1103478676869480486) (lf 974935) (lf 974935))) (node (node (lf 139275) (lf 136347495645195) (lf 139275) (lf 139275)) (node (lf 417829) (lf 136352327729192) (lf 417829) (lf 417829)) (node (lf 119311441748167) (lf 1008923971389489238) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 1103490773108179006) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 117659958689846) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033730115) (lf 1080976072298594380) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 1103503963624030216) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244369) (lf 828759097586614280) (lf 3244369) (lf 3244369))) (node (node (lf 1297089471455674384) (lf 15301689444) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1777873) (lf 9150593966940080570422) (lf 1777873) (lf 1777873)) (node (lf 1974503) (lf 1103503964563554326) (lf 1974503) (lf 1974503)) (node (lf 3359103) (lf 828753600967917590) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 123156845821963) (lf 130855172767814) (lf 11074084997)) (node (lf 1062944631225090188) (lf 126454307012698) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 8412670172889455689804) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130745) (lf 134706147672102) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695889) (lf 131948912394247) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 1008923970718318632) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 1080989262411497562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309861) (lf 134706147917892) (lf 3309861) (lf 3309861))) (node (node (lf 963857191810515078) (lf 16107651184) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042086981) (lf 123156845822042) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095064) (lf 1130507969470382092) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391835) (lf 5534689831825006821388) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 123155772080168) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 1035940076964331596) (lf 112163810721930) (lf 112163810721930)) (node (lf 1080994217999302828) (lf 1130517866014703642) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 12214255627) (lf 101166210138144) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1368199) (lf 12483387482) (lf 1071978770661621834) (lf 1368199)) (node (lf 12819226791) (lf 12483657768) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 8855446073854818779212) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 134706147704874) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 16644276344) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276715) (lf 105565331488822) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 1080990361923174502) (lf 15101272277) (lf 15101272277)) (node (lf 3326257) (lf 1103500669920936016) (lf 3326257) (lf 3326257))) (node (node (lf 837756402579759242) (lf 125358016593996) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117111747289221) (lf 136350985551978) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1130496974890811412) (lf 15504007363) (lf 15504007363)) (node (lf 3506533) (lf 8191029985643268849676) (lf 3506533) (lf 3506533))) (node (node (lf 30239724216359) (lf 131952939335792) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 131953878499418) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919390896) (lf 138001997414432) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 15033171979) (lf 7674638258362913259556) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 1106053) (lf 123155772080135) (lf 130854233096230) (lf 1106053)) (node (lf 26940786647049) (lf 112163072213068) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 116561118314580) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 1130512369127571492) (lf 1859763) (lf 1859763))) (node (node (lf 1207006482650996746) (lf 117656804606038) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1080961229026328720) (lf 125356808634408) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9002984002601856041108) (lf 8855464092651374805076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 134703463465030) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 14362706006) (lf 14161191059) (lf 14161191059)) (node (lf 864796144299327646) (lf 117660630483030) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690034775) (lf 138001058430984) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227975) (lf 6493929528659879837704) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 15033172058) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 8855392018564662329398) (lf 14564335815) (lf 14564335815)) (node (lf 16577847527) (lf 1130496975025029142) (lf 16577847527) (lf 16577847527)) (node (lf 3424627) (lf 6493992585651732906004) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 136347495235595) (lf 130854233178160) (lf 1089541)) (node (lf 97318390292621) (lf 116558702264404) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 1117015865776078944) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986667575) (lf 1103486373450989606) (lf 7986667575) (lf 7986667575))) (node (node (lf 385035) (lf 1035951066443415559) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1026938369899003990) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326231) (lf 1130517868430622782) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 126456051843126) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 1008922876307046484) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 1103463281961631756) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391829) (lf 891813890416492552) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (node (lf 972891882010476680) (lf 112163072458828) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040049) (lf 137999044313114) (lf 2040049) (lf 2040049)) (node (lf 3473791) (lf 936849887629803542) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221601413) (lf 11543592971) (lf 130855843856464) (lf 13221601413)) (node (lf 3288719399) (lf 1026943870812586080) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 9150539935839179931724) (lf 15101206673) (lf 15101206673)) (node (lf 2056429) (lf 134702523826218) (lf 2056429) (lf 2056429))) (node (node (lf 1302663) (lf 1409180) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 123151745499176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 131948912394330) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 1130517868967493702) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 14362869846) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 131952938975322) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 1130517865075179532) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 6124985642184786214924) (lf 3277151) (lf 3277151))) (node (node (lf 6778298373) (lf 131951865233448) (lf 6778298373) (lf 6778298373)) (node (lf 44535388921869) (lf 116560715661396) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436039342) (lf 137999715434528) (lf 131957436039342) (lf 131957436039342)) (node (lf 1572871) (lf 972888576092618784) (lf 1572871) (lf 1572871)))) (node (node (node (lf 1188959098322862084) (lf 116561118134279) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450033) (lf 117659287601192) (lf 1450033) (lf 1450033)) (node (lf 963886882651390098) (lf 1035940071595622476) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260675) (lf 1130507971886301232) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 1572904) (lf 5436088337) (lf 5436088337)) (node (lf 1126004372998078618) (lf 1008906383632629814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867454570708) (lf 1130484879457419272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522869) (lf 138004682899536) (lf 3522869) (lf 3522869))) (node (node (lf 121506572230805) (lf 136353133035596) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 102266795933750) (lf 1630279) (lf 1630279)) (node (lf 195719848542276) (lf 1130507970007253012) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 8191102043237306908684) (lf 3424615) (lf 3424615))) (node (node (lf 56628540203047) (lf 1008906382558887990) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323533) (lf 1117015865373425760) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 134704670638112) (lf 811059) (lf 811059)) (node (lf 15436144742) (lf 972878685588357156) (lf 15436144742) (lf 15436144742)))))) (node (node (node (node (node (lf 155653) (lf 16107233392) (lf 828755801064947750) (lf 155653)) (node (lf 88859811120685952352403462) (lf 12886425756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 131953878499434) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 221195) (lf 1026932871938015243) (lf 221195) (lf 221195)) (node (lf 1369155862660497424) (lf 131952938975272) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 9150548947436481200212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 1130514568956166192) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 15033172008) (lf 11879456905) (lf 11879456905)) (node (lf 4228309023) (lf 12886425772) (lf 4228309023) (lf 4228309023)) (node (lf 1558297154224209946) (lf 134699301470216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277119) (lf 134706148130910) (lf 3277119) (lf 3277119))) (node (node (lf 990878240020267148) (lf 126458065109076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854511622) (lf 105565330817078) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789605) (lf 1103496267847827476) (lf 15369789605) (lf 15369789605)) (node (lf 3457387) (lf 8191147079233580695564) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138823) (lf 11543052295) (lf 8191327237512327004198) (lf 1138823)) (node (lf 1342130966160039946) (lf 125357211746404) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16040714443) (lf 1035945574925123670) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1103500666968145956) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 1117010364661170262) (lf 112710479093893) (lf 112710479093893)) (node (lf 417827) (lf 116561118134312) (lf 417827) (lf 417827)) (node (lf 52232775720983) (lf 1117009263874359380) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 134704671424600) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 1409130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 12886311018) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376087639) (lf 1130512367248523272) (lf 6376087639) (lf 6376087639)) (node (lf 3342667) (lf 7969732104954111623176) (lf 3342667) (lf 3342667))) (node (node (lf 12819095703) (lf 16643981402) (lf 12819095703) (lf 12819095703)) (node (lf 1630345) (lf 1008906378532306998) (lf 1630345) (lf 1630345)) (node (lf 135805726941383) (lf 1103489670912180246) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424633) (lf 7674593213570546450452) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 116559775956999) (lf 1071978768916791344) (lf 1409392645)) (node (lf 97318390243469) (lf 117658213892182) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595533) (lf 126456722964582) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 1103492970520854566) (lf 16577781943) (lf 16577781943))) (node (node (lf 647199) (lf 1080987064931844192) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 116554273030184) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1117010363385987158) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326235) (lf 1130512371275055172) (lf 3326235) (lf 3326235))) (node (node (lf 10256777031044682629126) (lf 14228602964) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 1117009267364134996) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 1103473177566429196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424599) (lf 8191237149027105013768) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 100066027552808) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 125357211992164) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 1130500273828397082) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1278091) (lf 8191237156723686408214) (lf 1278091) (lf 1278091)))) (node (node (node (lf 1105927) (lf 105565330522123) (lf 8191246189211708604484) (lf 1105927)) (node (lf 11879702699) (lf 1080989265364385892) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 9150548943038434689100) (lf 5839167571) (lf 5839167571)) (node (lf 137455329968348) (lf 1130512369530224682) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1695919) (lf 14362574934) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 123152416636968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297302) (lf 8855464099248444571744) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3244331) (lf 138004682817606) (lf 3244331) (lf 3244331))) (node (node (lf 10404368998033136959498) (lf 1572970) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14295867589) (lf 1080987067414872160) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 1103464382010146836) (lf 7181492323) (lf 7181492323)) (node (lf 3473761) (lf 7231790286609372577804) (lf 3473761) (lf 3473761))) (node (node (lf 125355869642914) (lf 116559776546900) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1026938375267713110) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 24696987696) (lf 138000520839200) (lf 24696987696) (lf 24696987696)) (node (lf 14228185172) (lf 7969741127546529169444) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 155659) (lf 10469310471) (lf 855785095410728998) (lf 155659)) (node (lf 1035923583015338118) (lf 12483526746) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 112163071803468) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1008922871206674439) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 1008906378532012072) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307530389) (lf 1117009263874228308) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 1103503966308384816) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 16107044904) (lf 1204243) (lf 1204243)) (node (lf 106115691405471) (lf 123157785968736) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 1103473177297993736) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 7674476113383164837896) (lf 3178821) (lf 3178821))) (node (node (lf 2214846487) (lf 14362034262) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 8412634131997808754742) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 134706147524628) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 8191246158425383026700) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 12885229575) (lf 8191264189316566958122) (lf 1204363)) (node (lf 102816082649251) (lf 136352328024184) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 126456722931802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 138004682539044) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 7114276875) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 125357211287592) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1117010363385856086) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 16846274744) (lf 3227925) (lf 3227925))) (node (node (lf 1243039678052057092) (lf 12886392886) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953518256) (lf 112161729495116) (lf 12953518256) (lf 12953518256)) (node (lf 105784551419033653416149022) (lf 1130517864806744072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490125) (lf 1071947979906400264) (lf 3490125) (lf 3490125))) (node (node (lf 158331889238032) (lf 131956428636256) (lf 158331889238032) (lf 158331889238032)) (node (lf 1777861) (lf 8486511180285328752694) (lf 1777861) (lf 1777861)) (node (lf 16711999717) (lf 1103496267982045206) (lf 16711999717) (lf 16711999717)) (node (lf 3187075) (lf 6493992586751244533782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 11543461899) (lf 936856486981271620) (lf 4630814725)) (node (lf 792728653582860428) (lf 1117010365802020950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206733) (lf 136352327729258) (lf 15101206733) (lf 15101206733)) (node (lf 25233924214) (lf 1103500667102363686) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1117015862219309152) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 1080980466318344232) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1080987063388209242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277089) (lf 1103500669115629636) (lf 3277089) (lf 3277089))) (node (node (lf 118209782145171) (lf 15302344804) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 1035945573582946390) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 1130500272888872972) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277145) (lf 8191327221019652587528) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 116558702215208) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 136352328269944) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 1130511268944838682) (lf 15906676941) (lf 15906676941)) (node (lf 1409163) (lf 828753601236353050) (lf 1409163) (lf 1409163)))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 7969930297422576746566) (lf 581639)) (node (lf 11745452199) (lf 131951865233514) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 8412724216084984234060) (lf 6107619411) (lf 6107619411)) (node (lf 25636356158) (lf 1103500667370799146) (lf 25636356158) (lf 25636356158))) (node (node (lf 2214731789) (lf 15436316774) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 126450951569448) (lf 16644513974) (lf 16644513974)) (node (lf 15101272279) (lf 1080987063388291168) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 1130525565817438282) (lf 3211569) (lf 3211569))) (node (node (lf 102815008776339) (lf 117661435084876) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295801989) (lf 126455380787302) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 7969660049559096819724) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642884) (lf 125355869569124) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323595) (lf 123157785346138) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191877809) (lf 138001460477984) (lf 132507191877809) (lf 132507191877809)) (node (lf 1106010) (lf 828759099465662500) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 548883) (lf 12886179847) (lf 936849888703545382) (lf 548883)) (node (lf 26940786663461) (lf 12483526762) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1008922877649223764) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 1206973497100812292) (lf 116555346771979) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132504104607889) (lf 112162668904488) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 8855446078252865290324) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 134702926594110) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1573036) (lf 10134659219) (lf 10134659219)) (node (lf 105015911309471) (lf 131953878990960) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 1103478674856214536) (lf 14832738461) (lf 14832738461)) (node (lf 3342661) (lf 6493920521460625080328) (lf 3342661) (lf 3342661))) (node (node (lf 4228112411) (lf 14362165334) (lf 4228112411) (lf 4228112411)) (node (lf 14564253893) (lf 8412670160794827784246) (lf 14564253893) (lf 14564253893)) (node (lf 16040911075) (lf 1103472078725873686) (lf 16040911075) (lf 16040911075)) (node (lf 3506545) (lf 1071978766500872204) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597587) (lf 123151745089543) (lf 936849889374634032) (lf 1597587)) (node (lf 837764100167843978) (lf 112160655884364) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843418129) (lf 1026943873228505184) (lf 62127843418129) (lf 62127843418129)) (node (lf 974903) (lf 1130500274633703462) (lf 974903) (lf 974903))) (node (node (lf 253969) (lf 1026943867054456839) (lf 253969) (lf 253969)) (node (lf 417813) (lf 954875276826345512) (lf 417813) (lf 417813)) (node (lf 119311441748119) (lf 8855446079352376918102) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 1130512370872401982) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 12214550582) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 1117004869317623884) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 1130525561388253192) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260753) (lf 7305703361494888349704) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (node (lf 14564335753) (lf 8486529194683838267446) (lf 14564335753) (lf 14564335753)) (node (lf 2040039) (lf 1130525562327777302) (lf 2040039) (lf 2040039)) (node (lf 3383707) (lf 7305703369191469744150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 125355869397092) (lf 936859785516154954) (lf 13221568645)) (node (lf 1062946280693858444) (lf 10469851226) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 8486457149184428113996) (lf 123709085556881) (lf 123709085556881)) (node (lf 16711884985) (lf 138004682555430) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302667) (lf 131948912394251) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 1026938369496236072) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 1117018059967332442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162407) (lf 138004682801220) (lf 3162407) (lf 3162407))) (node (node (lf 963870385950048390) (lf 16644522104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042021381) (lf 125355869110362) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095056) (lf 1103490769752735756) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440987) (lf 5682263784414951669772) (lf 3440987) (lf 3440987))) (node (node (lf 55528088969251) (lf 125354795368488) (lf 55528088969251) (lf 55528088969251)) (node (lf 113263322349706) (lf 112162669150284) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436235982) (lf 1130525562596212762) (lf 131957436235982) (lf 131957436235982)) (node (lf 1523719) (lf 936839987327189024) (lf 1523719) (lf 1523719)))) (node (node (node (lf 1630343) (lf 125356808634375) (lf 8191327260602071187536) (lf 1630343)) (node (lf 16040452263) (lf 12886310952) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 9150593979034708475980) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 138004682588202) (lf 3219847) (lf 3219847))) (node (node (lf 3288473609) (lf 1409064) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276699) (lf 918834391085056054) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930389) (lf 1103458883646619656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375413) (lf 1103503968455868496) (lf 3375413) (lf 3375413))) (node (node (lf 837755303000948874) (lf 126457528238156) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907840311429) (lf 1117024660526923888) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331)) (node (lf 3539301) (lf 6272631652368769122316) (lf 3539301) (lf 3539301))) (node (node (lf 56628003282983) (lf 136350985846904) (lf 56628003282983) (lf 56628003282983)) (node (lf 130305886871693) (lf 1026943872825852000) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 138002265882656) (lf 974947) (lf 974947)) (node (lf 15301927012) (lf 7969786163542802956324) (lf 15301927012) (lf 15301927012))))) (node (node (node (node (lf 1138821) (lf 125354795368455) (lf 7674728331454972461094) (lf 1138821)) (node (lf 1333091880732508196) (lf 116561118724180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966989007) (lf 1080980471687282772) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1103492970386636836) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 1008923973335646294) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 126456320278568) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9003002017000365523092) (lf 9150611997831264501844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 138001998348358) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 1409114) (lf 10403111059) (lf 10403111059)) (node (lf 864796144299262110) (lf 12886311002) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338139) (lf 1103486371437723656) (lf 6510338139) (lf 6510338139)) (node (lf 3260743) (lf 8191029983444245594120) (lf 3260743) (lf 3260743))) (node (node (lf 6375858207) (lf 15301640282) (lf 6375858207) (lf 6375858207)) (node (lf 1712327) (lf 963870381855916086) (lf 1712327) (lf 1712327)) (node (lf 16040911047) (lf 1103478675795738646) (lf 16040911047) (lf 16040911047)) (node (lf 3506547) (lf 6494001592850987663380) (lf 3506547) (lf 3506547)))) (node (node (node (lf 872488965) (lf 12483657867) (lf 8191237171017337569328) (lf 872488965)) (node (lf 130304007577771) (lf 1008922875233304660) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298487312) (lf 1035953271506518116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 1130507971215212582) (lf 16712130791) (lf 16712130791))) (node (node (lf 647179) (lf 1035951068658057312) (lf 647179) (lf 647179)) (node (lf 30239992635415) (lf 1035940071326973992) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 9150611998930776129622) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162395) (lf 1103500668712976446) (lf 3162395) (lf 3162395))) (node (node (lf 116558702747780) (lf 12214681654) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161584323) (lf 1026937274816561236) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 1130484879725854732) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424597) (lf 936849886690279432) (lf 3424597) (lf 3424597))) (node (node (lf 3422871587) (lf 136354877866086) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 116561118969940) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 1103472078994309146) (lf 136355549855972) (lf 136355549855972)) (node (lf 3506559) (lf 972878684648833046) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074183301) (lf 131952938975243) (lf 999917876880851032) (lf 11074183301)) (node (lf 4228259887) (lf 1035951070067343456) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 8265105227498765598796) (lf 16174948497) (lf 16174948497)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 1433735) (lf 12215091254) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 131948912263208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 136347495776346) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 1103500669249847366) (lf 3326247) (lf 3326247))) (node (node (lf 50029859659795) (lf 1572954) (lf 50029859659795) (lf 50029859659795)) (node (lf 14295802051) (lf 136350985551962) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1103500665357533196) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 100067102130230) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 1080980471284629588) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 134701314785312) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1572999) (lf 999910174259494944) (lf 1572999) (lf 1572999)))) (node (node (node (lf 9740061023700435124228) (lf 12885639175) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 11543461928) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 1080976068272013388) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1103489672657010736) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 13690830888) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998013082) (lf 1026920782142144566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909905995) (lf 1103464381204840456) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359031) (lf 1103503968992739416) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 1008908583326974006) (lf 56630687883331) (lf 56630687883331)) (node (lf 195719848542244) (lf 1103489670777962516) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 7453250294686092181516) (lf 3457383) (lf 3457383))) (node (node (lf 88858040197222780681601030) (lf 1026920781068402742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 1035953271103864932) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 134705073340448) (lf 679987) (lf 679987)) (node (lf 15435874315) (lf 999900283352629284) (lf 15435874315) (lf 15435874315)))))) (node (node (node (node (node (lf 286725) (lf 16107044875) (lf 828759099599880230) (lf 286725)) (node (lf 100617059360931) (lf 112162669559884) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854107422429315212) (lf 112163071672396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 112157300195335) (lf 352267) (lf 352267)) (node (lf 11216124826914795094032) (lf 136350985551912) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1531272257522515988) (lf 1035944469373599828) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 1103496269726875696) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 15301640232) (lf 14026940553) (lf 14026940553)) (node (lf 1432179319744348190) (lf 112162669690956) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558295504352788506) (lf 137997836353544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 138004683014238) (lf 3309887) (lf 3309887))) (node (node (lf 120956816359564) (lf 14227947604) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217821735768159698950) (lf 1080969475899916342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901)) (node (lf 3506539) (lf 882806691430170636) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204359) (lf 11543052299) (lf 1071978768245702694) (lf 1204359)) (node (lf 10994736874783047434250) (lf 126456723374182) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972615) (lf 117660629942358) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 1103503965503078436) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 123151745499147) (lf 112711552835717) (lf 112711552835717)) (node (lf 417811) (lf 117660629778472) (lf 417811) (lf 417811)) (node (lf 65426915254343) (lf 1026938369496268886) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326223) (lf 134705074077790) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 16107536496) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 131954281644144) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376087631) (lf 1103492968507588616) (lf 6376087631) (lf 6376087631)) (node (lf 3375437) (lf 828753600028393480) (lf 3375437) (lf 3375437))) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (node (lf 14564335813) (lf 1026920777310224438) (lf 14564335813) (lf 14564335813)) (node (lf 131407143297191) (lf 1103490770423824406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3449251) (lf 936849887495585812) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 116559775957003) (lf 999903583229689918) (lf 2483134469)) (node (lf 130304007577765) (lf 1008923974744932438) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206735) (lf 1080990367291932774) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 1130514568285077542) (lf 16577650871) (lf 16577650871))) (node (node (lf 647215) (lf 1080987063388209163) (lf 647215) (lf 647215)) (node (lf 101717107957911) (lf 1008922871206674472) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1026943867054456922) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178785) (lf 1103492972534120516) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044239291965446) (lf 14362820694) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161633475) (lf 117659287634006) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 1130494775330652172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490135) (lf 8191246156226359771144) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 12483526696) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 126456723619942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 134702523695130) (lf 16175177957) (lf 16175177957)) (node (lf 1105960) (lf 7969930271034297679894) (lf 1105960) (lf 1105960)))) (node (node (node (lf 73735) (lf 918834384642424839) (lf 7969930296323065118788) (lf 73735)) (node (lf 11879702695) (lf 1117018062383415396) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1026932871938129996) (lf 6107603027) (lf 6107603027)) (node (lf 25636552798) (lf 1103492970789290026) (lf 25636552798) (lf 25636552798))) (node (node (lf 7600842271574581133446) (lf 1278042) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 1080987063388209192) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509781) (lf 9150612004428334268512) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260715) (lf 1103496271471706186) (lf 3260715) (lf 3260715))) (node (node (lf 87421711769747) (lf 16107700336) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369609413) (lf 1117015864433901664) (lf 15369609413) (lf 15369609413)) (node (lf 6913024067) (lf 1130485979774369812) (lf 6913024067) (lf 6913024067)) (node (lf 3490145) (lf 7305577262904345001996) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 117659288174678) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920055308) (lf 1035945574522470486) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723467824) (lf 16443179040) (lf 202317723467824) (lf 202317723467824)) (node (lf 14227767307) (lf 6494019616045590200356) (lf 14227767307) (lf 14227767307))))) (node (node (node (node (lf 286731) (lf 11544002699) (lf 882806693175001126) (lf 286731)) (node (lf 1035927981061849222) (lf 123157785837664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1117004870659801164) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1008922871206674443) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 1026920777309929512) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 8412724220483030745172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 1130525564072607792) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 16643981352) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 125356809224292) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 1130494775062216712) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 8190984947447971807240) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (node (lf 15503909063) (lf 918834386655871030) (lf 15503909063) (lf 15503909063)) (node (lf 65427854647335) (lf 138004682407956) (lf 65427854647335) (lf 65427854647335)) (node (lf 3441009) (lf 7969903243938975268876) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335435) (lf 112155286634503) (lf 8191291210914331230250) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1008918477186793548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 12885770330) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 1103475378334548006) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 131948912263179) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 12885770280) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8412724221582542372950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 1103489673596534846) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 112162400469046) (lf 117108525670547) (lf 117108525670547)) (node (lf 1597507) (lf 1008918478260535372) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1103500665089097736) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178833) (lf 7453250292487068925960) (lf 3178833) (lf 3178833))) (node (node (lf 1297089471455674384) (lf 136354475212896) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564237449) (lf 1008906379203444790) (lf 14564237449) (lf 14564237449)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 828752501456273430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 11543863386) (lf 936857586492899398) (lf 9463472261)) (node (lf 1062946280693907620) (lf 123155772080218) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948557) (lf 7896161338824648720460) (lf 16174948557) (lf 16174948557)) (node (lf 206716307161176) (lf 1103503965637296166) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 1080989262411497483) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 1117009263874179112) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1117015860944044122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326241) (lf 1103503967650562116) (lf 3326241) (lf 3326241))) (node (node (lf 118209782210711) (lf 15436562534) (lf 118209782210711) (lf 118209782210711)) (node (lf 55530505150531) (lf 117659287765078) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179345) (lf 134702523580428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342681) (lf 1071975467697504264) (lf 3342681) (lf 3342681))) (node (node (lf 15235113123) (lf 117658213859368) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 954875283671515212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 1130512368456482842) (lf 15906676909) (lf 15906676909)) (node (lf 12214255623) (lf 8191210137324945391642) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 1122439) (lf 12886425611) (lf 8191327255104513048646) (lf 1122439)) (node (lf 12819226795) (lf 136349911810154) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 8486511192379956658252) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 1103503965905731626) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 1278058) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 131948912394280) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930391) (lf 1080989262411546724) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244337) (lf 134706147967050) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 13690945612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369543813) (lf 1117019162968784998) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 1103473178103300116) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 8191020978444014092300) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 126455381196902) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 125356808634458) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177905) (lf 134703328296992) (lf 16175177905) (lf 16175177905)) (node (lf 737291) (lf 7010555471708161441828) (lf 737291) (lf 737291))))) (node (node (node (node (lf 548899) (lf 112160656121932) (lf 972878685722574886) (lf 548899)) (node (lf 22542605918217) (lf 131953878859888) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1026937276158738516) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 1103489671851704356) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 1080980466318344203) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 864788446912544912) (lf 116560715481128) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406084) (lf 9150593983432754987092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 138001461477438) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 13691617356) (lf 10403094675) (lf 10403094675)) (node (lf 7084410014100092207262) (lf 136351925502072) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008927826794610844) (lf 1130500272620437512) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162439) (lf 6051207670890045292552) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 131955757547606) (lf 6375596059) (lf 6375596059)) (node (lf 1630405) (lf 8486457137089800208438) (lf 1630405) (lf 1630405)) (node (lf 15504007367) (lf 1130493676490096662) (lf 15504007367) (lf 15504007367)) (node (lf 3359091) (lf 101165002129428) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 123154362794024) (lf 972878686393663536) (lf 1597603)) (node (lf 837765199679471754) (lf 1117004868243882060) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1035951072483262560) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 134702523793446) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 1026943869403299936) (lf 385041) (lf 385041)) (node (lf 303125) (lf 963882476215304232) (lf 303125) (lf 303125)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 1130514569895690302) (lf 3277079) (lf 3277079))) (node (node (lf 116558702747794) (lf 123157516910646) (lf 116558702747794) (lf 116558702747794)) (node (lf 6644359235) (lf 963886880033259604) (lf 6644359235) (lf 6644359235)) (node (lf 123160269340830) (lf 134706147426312) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342673) (lf 7969786148149640167432) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 1712265) (lf 1035927976967716918) (lf 1712265) (lf 1712265)) (node (lf 1974501) (lf 134706147541014) (lf 1974501) (lf 1974501)) (node (lf 3408255) (lf 8191147084731138834454) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 125355869110283) (lf 972891881070067792) (lf 10000375941)) (node (lf 1433647) (lf 131951865233498) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 954875278302806092) (lf 132505178579089) (lf 132505178579089)) (node (lf 1121531563521802424) (lf 1103478677137915946) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 136347495776267) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 1035945568885194792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 126450951569498) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 1130514570432561222) (lf 3227943) (lf 3227943))) (node (node (lf 963870386419851398) (lf 13691781196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11953940565911115702338) (lf 126455380754522) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123709958062288) (lf 1130512367516958732) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473755) (lf 666609712812425228) (lf 3473755) (lf 3473755))) (node (node (lf 6778298403) (lf 126454307012648) (lf 6778298403) (lf 6778298403)) (node (lf 1679437) (lf 963886880972783700) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 138004682457114) (lf 131957436235950) (lf 131957436235950)) (node (lf 1523847) (lf 999892582073188384) (lf 1523847) (lf 1523847)))) (node (node (node (lf 1122313) (lf 12483387498) (lf 1071978771064275024) (lf 1122313)) (node (lf 16040583343) (lf 112161729380392) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 8855464088253328293964) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 134702523875376) (lf 3227907) (lf 3227907))) (node (node (lf 5435957257) (lf 12214255656) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 954863188104085558) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 1130480481410842632) (lf 16711885013) (lf 16711885013)) (node (lf 3391797) (lf 1130525566220091472) (lf 3391797) (lf 3391797))) (node (node (lf 837756402512576650) (lf 13691076684) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182341) (lf 918836590779400246) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 1130500273425743892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359079) (lf 7453223273088327909388) (lf 3359079) (lf 3359079))) (node (node (lf 56628540153895) (lf 102266796474422) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 123157785428064) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 134704133701664) (lf 974931) (lf 974931)) (node (lf 15301640203) (lf 891813892295540772) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 1204357) (lf 125354795655268) (lf 8191237165519779430438) (lf 1204357)) (node (lf 1333088032240467976) (lf 117660630351958) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040730831) (lf 1117009268706312276) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 1130514568150859812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479126669) (lf 1008923970718318603) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564863632) (lf 12483117096) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834291348) (lf 1035944469642133588) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 134703731900490) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 15033794656) (lf 12013723795) (lf 12013723795)) (node (lf 864796144030826654) (lf 123158188621920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 1130507969201946632) (lf 6510338135) (lf 6510338135)) (node (lf 3293511) (lf 972852292208558088) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 15435874394) (lf 10671579287) (lf 10671579287)) (node (lf 14027382921) (lf 8412679167994082541622) (lf 14027382921) (lf 14027382921)) (node (lf 16040911015) (lf 1130500273559961622) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 12886310919) (lf 8191246178216592326704) (lf 1409359877)) (node (lf 95119232770189) (lf 1035944472997576788) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 125357211336804) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130775) (lf 1103489671985922086) (lf 16712130775) (lf 16712130775))) (node (node (lf 253959) (lf 123152416636935) (lf 253959) (lf 253959)) (node (lf 34638307581975) (lf 112157300195368) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1035945569153761366) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 1130525565012131902) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 1035944474071318612) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 972878683709308936) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 16643981418) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 117660630597718) (lf 50033081294923) (lf 50033081294923)) (node (lf 199018786078794) (lf 1130493676758532122) (lf 199018786078794) (lf 199018786078794)) (node (lf 9060024331) (lf 999900282413105174) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 13221666949) (lf 136350985551883) (lf 130856380727384) (lf 13221666949)) (node (lf 3154468903) (lf 123155772162144) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 8412679180088710447180) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 1103489672254357546) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 1523868) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 136347495645224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 1117024657037197402) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 1103503967784779846) (lf 3457321) (lf 3457321))) (node (node (lf 1270031589404983306) (lf 15033958496) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369543875) (lf 1026943871886327904) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 1130525561656688652) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 6493920523659648335884) (lf 3375457) (lf 3375457))) (node (node (lf 125905692565667) (lf 12483657884) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1117009268303659092) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 137999849668640) (lf 131407076245678) (lf 131407076245678)) (node (lf 1572875) (lf 130856782643232) (lf 1572875) (lf 1572875)))) (node (node (node (lf 1188972292932182022) (lf 123158188318816) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 62125695639569) (lf 123156845821992) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972369429) (lf 1117004865827848268) (lf 48933972369429) (lf 48933972369429)) (node (lf 3350935) (lf 1103490772168654896) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 14227767336) (lf 9731940489) (lf 9731940489)) (node (lf 1126002723126591642) (lf 100067101720630) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 1130525566756962392) (lf 3424567) (lf 3424567))) (node (node (lf 86321998758028) (lf 14227816532) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027664488512300269574) (lf 102266796064822) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603336999258325028) (lf 1103490770289606676) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 828759097855049740) (lf 3359083) (lf 3359083))) (node (node (lf 88859811084653856798556166) (lf 1035927980323160118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 125356808683620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1666396739890462770) (lf 138003608223776) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1106026) (lf 130854233079844) (lf 1106026) (lf 1106026)))))) (node (node (node (node (node (lf 548869) (lf 16107266160) (lf 7305703377987562766374) (lf 548869)) (node (lf 127005875298467) (lf 116560716070996) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898083468) (lf 1008918479602712652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 112157300195339) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 963870381587218472) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 116555346821204) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 1130517867491098672) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 15435874344) (lf 14027202705) (lf 14027202705)) (node (lf 106115691405495) (lf 117660227829846) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765570287405265141786) (lf 1103472077786349576) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 7896125297933001785398) (lf 15503777987) (lf 15503777987)) (node (lf 15369543845) (lf 1103500665894404116) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 909828289194442764) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 100059182333959) (lf 7453277332776530870314) (lf 1335431)) (node (lf 102816082665643) (lf 12886179946) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 123158187999322) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 1130525563267301412) (lf 991351) (lf 991351))) (node (node (lf 112711552966797) (lf 125351037190155) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 12885639208) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1035945568885227606) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 138003608961118) (lf 3178773) (lf 3178773))) (node (node (lf 5704425491) (lf 16644407416) (lf 5704425491) (lf 5704425491)) (node (lf 12953567416) (lf 136352328155256) (lf 12953567416) (lf 12953567416)) (node (lf 6376087583) (lf 1130514566271811592) (lf 6376087583) (lf 6376087583)) (node (lf 3391821) (lf 7305658325498614562824) (lf 3391821) (lf 3391821))) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (node (lf 1712325) (lf 1080963973643976758) (lf 1712325) (lf 1712325)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 7674755343157132083220) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 11543461895) (lf 130854635896894) (lf 4630618117)) (node (lf 130304007577741) (lf 1035945572509204566) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 1117019164310962278) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 1103496269055787046) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1026937269984591912) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1035951066443415642) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211553) (lf 1103496271069052996) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279781031942) (lf 1523802) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 1008923975818674262) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 1130496974353940492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178841) (lf 7969930263337716285448) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 12886179880) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 12886425706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 138001058578458) (lf 16175177933) (lf 16175177933)) (node (lf 1138728) (lf 8191327228716233981974) (lf 1138728) (lf 1138728)))) (node (node (node (lf 188423) (lf 918834388870463542) (lf 8191327254005001420868) (lf 188423)) (node (lf 12819243183) (lf 126454307045478) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 1035940071327088716) (lf 5704933443) (lf 5704933443)) (node (lf 25636552766) (lf 1130514568553513002) (lf 25636552766) (lf 25636552766))) (node (node (lf 1187857) (lf 15033663584) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 1117015860944044072) (lf 12886417590) (lf 12886417590)) (node (lf 14564384981) (lf 1035951066711900256) (lf 14564384981) (lf 14564384981)) (node (lf 3309867) (lf 1130517869235929162) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 16644571256) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758931077) (lf 1035953270164340836) (lf 13758931077) (lf 13758931077)) (node (lf 6913024035) (lf 134700106776596) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 125355399856260) (lf 11544002650) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 117660227289174) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194321) (lf 16845832224) (lf 16175194321) (lf 16175194321)) (node (lf 14362001415) (lf 7010528450110397169700) (lf 14362001415) (lf 14362001415))))) (node (node (node (node (lf 548875) (lf 12483526791) (lf 891813892429758502) (lf 548875)) (node (lf 1035927981531652230) (lf 125356809093220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 963886881375436884) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 1008922874092453972) (lf 1663115) (lf 1663115)) (node (lf 132504104607917) (lf 1035927976698888232) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237781) (lf 8486511196778003169364) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 134706147754032) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 12215222326) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 126456320852070) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1103475376321282056) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 6051198663690790535176) (lf 3227973) (lf 3227973))) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 8855355989767643299894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1612353544697692230) (lf 1130488178931875862) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3457393) (lf 8191264172823892541452) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597579) (lf 112155286634507) (lf 882806693846089776) (lf 1597579)) (node (lf 783720904639398026) (lf 1026932875696308300) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434573) (lf 131954281152602) (lf 62127843434573) (lf 62127843434573)) (node (lf 974951) (lf 1130496976098770982) (lf 974951) (lf 974951))) (node (node (lf 7527046286980775231620) (lf 136348502523994) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 131954281152552) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 8486511197877514797142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 1130511271360757822) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (node (lf 4765294659) (lf 112161729626188) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 1130522262853320712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211601) (lf 8191120055436793167880) (lf 3211601) (lf 3211601))) (node (node (lf 1297089471455674384) (lf 126459138850916) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1613961) (lf 8855446061760190873654) (lf 1613961) (lf 1613961)) (node (lf 16712081639) (lf 1103500666028621846) (lf 16712081639) (lf 16712081639)) (node (lf 3416479) (lf 6494001593950499291158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 123156845821959) (lf 972886383511928902) (lf 10000343173)) (node (lf 1062946280693907596) (lf 125354795368538) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 8265096220299510841420) (lf 14027432081) (lf 14027432081)) (node (lf 25233924184) (lf 1130525563401519142) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433745) (lf 1117018059967332363) (lf 1433745) (lf 1433745)) (node (lf 135802102669463) (lf 117653784674344) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 125351439925338) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195173) (lf 1130525565414785092) (lf 3195173) (lf 3195173))) (node (node (lf 819742003734659206) (lf 1523818) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042021443) (lf 1117010366875762774) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764496) (lf 1103486371706159116) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359067) (lf 1071978766232436744) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 10469720104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532298) (lf 1026932877709574220) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906480301) (lf 1130514567479771162) (lf 15906480301) (lf 15906480301)) (node (lf 12214919222) (lf 101166075904032) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1237127) (lf 112162669420620) (lf 8191327257303536304202) (lf 1237127)) (node (lf 16040452267) (lf 100067101294632) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1008918473831350348) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 1130525563669954602) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 16107405424) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 102266796605494) (lf 16644571321) (lf 16644571321)) (node (lf 16711885015) (lf 1117018059967381604) (lf 16711885015) (lf 16711885015)) (node (lf 3309873) (lf 138004682850378) (lf 3309873) (lf 3309873))) (node (node (lf 711654513434574986) (lf 123158993305676) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 131952938975338) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1130494775867523092) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 1071938084570038284) (lf 3457381) (lf 3457381))) (node (node (lf 56627600613411) (lf 11544002666) (lf 56627600613411) (lf 56627600613411)) (node (lf 112713566560397) (lf 12483117146) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174948529) (lf 134703462531104) (lf 16174948529) (lf 16174948529)) (node (lf 15033491552) (lf 7305703376888051138596) (lf 15033491552) (lf 15033491552))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121562) (lf 999900283486847014) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 136351925371000) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 1035944475413495892) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 1103490771363348516) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 1117009265149542484) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564880044) (lf 123157785346088) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834406036) (lf 1026937270387376212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 134703329247300) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 14228488276) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299327662) (lf 112163072344140) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1826911) (lf 134702523547656) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 6124994647185017716744) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 136353804124246) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 954863183674900534) (lf 13356277897) (lf 13356277897)) (node (lf 15504007335) (lf 1130494776001740822) (lf 15504007335) (lf 15504007335)) (node (lf 3391859) (lf 6125057704176870785044) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 123151745089547) (lf 999900284157935664) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 963886878959517780) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 123158188081248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 138001058676774) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 169328146415636) (lf 112156226453544) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610110881943) (lf 8486529212276024311894) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293463) (lf 1103496270666399806) (lf 3293463) (lf 3293463))) (node (node (lf 116558232961156) (lf 125356540198966) (lf 116558232961156) (lf 116558232961156)) (node (lf 13356277955) (lf 116559776006228) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 138004682309640) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375445) (lf 882806691161735176) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 15435907174) (lf 2885984291) (lf 2885984291)) (node (lf 1777801) (lf 1080963973644107830) (lf 1777801) (lf 1777801)) (node (lf 2040037) (lf 138004682424342) (lf 2040037) (lf 2040037)) (node (lf 3441023) (lf 891813891356016662) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074117765) (lf 11543592967) (lf 999913478834339920) (lf 11074117765)) (node (lf 3288719403) (lf 136349911810138) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 8855392030659290234956) (lf 16175079633) (lf 16175079633)) (node (lf 2056379) (lf 1130500274902138922) (lf 2056379) (lf 2056379))) (node (node (lf 1695883) (lf 1277992) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1117010363385823272) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1080990361923141722) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260711) (lf 1103496271203270726) (lf 3260711) (lf 3260711))) (node (node (lf 7896026205551422750854) (lf 14228652116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953868503918561476612) (lf 11543593050) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709823844560) (lf 1103496267310956556) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490139) (lf 6051198665889813790732) (lf 3490139) (lf 3490139))) (node (node (lf 6778331173) (lf 10469851176) (lf 6778331173) (lf 6778331173)) (node (lf 44535388921925) (lf 1008922877246570580) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 134701180551200) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1523723) (lf 122058139484192) (lf 1523723) (lf 1523723)))) (node (node (node (lf 9740061023700435124228) (lf 136351925075979) (lf 1071978771601145944) (lf 9740061023700435124228)) (node (lf 8781505959783715651750) (lf 116559775957032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 9150611993433217990732) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 1103486374122078256) (lf 3252619) (lf 3252619))) (node (node (lf 3288604689) (lf 1523752) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998078634) (lf 100067101589558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711950553) (lf 1103463281693196296) (lf 16711950553) (lf 16711950553)) (node (lf 3473717) (lf 134706148016208) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 131955086458956) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 963872587053187126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 134702523645972) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 828753600296828940) (lf 3408231) (lf 3408231))) (node (node (lf 56628540137507) (lf 918834390011314230) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301325) (lf 1080987068354396256) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 138002668584992) (lf 811091) (lf 811091)) (node (lf 15301959780) (lf 936849888569327652) (lf 15301959780) (lf 15301959780))))) (node (node (node (node (lf 1335429) (lf 125354795368459) (lf 7969930279830390702118) (lf 1335429)) (node (lf 1400875) (lf 12886179930) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1008923977160851542) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 1103496268921569316) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 1008923973604081750) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 131953878499368) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8855473099850629562452) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 138002266783818) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 15302230116) (lf 14161207443) (lf 14161207443)) (node (lf 860289795624386718) (lf 125357211877476) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338127) (lf 1103489669972656136) (lf 6510338127) (lf 6510338127)) (node (lf 3342663) (lf 828752500516749320) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 868442) (lf 12819095707) (lf 12819095707)) (node (lf 1777863) (lf 8486466144289054965814) (lf 1777863) (lf 1777863)) (node (lf 15503777959) (lf 134702523662358) (lf 15503777959) (lf 15503777959)) (node (lf 3375481) (lf 7231871355800711905300) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 112161729380359) (lf 8191291214212866113584) (lf 2483101701)) (node (lf 130303739125925) (lf 116558702395476) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 1080989267780304996) (lf 14027448525) (lf 14027448525)) (node (lf 16712130743) (lf 1103490771497566246) (lf 16712130743) (lf 16712130743))) (node (node (lf 385031) (lf 123154362876000) (lf 385031) (lf 385031)) (node (lf 11437512784544503578662) (lf 1080976068271767592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 8855473100950141190230) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244315) (lf 138004682752062) (lf 3244315) (lf 3244315))) (node (node (lf 47830836371475) (lf 1573050) (lf 47830836371475) (lf 47830836371475)) (node (lf 13624729795) (lf 116559776137300) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 999900281473581064) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 136355548954736) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 12886425690) (lf 58829979623499) (lf 58829979623499)) (node (lf 199018786078762) (lf 1130494776270176282) (lf 199018786078762) (lf 199018786078762)) (node (lf 1278087) (lf 130854232965142) (lf 1278087) (lf 1278087)))) (node (node (node (lf 13221798021) (lf 102266795638791) (lf 130856783380574) (lf 13221798021)) (node (lf 4228243499) (lf 1117015863360159840) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 8486466156383682871372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007261) (lf 1130511270018580522) (lf 2007261) (lf 2007261))) (node (node (lf 1433759) (lf 1573020) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 1026943867054456872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346977364) (lf 8486529217773582450784) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3162411) (lf 1130525565549002822) (lf 3162411) (lf 3162411))) (node (node (lf 10404368998033136959498) (lf 15302393956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289283) (lf 1035951071141085280) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 134706147459084) (lf 6778806339) (lf 6778806339)) (node (lf 3408225) (lf 828743704692031500) (lf 3408225) (lf 3408225))) (node (node (lf 125905692565637) (lf 12886311068) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 117660227158102) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 138000118136864) (lf 1974385) (lf 1974385)) (node (lf 13691314252) (lf 828753601907441700) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 79174032212100) (lf 125357211287559) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842846736) (lf 125355869110312) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 46734814781461) (lf 8412679184486756958292) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 1130512369932877872) (lf 3482023) (lf 3482023))) (node (node (lf 11879456909) (lf 14362001448) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 1080963977670688822) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 1103466580228128776) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162431) (lf 134706148081752) (lf 3162431) (lf 3162431))) (node (node (lf 120956816408724) (lf 123159530176596) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027736546106338197510) (lf 1080966177365033014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 1130512368053829652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 7453277316283856453644) (lf 3391851) (lf 3391851))) (node (node (lf 88859811120682653817520134) (lf 100066027978806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1080989267377651812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 16443621408) (lf 2023669) (lf 2023669)) (node (lf 868363) (lf 8191327236412815376420) (lf 868363) (lf 868363)))))))
set_option maxRecDepth 524288 in
private def p40599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93413682350062459c6ea80832322458c07b8e00a323195c1368673011208d40139123081244a407281a71e09458e12c913b80d244ca884c67322462c5411e824300ae39cc748808504ae44ec06c8187034e068c7828db71c0244a403380f72212394c899821722c5452e8a586d2a21301c413881bd221208228c6c191028144ee89d8e00a2cb16b40f3513ba276036c8b2918d1a6d45963398b15227609c4729824322ca3a428c6c67300ae448c03f516d84fe43040fd516b8f561b4a89dc673162a090c748823d1ce6015c891865706360cac8b590ad1a6d19ce33980d3232519ce6b08b15231638040758267010246347399191232603640d381a3033e3c146db8dd50222019c894913b22da031c12e8e5304120ae40a086af0d6219bc33986c50d7a06b428d815ea3272c548c582670cae464a8c8cb152316099c32b91912327455418d51919ac22c54700803122ce37548c68e730cb209440de8e5304ba01a401a80eb2276020407081a703460f4c7828db71dde44a4088918189fa46028c7c7ad0d7946366b08b1523163804075913b04ce020432b8237046a38ac0188035008a459c6ea80930d1e19bc35d918d063603840d381a307a63c146db8eef022213f40af518d962a45548c5c6590cae093c129808d04da461a891cb150cb2195c06480cd019e0c6c1469123049e46261299187837e08d2891cb150cae0334067831b051a3a4489180d10192027c08080fd079e3be4700832b1a6e3bbc89d82c700ca021c7298259042e44b2853c3d521920fbc1f68ee31da63be4035840d065e460c78284210a6e14ec29e849f214d46163d58714a30710340358195018e1a6c34f866f0cee1cb438c84370a320df28c0c15f22ff031c8bec6bd22f71eb434e51798d8a06b28b6c11100ce45b288dc657223545de072840922eb06ac0639173a25e1b120b8c657011605c28b8c31f04ce0caa892c6150c1201bc03882df224945be0668294a2d7019407b913b04ae02148b581a70346067c7828db71baa44a408880c722db1a6c34e869f0cde19cc33b86c50d7a1acc0d6815f0a32050a8b5c657063e0b1c8b28e52a2d303f403f5167833e443a8b2c21701ee44ec03481ab0d9219dc343807ca2c701fc69b516180d2085c0a081fb22bf1ad48aec7870dad456e0a0807722b31abc8a5c7ab0d05450e363912b8f5a1aa258ad14b1d560c84748912b22862c5432b81e31c56084c7299159058e0c7a8a5d12b0cae456418d512ba29644aa8acd143162a09c41338e531d22084c0f18e2aa257184c30481a70346067c7828db722563bbc8648ee309a612ac5a251578f661e528aac3211d55454e32b913d811a44f28a8c0f91df1453e1f683cea167023c859514d8cf61b628a5c65b0c26182406980e1034e068c0cf8f051baa148c28d84fd1dde43241e784d313ca2d1c0c083ed0aa54526026807ea28f1ed48a2c7af0efd450e32b8a70a2830b240a7513f8db2031c33d86a2a26b195c89a513d84da08c20f5d13b1c01078e0f1801f03d544ee0c386570312062c6ea8db72273022c89a40bd818202f489bc1b903f544d608d8174a26709fc898c0c70dd244be3d5869aa25b03ec13f86e90cde1a6c063840b081a449a895cdd50cae13f45845129882a104c893cee321923bba892c65701b2036c18f51238cae0334067831ea24301c4138911f837a082288ec07104e206f4105478f8bc619fe33f878ea237033c081832b063544663139117a1fe199a58ad10b16294456010803503c12c5632b85b71629444e32d86130c020da424a5111885a0ff2887c657221b022c0ba510b85fe421a340c7b10d021e7c18c5109858e3aaa18cc6270c950c5e18c80df062d441e31183630a1e1252882c62309d21952881c1c70392187287fd0ff0f61440631386688deb1ebc37a50ff8d021e7c32650fd81c614e287dc63f0c3e0b9432a50f98c4e193287bd0b7006d43d631986688df71ecc37d50f388ca1212878c2a103ea0afa3ccc7990bf91cee3d2873aa1df1cdc3a7c7b30e9d43b63a787b30f3d1d063d98740a1d7195c17c82fb055a08ba874d0e50c39439e149828b01c9439601880330ae9438e135822ea1c3143c2e5836f07f9437e1ab80170e161eac33650dd8cca17843d887b30f11436e32490d98a8e435e3d187a50ec143562318482a1a707040df82fca1a30be417e808d037e09b411750cf80da4336081807ea197045c09843cb867e0f2a864c08f083e0cfc1e950c7822604c2862c1310062079a861c28121831b4c3d586e885fb195c17e50bf898a14ca37fc7ab0dfd42f638d90bb8f0e1ad285cc0d701ba00da85bc1c10386187285ac08f1a6642ce21083d2a16310a407250af8a16100a21dc40b087542b6036807e8267044c09950ab8a16101a854c5cf0cc5429e1be90a5886e428e38a90a18f561cb2268c2690bb50f2e047841f0795132e268860d0995152e2a58662a13b349c27e8d328a6b023c19c909c8a6314d40708530a13f106c29b509d87ce105c1e5509b8b9e184c30290998a26198a84bc26f046142561df85c0a127192c2bd90918f421dae3d7876aa11f184c30285cf211b142c331508b877e1412844c44508b20392843c6270c96199c3cf90858f661ec2841c12102dd4206316864ca0ff11c42398036a0fb07141358210a0f7146483cc46b09fd) (q (ReplayFast.packedGroup 6 0xaf495d82171cf24adc2ec8ebea2e7031c8b981b0a56f17a475f486d833e46fc03286571b2236840788261256e0ca495c821710da49768df81a11b664afc0c380df018e1a6c3d586e9050a177c92e52b7a37e06846d992bf033e36841308d9101e2061c03280df1a7a031c34d87ab0d8a4ada69ec0850102366494d8d3ca57f104c20a8da92192369a95dc19f01be019415e92311bd603c403b86830d0a1eac3d6869b0d5e1a4495d80b904b2097473c8e5b2536024c6a852bb833e37ac07881a11d7a061c03292bb1af204340a184ab1d66432475a8087257b104c06352bb833e37ac07881a11d7a061c07080d300ca48bc6a88081018e104c2078415241e3ad295cce79057a367295bd1bf030e06ac6c852b584ba06e404286a10dae031c101858b0bba44a478252b38cae099c91b52b18222064404282bd02ba4a048d486bea2f7005c063917b0ce11b9e3ad86e6a30f17a42ea4e0d8cae383472b808d230d4abe1649248a55b09a42ee52ab818e1a843c38703060908ce0df8232a553193c3c7c78f0f4d4a9e03781a5096e0542387c79d0e1d4a960f392a3837e093a950c11322814a7e383871ea53b17a414d529b8112195c11c8230a53309a4937529780ae08f40df81e0a52b1a74063517d818e45f40ae50a1818e10f4850869aa52703c46ee5291821e04346df91bf1b2d4a3e046925e8467195c04682370465480e90181aaa51b0c84171528b858e0ca2944c1bd16294a1e089806f0346053a942c06501d2024c03c9283a4021a4a940c111028149fe23585190a0149f632b927ca23f01c488f527d833e49ee133831aa4f311942415277810a088293ac31904361b743d35255a4aa031a939c2630469497e32b925ea4e33804937c5e90bb149b603280f1031606ac0a0926ba3521b22934c71906fd499e39a87070d311a5e373875b0d2d499614d92638bd237526decdbd24c303fc1218294a3cf022407f824323cd19ee33d8734a4bf07141358234a4bb46fc070925b8bb236da92cc26504111b763c886dca213031c8848078a4af00740268173830a05ca92ac7870d41494e06680d923614946199837ca49f09a420e924d8bd6176288fc265223d492e32b894ea493195c1908316a48f1ed43a8c7af0ea1491613a8672a1af152486b864c8f471e943d152438d46031a920cdc9237e368291fd1bf1b8d1d163a287670f751ce63d78738a47b08d472d523b8cae2f1a375c3211b8d1b8e11286e30dc21e743d686d50dd647342c582850bbe174a91cc6310a3a19a291ac08b0cae48d291bc19f063d48d611982310062037c8875233808201ea8dfc19d237d48be0458657245d48c60458657007600f46a88d79245f04540bb8172a45b09d4915c41d2453179c2ec47b18f661ec488046a98d521eb4342511b819a446a84ed09d1a01489e21883bf1dcd489620e80e4a447095c12c8e2ea44310a429b51fd882a104c8fe521f8cae068c164831ea43b04548b3521b8bba16c42ec514180de068c8a052198baa17742ef84090505485e32b8910a3e747cc6c781891b2148560c38ddf0312062c6e091bf1b31484e3d586dea423399c8648e62a41f0f3c6aa83d5241b00ec04a520b818e469489b52098f3a1b52903c1411b31481610982171a11480e36492018f3a1a1a8ffcd272192348a8f8c069042e47c28fece45219239028fdc067018e469c0a351f9893e12ac29d8e4ea3ef03ec0634d55811e43241e78d5507da3b628fac0f701e634128f9c18b032236e28f8c03d00ed47be3d68690a26344c414051eda10a1da28f5ced923863bd28f4c57b22af17f48ab8768a3cf015c05451e58f5a1b828d2d1a50da9478e03491cca38710948e151e18312477e06380950d361eac347519f8cb601340278182a29f105c8a7467d8e3e19ee063867d0d4919be36986d90cde19ec341871d233d19de33b91dd8d3e031a8edc0c70d361a7c33786770d061c648cfd19f00f54766063837f0d3e475e3ce8718a3ab08f411851d38db21d6c38e51d180d201ac72051cf836608d28e6c1b903f9472e1998384a29f02248a751c9866612ac1c251c7806208d28e2c26d046944d60448de30312062c6e191351b39470e262853aa3833a0c8648e7ea37f022c89a51bda1923b7a8ddc6b3028146e66e690c91b9d46de08891a2a36b01dc001814085070a0c06351b38f5a1baa8d8c04f00fd46be04791ad882e03928d5d1a7018d468e8d180c6a3531e7435951a78d6646963ce869ea3471a8485d8140a2cb06f48b242838d460a0c377c67b0ddd46860c881951b65467e003837ea33b020c0428dc0a3371eac3575199809a01c403f519780ce00fc078919380ee44be0639109a25e1a0a58ac27100e20b1c10446c18f0e1b02339c6590cae2c543398089221207ac1389193049a071411a519383d6448c755515583ae32b2891c65706420b1c18b41eba21238ac33991231ca607ac10a919283d707ac8aa5195857245b28c8d0c104fd45568848e2b1ca606d403486730112448c58a865723223a4413382391ce6021412e919522aa0c7c18d82b9064207ec36a879d224a1a7c0728409018d455658a8673047239cc12e808500d2195c0d38f052252031c34f86770daa44dc15c9154a32b19cc700912301e2464e69b804d215945568aa8316a3234424729867301122c5432c865704f2) (ReplayFast.packedGroup 6 0x1a446e48111010604f40d480f1030e038406980650cb601e434187ab0cda1abc00b8143065a127c1e985311d6a155c19883331d5e0e4c7594e0d8d223724088813d035203c40c380651c1a01e434187ab0d5e050c24f85310a7a4992706c0cd01a600e401d80411aa23834757526581e2061c930c06500f248f6343879d0d9206b28d5c0df01a6195c0d981b9247938361fa80aa9a8b03c40c38e0d035a1b243ce86871a893836348865705720c5c15e8dc9022204f40d4818700ca14f4298849f02861abc3d586831a8b196c34881810cae0ae418b82bd1b9204f40d4851701e2019403c807d007e085c6a292b89ad31afc35e879d0f5a1acc3638143035a34f624f853d0a6122763488187019a037c6de889d24ca370a44ec1871b7a2274078806525021abc35a87ab0f0e1a0c36b8d3d1a9635a401d821500ed36f6078821704b2456a69ec065030e4a0435a87870dae1abc3d5868301e2038406f8d3d1b7a01dc002803f1ade07fc704c58b0bb936f606680df042a4aec14d4d6f9ce608cc7154d3d80ca061c94086b50f0e1b9404181b904ba088244ec187019a037c032889d25021abc35a87ab0f0e1a0c36b8d3d042e08546b4829b24c24b2a6b4c0e101be38340dc825d0406162c2ee8e909a8b037c94d92611c4e38240d392b11c2534f6078818701c2037c032915b00ee096412e8005007e38340ff929b0b161774739489d81e21a440c380df113a456c12c825d1b864a6c6e0489d8d22037c10b82151b7a370a431c06500f11a460c380e101be034c32b81a110c634f4348889d1c9e37749698e2f046a00d41e98e45010e4b4494981ab24da1b2c94887871ade1a5491780931a89227669e81a1237e038406f80d3251e4b5444e8d690826103c20a91290bba17642d28ed91daa11341e7489d8cb6182430980850102021c6ef8d471cce4844864914f0956134c2a98e690a8622726b4d2d5251e34f40d0819f237e061c0328d691cb6377c07892b72356031a95bd28f1bbe038406f865b0c12195c309825b1ce6395c2ee85d90bd616942a98e6909a64b3473151aba51e377c07892b69ad349343488d3d033e061c0328d69000648c40a0825f2355493603a80f123ea49346f14d6980ea4b5c961819f25ae4b6496a818700ca031c9428d68a5b3097c12b8e78a5af4b5469e81a1033e46fc0c380e101be019432d86090cae184c942924d1ad2031c12f8deb1d7e17742ec85eb0b4a154c75c84d31d664b362a184ab17c135a63488d3d030e019434d869f0f561e7436286b30282051408692cd1a8248bc6b4524d81c2037c07880f524994b5694781a1033e061c0328ebd1bfa39bc078808504be4b5406392b78d361eac36292b6a5ab4a3c0d08e6f010a03840698e051dd643241e98edf067210347678ef50082453c9428d5c9c0b038406f84111dbe3c146aac5a50bb91a4634881a110c6393c5448f048d23218c0cf818701c2037c06980650cae35549498e3b1bba47f496892d31c5e08d401a81bf07a63814722808725aa1eb434880931a8a4a6c719825b043244ca96ac6c703554b4e43192d123fa067c71d9293030e0194042825f22114b4601d803d1a8a48bc6b7517580ca010403c4d5581c2037c8ba80bb0826103c20a91290bba169476a8d5500764a128bac19f22ea2a2475f5175a51e45d45448e72a2eb45d438c879d0d3e061c07080df00ca01d4042825f018e03c48fa80f51bc649366fb924d1c0145d6968928f0572067c0c380e101be03640698065041200d41e98df31d6a399c078808504be45d2968c2b91a7a037c06c8065041e162c8e48a890b3e3b8a967c58b04154ad62a1843c9a7b46fc4318d971b6e2a2607080df10db16742ee48638342067c8df818701c2037c032886d151236446d08db301e2098495f88631a7a031c34f879d0daa473c10a8d95046636640dc820324bb162c2ee8db6a39f037c0698657226e07ec8e78d9890c746fc0cf8a891b4209846c880f110da185430481ed05c601941948d9d042e218c92e4a8980ea2a2495a92c381e247d46f152b5951221b40d0818701c2037c03292c3042e08546f18e0d256a1e1c36592b6a58721b40c392cf04c2456a938c0df01a6195c89b81fb246b473c6ef515b80ca46d43ad86d903f60044002915a951321b40d0818701be034c0328657246a4b3c1309271151246d43ad86d9226e07ec8e78e6ea36b019434586b7236949c691a92cf04c221b40c380df00ca03c40748d41245e4a6c6b48ddf021a44dc8af8140951348d4967826110da061c07080df00ca2a243c386a10dae07ec100800d0b16031c2ee9128951321b454492c324e146968d28200a4e3038406f9270951348d443691bf033e185430481ed05c62a22967c86d033e06840c38065246237ac75e80f100ee1a0c34387ab0f3a1abc3648145259b14740d652c98bd23802963cdf3219237c2961c6cb0d6a061c03281450a3206b295dd2cb04664b2291ac0df019a48d414d821525864aec96392cb8bd238aa91ac2152586038406f92bb258e382491a828f0bb238aa963c233258e4b262f48e72a58f08cc07080df0bb239ca962c7870e0537666ef82331bb14b0e06680df01e203a407a8dd91a8237dc12192c18bde0a6295dc86d0342061c07080df00ca4ad43c386cb24e24ade0c381aa90db067c07080df10da))) (q (ReplayFast.packedGroup 6 0x381495d52e38bb235542f58edf081e3b62970d2d703464b7412f8691233a061c03280c70d361eac39692df1e0a13f489352df9c1a2a2418b80e101be17646aa85df0bd63b7c6f892b51db14b767598ebd219213f475a52d7a42213f47374e0d913a19cc706889d1d7d3836706889d25a5383618b928f113a39cc3488317251e4674706818700ca227496880c70d3a1eb437086bd25ae057296dc3d5079d4b5e0088220a5ab01940a152d38d223752968c25f1ce54b2615c82089c1b2274348818700ca10546ea8f05034a38047068db6a143150c85052c7a4021cc2755c25f002600540b183c304492a26755831715123a428edc06523b54afe25584150cfa0e0a95dd0c91dd547f625591fa9d5747f418b80e101be17643398329251e19ec32c86571d7e2c0c12681bd062e1a446ea818701be036403282091d560ae416583051b6e1c0408891bb8f3a46ea8fec691062e4a3c8ce818701be036403286590bbe227433985f1065219ec8fe824d049e06f48a7820b0b3e0a0c92dcee308223bba8fec6571605379e032803f043201dc343c6870f3a1bb41404d458d36031a44eca89062d19ee96c825b1cb50c5e348818701c2037c032889d1a8a17642ef83170cf636fc6ee8e4f23fa020c0788de7050638ca6f3c67b1bba03c43488dbf01060c5c0c38065113a393c8fe80c70d361eac39680e101be35142ec85df0bd64ad4724467b81be351444e80d300ca195c33d8dfd01e24aec8a98e8d1bce06cc0dc925aa57719ec6a2889d042e454c746525b846a39ba33dc31701c2037c6a285dd0b161a440c380d300ca195c92d867b1b7203c48dc92bb046a00d40d983d31bb2021c6e752bba33a37040dc8dd8a373104c20a91b88cf7496c18b80e101be35142ee858b0bb2061c03280830cf64aec95f8dd90826105496352bf81e603d46f185eb1bed4aee06f80d30cae06cc0dc92d48cf703c4041925b062e038406f8d450bb2177c0c3806522a64aec898867aa577038406f85dd01a6195c20984152526379c0d981b9046a4842949c59b1cfd496e07080df1a8a176410b925d22a603c42f3867b081e3a1a33dc6911a8a49c404180e101be176492e8317030e019433d925aa4e3454c6e1525da592378a92dc0e101be35142ec85df22a6179c95a8e86862f351418b81a324b6098412c91531cf1496e6a28317034638ec12d91531c65351618b81a31a8a48d672982611d7d3516351889d0d22061c06f80d300ca195c7298dd51e0a44a404180c70d361eac34192351ce608d40df8d451c5548d63488dd50106061c0329129018e1a743d686e125a146f68de8eeaa39f1a6c3d5868300f51a8e0788e00862f0c5c3518db69b2b0e3c1cf84cc8d470c5c3488d8f113a36cc06980e10cae037c3518d99046a00d41e98da909fa365c0df8d95042a4afc8ae8083030e019432d85dd0bb2162c8e78dd904b236742f58d911b5a154c2a18ad89bb344fc0fe46a3862e22746d992bf1b2e45743488d8f0106061c07080df00ca09746db85dd0bb2162c6ec81fd0db21d6c35180c7239f03cc07a8d9d0bd636b26ecc21722a6367244ec317034a365c44e82171bb2367244ec317034a365c8ae81a71b42098407080df00ca227492e81fca2bb037c0698657036606e411a8d98913b019418b81a5034e36846cb8d9101e2227413080e101be1b4c3d586e922ba4ae414285df24b545760d283171bb3038406f926f1b6d2276130818722ba473a18bc89d25760c5c0c382bd04c23764032927122bb4a4c36a50c3a18608026ecc215042e0af4130818701c2037c0328de31bb206e418287010f3a1b541018e091c010c5e44e83171bd5454e07080df24dd379e12c80e101be17742ec858b0bbe430c0fe431781be22749698dfd25761a440708db922ba0c5c6f3825904ba378c6ef8e0122a60a3c2ec4de781c2037c06980650cae379c1908de301e638042ee85d90b16177c14286ed0f3a1b540fe91cd24694b5611a8ddea2bb033406f82171bce378c190915ca5a7069c6f5515da5920a6a3cbc7af0f2e17f218bc1112576227407080df00ca196c32c8657062e0ae48ae8df309fa4b4c12c825d1bc6377c700929b0bb235042f58df708060f6455b52d380ca061c93886d90eb61adc940515d830e038406f80d30cae43241e98df1006a12ac11a81471bbe1ad412e915d226d4b460dc8220a59717bc14d52c38e5a10da95dc89d1bb94ade32b8bbe913b227407080df243619ca958c0f124cb019403e526380b604c2757c0651a8b085401f8076913b1a446a2889d1d5e372244ec1871a8a49946de889d1d5e1a4406f80cd1b86498c14c489da4ca061c6a28dbd0d22038406f92b11b86227414785d91ba94ac60c3826100ca4a0435992938f3a1c0418252659a8a1a446df8eaf822249b26a2c13d0d2206a46a28eaea35748043764eaf8d2236fc07881871c270194706c111010635a40ae4d45827a1a440d480f1030e019432d82bd1b920444706817f030235140d5805506521b24365879d0f0e1a1c35987330286127c298853d00f2033406f80d3007e01047098eaf048602b414c83d507ea0fbc2ef8eb908763ad2706c691057a372404191ab01e204f40c380cd01a601947068eb924ca00e401d803f008235447098eaf0156479c1f792b91d6a085c12c840b22654a46897807ca4cb) (q (ReplayFast.packedGroup 6 0x3af473780f30372085c0c98e0d1dbe43041e086e2a1830194063869b0f560e4434192331d9d383620e84111c1a376274dd22b02b719dc775808300ca3bd407a840b02b6038c12a826904e609d41378e8d1c9e3af473782170372064c3744e058ba6177c898415b8cee3bd40ad8e051cde3a6c753c1891bf93a7e10b8285218244da74dc5dd0b1619dc77581610cae3a9c75e831f1d3e3a6c8d0c40b00ca0ccc1bf4ea78bba162c20580f50106019412f80c70d3a1a7c3d6879d0d7a1b8438c8eab1c4e3a6e2cd8ede9c4f01941bf4e058bb219dc0b086590cae023492f8231046a393c01381bf01ca389c148821504a6026c4e2415b8cee3bac77a80d7084e3b7c1998e051d7a056c7378e9b243e468274dc65702c20c6c18f86771dd60ccc20580f50106019474f837f0b1617542ef8e9b04ae3a341908ea69d37102c063869b0d3a1eac3d6872d0dc23a6a74fc2b91dd6102c07a808300ca1c6438d879d0f0e1a7c35a80c704ba393c16b92811ad1056e0b08657063e0ae477a80f50106019492f82351c9e06cc0df8e27042a00fc03d86830f5619b400b815b2415381633b84271dbe0ccc06b840b01ea020c03281931c0a39bc12f80c70d361a7434f87ab0f5a1e7439686e10e320dfc2c585d50bbe3a6e21c8223877e088a702c0650cae497c11a8e4f037e09847028e269c1b162c6f3c5e70ba519de706842d1bce09bc139826904aa038c06a84fd032a020c74f90c9079e453c1e9832d259e352c22680650ba6162c33b8e411cfe085c74d467780ca105433b92689a9703cc0748d4aa4d3019493452cf89fa065404180650d22395c9088e2f01d200ec20a821723253a7e137827304d2095407180651cce3a0c72280f3042e179c74d46df80f61a0c3d586df04413a6e0dc85d30b1614946ec4e0d9bce09d412a80e301aa13f470692dd1d6a3ae41e783d307aa0cb48c14e0d9bce09cc134825501c6035427e8195010601947068e9b21920f3c1e983d5065a0ce474f858b0ba6177c9678e491d0e3b64764821701e610540209192a59f0654041806501ea103c8edc0c70d361eac8b0c72d08713a7e0ca80831d3e39247438ed9042e03cc20a91da9d3f0654041806501ea103c8c18e411cfe06e410b8dd89d3701947738e831c8a03d420781b9042e1ba60638dd90d36162c3d585d30dd24b9a6f3d22b1bce486a710c1610cae0c7c15c8e830b3a095c72281b922c1386687383212249379e6f384fd0cb6182432b8613084e108c76a8e9f09a635a4255851b0aa62f826f3d22b02c2196c32c8e0d04be3a6c04790c908460f3c1e985d90bba0f5401a802900420cb419c85df01ca101c073809f01fe16742d481e51c4238646f38e7e9d37383412f92cf09fa065404180651ad23b9c08880f5081e45f2706c4fd032a020c7068e9b011e108c01483d2a59f058432c865700de4b3c20e85d90bd64b4c97580e50112093c41d52eb85fe196432b810106524ba61278b02a5c3023c97083cea5a7196432b808d046208d407281bf25a54b3e037819501060584032865b0cb23a6c12f92cf011e432421183cf07a603942ec85dd07aa00d4010832d0672039c2ef8407013e03fc2ce85a903ca388476c8e411cfe103c10b91309c4306540418065082a460c7108e491d0e085489852cf89fa065404180651dce03d420780c70d361a7c3d5879d0e5a1c6496785d90bba177c2c592e90b363b52974c40f01ea019421e851907054b3e04184fd1dce03d40ca8065081e031c34f879d0e321a743d686e100de109c76a822100ca06cc00a81b906fe4b3c7224e9b89fa06540418e0d249a3a6c9084e0d9dce103c70652e78bbe0a12972c02901c9487e90f8ea6a4173bd4041840b25ca39bc12e920aa5cb3bd420583bb0106056432d865922c63a3494d8d5d080606041ec89c8a5c716c42ee4e9f9d6a09d474f52e188aa039274fd21f1d3d4b4e0808252a49b195c914c08d04de08d401a842307a5383603286571cce3b9c046925f04de03d47064e9b882a13f404180651d3610b420e91cf1cce377c348808f079e03c401d83d523c2095412d83170bb1473e20e826f24513a6e20a84fd0106058432d86590cae384c0478423079e0f4c1ea8035065a0ce420380911d36460c348826f0469460e04180f523053a6e32b825504b6039411a80ff1cad384e03286571be6399c078808d24be09bc706c2351c8a06fc1308e1d1c0b031c10a803f239d2a2678284ab1b6d22766b0914f1df11a467378d471cd213f48a78e66862f395c2f58e6882c3493418b869101c2037c70681611b9a35549694161830e05840d2889d1c2506a69478e7282c30c5c0b08e9b01be0384706867325c1058618b8a891c1a38140d48691251e46740c3806502c2031a96fc065000e01e20b0c69d0f5a1af48ce818702c13a6e18b8a891c1a3814348928f233a061c07080df00ca4b7c74d873503461c1c97092bb8d4a031a6b4cdb309fa36a20d4c317030e038406f81a9034a35a46aa8e139b6e384c7004d69834a38343488317251e46740c380651be2369c95d81111ad14b86970825f1d66355475f52e1a51e396c7318d5525a14aee6d3811102b9448e9688ebe83531a4495d81a90ce63a6e54483170d2206a48918e0d01c2037c6aa8e9aa5770c5c5448e0d1c0a4a3c9704e0581c2037c97191291dbe) (ReplayFast.packedGroup 6 0x97c041816100ca39247438ec90372085c020807b0d061eac33686d3002e44dc08882b9029e36b26b7c08f02b610840b08537079e112c77c4691811e0f4c19c8029079e19641328e9b01ca03fc85542258446023c0ad842107a6058429b83cf07aa0cb429d849f012e097c041819300ca031c34d87ab0e5a1a7c3ce871923aa1a3c29e8437241d088e0c9815b010605840328223081214ec24f82250d223b548e18da90222050c359879d0d7e05726aac2731aa91a460ad8223044a058420485370a7a064c32b840b077a0f045e98e130d2235bc35787ab22f23802348c2730d21384e32b816108120bfc30a86091c264a6492d8eab1ca6470c15e82e316f9384e17f865706522f1a348c5d90bba11442cd8ed8844b058420485370a7a064c03283790822103492d8ee7245637cc13482731d06391410b923d00f9088e111809704be020c0c98065018e1a7c3ce86b302b605842c6853b093e35bc69e8e13044a1a4476a91c31b5135be0b0858d0a76127c0328eab0222050a21dc5df087908960ad81610b1a14dc29e853b093e025c12f808303260194063869f0f3a1acc34e87ad0dc21a6c3d5872d0a2e384c0dc8225077e1a447558d6f1d9e174c2ef843b08ae47ac6d64ecf80ca162c6ec8217252535be1348d6e9d573b8c8e18db68d23064c04186909adf163417f81610c2a182432b926f1dc601cc8e18d6f05c636dc15e88608b1b10942148ee28447056c2c682231c1b3bbc704c4291a7b09cc436458d9a7a025c12f808303260194063869f0f3a1b5434e87ad0dc2056c28b8e091c8a3a0c0dc8217044a47342b185bd0b1a1dfe3bf87af0f6a199269ec09704be020c0c98065018e1a6c3d5872d02b60584706826504463bbc21485d9245614dc2ef8ee7062f14f421e4223812e097c041819300ca031c34f879d0e321a743d686e10d7a1a6c3d5872d02b63aac69e8223062d38360ad8e091a963bba704c09704be020c0c98065018e1a7c3ce87190d3a1eb437086bd0d361eac396815b1d5634f40b08065062e0df41df849f044a14ec0dc84291ca534f60b080651c12227620d84291df10c5e032837d1a7a10da04bc19302b6020c32b83170776023c21083cf07a60f5401a83391c1a3b7c92f924d046a098c893840d1da6227476780412506025a76fc08f0842058429b83cf07764844206844b1cd13836210808f07a60ce401a82ff00ca195c706925f249a08d491a82631dbd4756032837c9c1b058421085370a7a023c1e9832d079e0f541dd80652422475438a87190f561e74396869f086e031c73482551c1a4b428eac16100ca3822709c16100ca39048e184251b2e14ec088849f0285382629d849f06f935be32d84250a7614dc07284b5020e155a6b0c41b0a750c5e0ad831705fe058430a86090cae39cc777808d24be394c6b0925b0782470c1718db7057a2df26b0ce73011a497c72982ff246a064c041816100ca031c34d869f0f561e7434187191ade3a4410b8d611dc6470c2128db70a76044415e849f23f53586199808d02c2019432b837d00f6127c01d803f0a76358471580e323a935be34f879d0daa39cc046925f1ca60bfc91a816100ca195c6b78263042a06d411a81fb004e00c415c82bd029e36da18bc1930106058403284290a6e14f4704928f04e635542ec8e63239e177c70987150e321eac3ce872d0d3e10f4063825b062d38260b084290326352c8608e09239e470c90f8e2f1cae3664928c21724670af48ad51cfa4663b54731840b239e3b62919c411081a399c8e78ee6a183096c1308e329c1305846a584290326020c03280c70d3e1e7438c86d51c2648cc73190c104de3822919c4290a76127c0c980832386487c71786911b31487e137859b0bb9430603286571c82398c73f808d04de08d410b81b303f9384e0b084290a76127c03292511c25352e21492988d23044415e91fa8cef098c94d415b82b63c14348815b0cee1b8c0ca80832182352a906c44f01c9352e894825f00ca031c34f879d0e321a6c3d5872d0d1e43247718d4b011e227477c841725b64832905c0d10535460e6fb8e9b811e3a6a860c0e901ea2272853c0c71d7f1a743d686e104413a6e20b810725ca0f4a6a5c065011e148c28d837d086e0cb41ea83d08d23056c34886e38ce63afa348c677011e056c89481950106019437180e304aa0f3c1e983d5065a0ce46a5928f04ca4b5c72f8e572306010407991df0d21352e33b86e301c6095474d8263214e03cc07a8d4b229e3a1a853c15b0cee023c1e983392252065404180651dbf031c34d87ab0d063b3e0328e531d223b4c10b92329d37056c73946e38cee056c74d81a90dc53a6e04781610cae039c07980e901ea1a4411a802701ca105c743929b1ab11b8e0ad82ff246a19dc894819501060194063869b0f561a3c047808302c2195c7398235006a06fc1e88e2b07aa429c01f80971ac119de27e8eef02b7020c0b080650cee056c04790c908460f3c92683d31dbe0f54737832d06723b3c02086e31dea453c6ae80e91c1a095413482731d1a393c0dc82170dbd3836047842307a600a497085d88dc7020c03280f5081a1b8c12a826904e609d47468e4f1d7a085c0c991928dc7103407a85d90bba177c2c584392146389a0adc67701060194775815b083a3a6c12a826904e609d41378e8d1c9e)))) (q (q (ReplayFast.packedGroup 6 0x22c0b88175004a04548b080972482372491880650812108c21484271d6a3af4759833325f50896134822524dd2f7e32d8659011602240478d3f080622046e74225844a493c04b86090cae184c2148427238e47f46e892e5237e2f7c6d651c7812e10a497784270812037406b924f078609a40b080650cae471c6e6808504be46fc0ba80c71b4e042c34f879d0d66050498182bd1c8147f604b8429084e108c11286090cae184c8fe8dcf1dd646fc6d48bdf89a612ac5ef51fda3fa4a3c04b842925de102406e80d7249e0f0c134816100ca195c97e91bf02ea00c4085820b0b16468433e871b04be1e1c7378d990d6a4bd297ed1fd251e025c21492ef0812493c1e182691b82097c97e51fd812e10a497784230812035c92783c304d2058432b93011c8a4bc46e78eeb04c202148fe5301812e10a4977840901ae09a40b08657260205d40188235260a097c983c2611c5d4c1692783c304d24bf2980c09708524bbc204924f078609a46df826125fb0a1433e4225a49e0f0c134809702c2196c32b82251b92022c0b88175004a04548b0809724823724918924b00ca10242118429084e3ad475e92fd1d654bfe045817102ea009408a9161a6020392112d24f0786089494c43c381e203d46fb4225812e10a497784270846102406e80d7044a097c042924f04d205840328657018e1a7c3ce86b307864c0c8b08dd125ca46fc0ba92ff1b594c0e04b816100ca195c6e691bf02ea369c018810b02820ae492c5161812e0584032865722c2373c77591bf02ea36a497fc10b25eb12ac0a143c3844a021412f809708524bbc2048065018e1a743d68671084e108c06b924f04d20f0c97992f51dcd0f0e04280972496058403286571b9a390476a817503720f0c0858115002e00f46bf52f3812e10a497784230812035c0b0865722c2373c7758e4523fb46fc0ba8da902161a4615e91fc844b493c134809702c2196c32b822525e64a3c7348dc10d22022c0b88175022a4bfc6b7930181fe061297fc0971b8246fc6cc8657011605840ba81151ae200f49258065084610a421392f11cde471c97ec3c325f712ac03c92f986fa4bde8c28682a5e74a641128269012e035c2118429084e4bcc8e392f125de098497a422581d203d411252f5810e1024134809700ca031c34f879d0e3245846e892e5050a46fc8e48daca38f025c0b086571b9a471c73152f3812e058432b8dbf238e38ba978c09702c2195c6e78e67238f471c0ba5161a4960efc8b052ef832e066c6d991bf1ba5458604380650cfa031c2c5869b0baa1eac2ef91608cfb0194043867d2341025e04b8657128d3a7e0328e9ea5db3a0c2098e8ca4bf39cc046925f1ca60ca410b8aa6a5d71024926921f239d45b6032821722d94b9e24f853aa4d30ca495b5223857a2de2702cecf1c0946f60f59234a2db038c06b8657046a06cc8b64e33a446097471946918812103420591bd224e14dc6aa86911da93b66934841d084e3b62972c429083a3bd2970c53b0a6e4b6e27584ce91030f644404beb8cae2fac28e8bdea5af064c37152d38326065475e51a5a34a031a753c1951d4d4b3e12e9136a537041c91552699dc6106477c522d8f5a1c82915c08d04c603921e7c08f079d46f6207840b2379483e32b808d0462460e14880e4a2f33804709c54317d521b638b87190f5a1e74390869f078a031c1ec825d1aa219dc72d42858b16461a111c0dd02a2056e0c980830216058a04bc1610cae056c04b822301ce03c407980e901ea37ac6f18d4104ce0c6c0448df70642106c709422384460a148bc827110da19ca142d183050a088c04b86e3253245e48f58e491d0e096438f51eba45a1b8a8bcc15b012e088c0b0853b0a6e0a1429e849f1d6637ac8e181891b42044496a90c38d5e1eac8bc4edf818e469c0a1471f82c2019432b8275063e17642ee82b90bbe162c2cd92931c82085c86142858446025c1428d3d0dc51b7e063869b0d3e1eac3ce86830e3201e4003837c850b025c37182231dbe1b7c38f91eb0822056c0b0853b093e14dc04b828501aa09d475c8eb508960f3a142c71f00ca17642ee85df0b16179c7248e87241e085c14283808e3f09542ec85e71c92096474342858e3e0a1438386f0a41f0cb41998ec31dcd47ae76f815b02c2088c29d849f010601948f580c70d361a7c3d5879d0d061c641be832d000e0ccc761807b1d06085c72251eb812e062490d82751bd51b7e0ad8161044614dc29e853b093e025c03291eb0dc609cc36f51eb9dbe056c0b082230a6e14f429d849f012e1b8c8eac40d00ca1b7c12a827504de396c71d8e790372085c8ea837d065a0ccc7618eb4a3ab1c5438e87ab0eb61cb436c843d03fa177c2c585d2a307088c0ad81610a7614dc216865b214713ac2ab46df881a17642ee85df0b161b7a76fc223012e4a643714ec984ce460a761c08f07a5384e89280e48dbf0e0c851843c8447025c0ad84290dc5025e04b80f101e6378c11186de9adf01c413280e48dbf4a6470042259ab219dc7344223812e03d444e815a812f056c04b825f04460eec21082250dbe34f489346df811e056c21083d30672432476180831c8235bc94c8e7f042e06e402080650dbd35be1dd9126844b08940ad82230842025c2068d6f1a7a023c21083d306720cb4019802902c214dc1e792990896) (q (ReplayFast.packedGroup 6 0x1f4351928f22c2195c045816102ea0454112871524964b44032808700f2031c1e0832912b501e634d87ab0d06019403c8d8c8d4701f48b091bf1aca089403e8a89246a458438a91bf0d4635c48e046a380fa48d41128a8922c2022c8df87150cae05840ba803102161ba492586a3043e35d474883c124bd35d60438657011605840ba810b0e2a46fc03292308d47195c045816102ea045408591bf1da61a8a544c07d044a2a249479161237e1c5497e91610cae022c0b08175022a4b441bc925b00ca35d46c08e669aeb4b440328087018e1a6c3d586c503563802544c07d22c246fc6b2822500fa48d48b08657011605840ba810b006218248df871506f2184c37492e100fa48d48b08d7506f2496c5444d75810e3bba374c65701c608d4903407d9afe34f403e8d7f044a1ba48df8d65044a35fc03e86e9011646fc0b087150cae05d4702826f021643040328d750a76127c6c28e2f1b2e391404281430d6a1e1c3508e41018d36166bf81611aea14ec24f8537044a01f4374808b237e1c5432b81750216430432d8d850ba6365410b8da7096a367622b85569b2b3a0c95c8d9d010e47ec22b840b1d0d36166bf81611aea14ec24f822500fa1ba404591bf0e2a195c0ba8e0504de042c86080650b16365410b8d85239a02140dc86d91d9e1d6c35b8e411b52395e15e81469c83089492583c124d1365611292929aeb08946bf807d0dd2022c8df81610cae05d401280331aea39042cd8d949aeb08946bf807d0dd2022c8df81610e2a195c0ba80251c0a09bc0858033218235d410b8d851b4e365472b92331b51369e9198da69b2b18243098d949caf06e404280650b163b3c8e684130db236cc3ad82bd236935d61128e831cfe4ae46ce92ed010e47ec6ba849f071d381686085dd0b364a4c7208d6524a2369a6c2d2331b3135d672b92ed03723b3a374d0c1012e05846e18dcf1b9a36fc07982170dd214ec2628d8f032e48ca374c0971b9a487c6e081b9010e370c10b80f300ca4bbc6e991b91c0901f66bf8d3d1afe01f48df8d65044a1c54860921b04de1ba47418d719c8a49446d44d65832e06346c8471581e203cc6f146e98666104404390c10cae022c0b08175021646fc03280c70d361a7434f87ab0f5a1e7434186710d661b5437487151b2e47e40a147158cae022c0b08175022a042c8df80650372005c01e8d751aca085c15e91368dd3195c045816102ea045472b8d7123e238ba03ecd7f012e373c69e83330822089404b8dc301e636fc10b86e902c214ec24f806506fa1c543d5868300f91ba604b8dbf042e486c1378dc103721044043825b01e6019497786e89aff089404b816100ca195c06b80dd01c6102420e8429084e0f0c9778e9b237e05d4018810b022a08d433d8d851cfe3b546d38d7f010e031c34d869f0f561e7434186b323e205049648e409b0b089432b80e301ae058474d8175006203746c28f018b3a082a33dd2d90cf6395a03cc03d00f1361632b80e301ae05841128e9b02ea00c411a8115021646fc04b842925de10741e1840900ca43048d38085018e1a6c3d586831e020f0c7248d8523e23a1a780c2252182025c21492ef083a0f0c32b80e301ae058474d8175006208d48df810b234e021497992689d37025c21492ef083a0f0c213840901c601946e18dcf1ba2374c6e6825b010e19f4063858b0d3617543d585df0e5a4ad46dc4225844a1b8c11281611d363c0413291c722c13c0696d8225246a3a6c0b0865722c2022c8df8175238e042c08a91291da7058429d8db71b1a3b8c0cb803d096a47f478086af0f561a9c0958481072a3b4a894c2630d47025c9778657011605840ba810b237e01947398f0523fa021489486b50f0e1a8435180c6a5b73a6c0b092f10a7614dc1bc82250c12184c8b091bf25b54bc61128e9b012e0584978808f07a600cc8878dd4a5e308941bc92351d36058492d9161238e098c73980851513195c045816102ea042c8df809725de36dc5448e53057a1a8c8fd51c78cb6195c97f4e9b9d3603741129161237e195c06b816102ea00c408592590572471a908c08523f5471e6db926d1c0146ee6cc926d1bbd3a6e8dd889d044a46ec0718161238e3a6c77c51c7812e4bbc112923501c6035c0b0865722c246fc0ba8031021608d43519206a377102407180dd01ae089404b816100ca195c07a91c70b1a4bbc978928f25a245848df81750062042c10592f5077643249088da7010a031c92c869f057246ea97ac42d071610aa978c097238e16349778225246a03d420480e301ae0584032865722c246fc0ba8031021608d490383bb219248447208da7010a0af48d152078812019497a91a78812038c06b806525e238bc6cc8087057a031c8d39206a38f038c06e80d7044a058432b9161237e05d40188115046a4b4497d820b0b16471c21092fd01ea102407180d700ca19f49788d819b024426042803d2211471e11291c722c14bee32b80e301ae05840ba8031046a042c8df92fb25fb065c6db52fba5a203d420480651ce64bd60429231818e1a7c3ce86b323fb394c0328db7057a05028e3c3790cae038c06b816102ea00c411a92d1006603d42168409012e0194977842b07a20f547828e73010a031c34d87ab0e5a10dc2a18e00a2c3025c6ea4225812e058432d865704d2493c1e182251b92) (ReplayFast.packedGroup 6 0x1824171807d233a184c8e892991a96102426983c31d6a38ec7598ebd1b423ae419984ab09fa2e6c56781f5070a088c43643c39a964a6492786130c12134c20491d10cb6154c36c8d690da604447228ed51dd60f0c34846d98cae2de45f58e4f057a36ca369c40909fa35a46fe92e5022203e48be46bd8c2a182417180790cae343467e8d1d213a488a05ec403077e219a03dc07b1baa02f435e43d39e0a196c1e946bd844a3bbc32d86ad0a6e14ec25b86af876a155a356c65b1e0a13f41da83d38aa61ab477c40bd80f6467405e822507a6470c20d807d1df247442048e531c0206e407c90a687a70f4c1bc84191dde196c2a98f0509fa3b64356c65722f10f4e1da842a844b01e469b407ba49e01f41128dd11b7203e403d9298844b4a64927807d085201ec1e182251bfa03e497243c39dce03e46f942258cae13f44a342239d7203e46f5416180f2341407c8d2a817b39cc03792991cce493c734840b1c5e01a403c8d1100fa46742148427017a031c0778d4702b701348b440bd9cce398c1998dc11cde13f420580791a22467434e87ad0e420f141eb83d91cbe351c029916880fb01f412f825d1c7501f69838e5a80f7109c8e884290812493c8ce80c70d361a7434f86a10f561eb43ce87870e5a1af436a870300fa01ea04bc269253901f621480d100de01e403e82b9012e02f4680409781a201bc03c80971a3a02f603f801d029d025e068806f00f2053c00e815b00fe427203ec305084e47442148409249e38ec75c8ebd04d209e40dc82030b1617542ef92b524b901ee35087870eb21a743d686bd0812396c7338dc11cd239bc6ef84fd0a8614ac24f822280f301e403d81610cae09c418f82c706360cac03e807900f6058432b8271063e0ae48e38225085219ca03ec0790dd201ee03c81610cae02f4047807b02ea00cc1e980e308420c7c15c822480f702f4047807b00fa02cc0608079012e058432b8dbf1b860f0c6e0826d063e08d415c803522da0f4a1e1c07b012e370c6df80bd00f219cc03e80b3018201e40b0865704ea108c18f85d90572177c74f40bd80f2058432b80bd011605d401891c5017a01e41e186728d471e1c35643c380f248740b0817100f601f405980c105fe196c32b8275063e0ae490a8185226a089421491eb0a6e14ec2ec871f0a7a127c2ef91d51d3e3922112c657011605840ba810b237e01f4112926d033237f2112cd91031e36ca05ec07b00fa02cc0608079012e058403286571b7e370c10b80bd011a09b411a831f0366465205ec217012e373c03e80b3018201e40b0865722c2370413a831f05723a7c05e85df0db217642ea875b083a109c2c5871d1ba246846e6407d80f208941e1807d0d4619ca1e1c07902c203c407a8ec90e2901f6112808f02c2195c03e817500660f4c0718409084646f4369407d844a01ec03c80971b7e370c12c807d0ce5089603c822507861c549278672844b01e411281610cae09c418f82d7058e0c6c94786af0656195c544816102e201e490e831b2496196c8e381850ce6251c488924f0852029c14785531282254491389489513195c03c81610636025c8b08dc104ae370c9278a890bb23864147883a951337446dc8d8f0cb6182432b86130852109c6e984d30aa64b346e646af80f208940b0865704e20c7c163831b15120cac32b808b02c205d4085803100f209c418f82d705724a3c0388065238e46ec0688409010a45dc06386af1b212a2603c82250dd3058432b8271063e0b1c04b8dc6844b01e430a8609044a1ba48df87150dd749f4959832105bd1ba607880971b71089603c81610c2a182432b822504aa0c6c18f82b90dd2022c8df817505be00c40858321046a38cc8dd46e98cae01e40b082550636025c6df82590dd6370a112c07902c2195c112808b02ea00c48e280790ce61ba42048657044a022c0b08175021601e48df807b04ea177418f82b923761c7c2088e211b511ba603c8225248a1b4e32b808b02c205d40858031237e01e4032831f046a0ae48dd8085018e1a6c34f87ab0f3a1b1435981ab02823642112c07b00f20bfc04b8dc31b9e36fc112840b23d63742112c217012e373c043916280f701e404b81610c2a182432b826706360c7c190923f05bd01e604b81610cae01e46e4808b02ea00cc03d8eb507a6108c371407b812e01e49208dc90cae022c0b081750216009401882250e2a021c03d8e3b251e19ec37182730da61ba40cc8e091d791ba603286af018d1b4e20484111aaa3aca357c0650d3e1e7435992c9028101ee04b8079248201ec0c58dea80f7089403c8e79012e49046e48657011605840ba81151af21c548f886830f561abc34d8259010e042c03280c702861024209849f0a763af203cc225012e01e403d928f0cf61a8c369818d1aca46fc6dc46d3811e058432b916102ea1c54019811507a610240328e7322123632351c4231a7901ee03c90c9044a025c0b080650d4602cc06192ef084214ec7618d65093e0cb419c91bf1b96370c6e68dbf0082085c97c807a8d47089403c90c100fa023c0b086570d4605d401983d325f6105c77c46a3a182458403ed0c9012e05840328423249a3b0c0198339221e372c6e18dcd1b7e46746e0804101e6085c03d86830f561a6c36980c7239a10342c58de71ba101e603e9161237e4bf403e8a89224e))) (q (ReplayFast.packedGroup 6 0x3c020d4c2650b3a461a029c1a9065201ec0298e0d10d9014e03d81a90652088413b805305051a760de81e6850701c4141427780f606a4194822104ee014c374807100fe196c06680d10da509de03d81a90652088403882770506014e32d86590cae01348cf8053080a282c50983bf14090a0e082807e84ef01ec13981a90652088494780710cb6196469e80d701a21c7c026859d04160ebc0de83fd10cd088636c8e09044906a60d482830dc506a6141807b044a06a411091511c0108862f78276835301ec947919d050608940c99123035209dc11083a324b6031c0358ee284430994038869d0f5a1b8411081b30b62082a35ec38d099d0a0e03d8265050610a493746ad8d5a37dc0778d408d5b03e40758d5887a701e468881611a56348c12f840b00d60ccc8ec428380f60a0c77780791a4e040c7758df300e2196c32b924f0aa63b9c2a1807f233e2832141c07b050608940818265251e196435a83d30d5a094496046ad820646621e9c3d31e090a0e03d924f05061ab21e1c4271aa90a0e2f482778d6a040c132928f00e2196414c914904a101ee13b8dcf00f637248608dc31b720f0c6ea8dc91b7e0a0c2058702850703dc0c68069010e031c34f879d0e321af414147038e063742141c0f7031a01a41414813811a425a35ec4290bbe17642e980df0b16166c29d86bd1b990f0e03d8277065201e468083b507851c0e03c83b51a010f0e6e98db900f234040368dcf2496196c32c8dd10aa6150c61383bf180e056c201427784ee01ec75a86e31d2a01e468e83c3076a1c0a390c26f0bb91c5629881a5099d1c0e214832910de196c30a86090a6e14ec2ab84ed096e0b8c17646bd893e472a1e1c3c300f20ed468e43c39bd63af427e83290cb63ae42a983c2878310942d342778d7a3bbc13b807b0d7a1c540d2832921823a4470092b70326020c07b923b078236dc03380c70d421e1c38181931ca60af418246e98cae2efc27e8f0484ef1af4777807b06521af413b8e910e2a1ba439080790dca3412390d0c11ca601a407b819301061c8429b853b093e204c36486cb0f3a1e1c35986a1018e104475581111cad204e29e81ae8e4301a4046865701c62274118823d225a084c71546e9a182196c0c086e901c614dc29e8e010326020c07b881310c11c5603d86bd0e2a1b9411247158652196c0c087151e091ba604686590cae4624118427780f61af48608193010609dc7488721044a01b4438808901fa039420d842523a239cc77c86e90d3a1eb437082210372394a438c07b0652196c0c08659049e277a35ec6bd0cae09bc0468235037e087c03d90c10326020c4388e451d0638746f98069042603dc975913290e301ec35e826f10e2038490d48718cb202341378657046208d40df8253004e007c10f90c10326020c03c92eb10e210a407280fd10ea3452438c3292182064c041887122d221d603c8d0d23ea481489d487180f2196c68a8de31d1a03f427e80e5083a154c1e18e868d7b1af4070886f81be486a35ec07b0d7a01e4693865b065221b421485370a7613ac357486d8cae2efc32d8eeb0a46146c5de8bc109d6154235ec07b06521af420e87210a6e195c5e38bbf077e112c5dc4867849a02b2430c1af144e287c36583c124a9217e35080c68e4301ec19486d90dca1c7e32c865725d11c5627e8a1e8db301e432b909d177d1af635e807b0cb6195c1948bbf09fa1b6472746e9881647da372c04d00da45a235ec07b2182196c19486bd0db310a4369c537214614ea35ec0690326020c35e81b91d7e1b4c7438df71dea03dc95e46d38816031c07d80f91bc51af632d85531bbe39bc73484fd0787150c613407b80f60f0c6ea827924e11ad602890ce87a713f41e946ad8cb6154c03c8657213a34cc6958e131a090f0e03d80e125321b8c1e1807b01c24a64348c079076a34da1e1c07b01c24a64777807b01c24a6430486150d220b8c1e1469180f6038494c81a50d5a08922c6c1070832039205ec10700fb106c072407b80fa195c03d808d04c608d41128103070901f632b807b011a098c11a8079017a034403e83851a0101f603d80bd084e034432b808d04c608d403c807d070a347205ec657011a098c11a8027241e176203ec08300fa493c03d86770466087c8e891cf017a4a640688657011a098c1c28234817b01e405e8d26870b009c111c01f00fd02f603c8d0d1a56342467a8261008a0f6407791de80f701ec03e92d71ba901f603e8dc91a964bba03ecd4b25a501ee8ce807b017a375411183850dc63bbc1bc86150c120b8c03e86910cae217c5bc84fd1b6e04447298f050b1a06e429d849f028e1ad43c386e504410e1605e86e3017a3bbc05e8dd50c2a182403d82e3070a1af420d83c28d7b182430992e08787195c1e1869116f10f0e11283c30d23394c15e8db68787196c32c865716fa0efc5ba83af07f90e1635686bc844739cc05ec6150c1201ec17180790cb61964134924f0446492c6e48dcf1a0236fc6c78dd100da040c15e8385084e039404480bd17bd0e166df8d8f057a182432b86131a9637342698dd309562dda111c26900f6088c0398379084e17741c2838d0a750e1692782690c2a1824171865b0cb21af408180e50112100c1c28eb525ba3ae44408d50870b195c430887110ea21bc6b483bf057a3912111d24f0c2a) (q (ReplayFast.packedGroup 6 0xcdc0af4beb857247ea5efc2490cc507a685b81e896fb480403b4b7980a242b25bbc32f06fd2a2613a831c945b1d3c27f4a05a406218a44ec58703c5220608083f501590cf619e833b0c390fee02b824907f602b243ac07722b2205a438c04f215921be09b8511030121b60a8864505b50b86019815085b30b6430782e090cf01a46ec47b380d2469233ec4110cf919be035866e8f5f062c8cb47ad81ea10da3d5c40f25691e9620991c88f3b0204942479b80b643123ccc65721a105d60c581748b1b01cc2c6479583164b523c8c18b1b791e1e2068e268f0701e484e407780ca01da0aec08302b907ee03481fa82c7020c0b1438180d60e021bfc06b06fd024e0408092878f021c1e3437d80d60df21c1c06b070507fe03481fe840701a410141fd80d207f2100c0690401051e03381468287019c0a1414580ce05120a0c06702810f1604383c4812b020404a4099810202621efc43107bd1df603791b08ef31e943cc476d8f4a1de23a1c7a50e851bf63d286fc8ecf1e943b647278f5e1c9a33ac79d0ce91d263ce87488d571e7435547098f563512336c7ab0cd91be638486f88ecb1d9c3b247578ece1d5a39fc7670e7d1cae3b3872a8ef71e443c147758f221dea394c7910e511dbe3c8876e8cf31ecc33c475b8f661df23a6c7b30ee91c1e383874c8e6b1c1c39a47138e0e1c4a368c75b0da11d663c387588e971e1c3a546cb8f0e1b2a338c7ad0ce11c363d6870c8d9f1eb436745fd8f3617f233cc7950bf9005e33c80168ceb19d400b46718ce2005a336c66d002d218603492ce902f0444033918c871f06241c7480d80e24962391c63d22091c7e04690e28e33016c86540af811202ba056c089015908260388208879b023c1e643d1811e0f42108c07104210836038820c841701c4105420f80e2083a11ac08d046908b6046822c845f02341174231811a08c217cc65705f1125e3118496829f01bc0a7415580de05520abc06f02ad02ae04480aa81530224054415380de054a0a8c06f02a116263108588893b188c24e44998c46126224ac6230929126e311849a8cab187c32a42fb8cae0bea17bc65705ed1c16045908282df022c0b7416d811605b2022c3bb00891c0e04687028e0301e48ff46eb80e241f2370c0791a651b6603c8d2e8d7701e469546b380f2349a356c0791a451a9603c8d148d4301e4686469f80f2342234dc0791a0919ee03c8cfc8cef01e4680438f8106043c0ae42858b9e0932141c25b01ee09fa119d1b30dc1088e2e783fc83d7064c03482bd250105c602a813082bf01cc1c7415ba3521c02063c75b0e09011602986150c1201148df86ea808b014c022867300a6099c32b9153063d01fe28e8b44808b014c022912502e2040c03f808d04461c0a03fc171008a031c03f865b0302195c50940c780a644940ad407f80a601fc6a5867280ff196c0c0865900fe36e46e98dd51a7e493c2018dd10aa6150c1ec8a2c80ff014c32b82670c12185402282df03460c6c03f865b0302031c27e8816818f035c0af8f0480ff014c75381710206182430a804505be068c8928267010e0394204807f1bba37f46ef8d4100d2097427e81eb249e109c3568df71be2031c1ec83330d4a0f140b9c7070e4501fe02981710c12185402282df0346449403f865b0302195c505407f84ce040c0728409010e13f41df8e4f1cde3574034825d01d6478401c807e82e30114369415f8bb20a3c406407b889a0ff2022c2b902e2014c32b826706420c6c0d380cd01b2034c95791f3010e01ec11986770e06007c03f80791a02341484e8d0919ea044402280eb0126057c34787ab0d7501ee32b805304ce0c8418d80cd255e47cc069807b052a03648a486590d6a094203dc0791a1a344412e807a82e3014c32b826706420c6c0d380e1255e47cc1428d971b2245746d9841302e2014c957865704ce0c8418d81a71b1e35a432d86770302287a0b8c0871b3236dc12e924f0bba36b42c580f9227e080a029c05302e605c4369417380a601e438c805300f21b640b98283251e19ec194805302e2021c8df80791a2a47d467e8d0500ce065c38f8cf9021a1a840d08d330826031c34d869f0f561e7436286b30362050c28c92b68d4301e48df8cfd00ce021c0d586c90d961e743c386b30d42050c063849f0812104c29d8d328e3f196432b922f25d11c660b88d1c8db305c4693428380a646fc30a860905c605cc19482e682e30a0c36c806d0cb601fc8b480cd02e10a0e08a9253221d05d6086814082e70a0c029817300f2347436c8071219905ce141807100a605d4081817287a700cc1bb41758506014c03c8d271a6e01e4682818d010e099494780710116195c1e1924f07a6162c2ee820b01c200c40ba47038cae49ca369c0791a310a0e029828300f21b4c68e46e9822a00da36cc04f0116196c32b925682e306140b8428380a61b4c14146d583ae424a369c10300da05ce045865b0cae01fc8a4801d009e05ca142c06700d2365a141d1bf011601e46868d271a0a33f4130818d057a01ee69b808700d201e432b8269249e34ac0b0840b018e1a7c3ce86d500f6080c0d981b9046a344203dc2690509014e03d80531baa0a0c9478dc91b7206346e0825f1b8603dc6e183c31b9a01ac139928f233a167490c428380a601ec0d48dd484ef06f4139822180e2) (ReplayFast.packedGroup 6 0x4a662db81e6a2bf14e479f41478406457c0a352938b661fe2947c1f50ff1214e0eb88529fd7085c10a8feaa50b1a2438d92df06f937560c68dd4a5030964433466f8cde07f293ec6170c36073a939c19d09760542938c137026249be2888494a4d70dfc06281fca4d310dc5becb7d0e61497e2cf9178a4bb034406785dca4b70fbc92cc3390799495e8818208a4ab13f40b1469784ae1a5a928c475249b0d1c30e524b803e04c2923c25d0405491608f84c102ad490691b861ca47f13ac2a7912d211148ee2298552a47306046e68115221948de2118347079948d63bd8754a4630544171522f80e2082c01680e4a44f1e843b58578a447195c331521f88de191430e521b89ea441a90cc5f9056d48562ae8578a40f14342a9477f8a36481c2fb85f50efe16f2907c67304ea1752903c51b213a47e22bfc5f708fe15fa901c18102fe015405651ff8e561dc28fec64509913af62ae8ebd0b7947e628d84fea3ef44fc8f9c55d0ed21d6c2de51f18ac616f28f5c5cf014e093a8f4c35d06da00da1e9c01d07a5478619282790bc5477e3b3878ca3b31d0425751d589de465a8e9c4ed232d0fde1fb8174a3a3112c2ab51cfa10a199a8e6c5fd23971cfc24151c9811200ac00d808b026e060a8e3c5c50cc547162898402a38713c424a51c18cc2093a8dec089011646f235ec6410d7946fe2ae857aa37b14340c0481190de20428ddc3bf0b7946e61df84fea36b0efc2e1486f811200ac00d808b10de05f28d9c5170a0146c62c9861ca34f374c12851a5803600b40f3519f8a3614026bac03b1ae946663308180a32f18f432a51958ef21eda8c6c26b038a082a8c4d1590281461e1329178a307016405641cb8396073430e517d810a095c9215179837a082a8bbc539019a117a19dc33b08de16b41bb516d820e117a8b4c069036a19b28b1c1111dbd458604384130e1141be130819b23b93fc607980f51fe13f6e02a91609fb33f6c83785431fb13f6e29f85451fb5458607f8239015945763178666a2a7098c117422d84c608dc0df822c8f631ec43cf51518aba424a8a4d0910c9544b6037912ca27f15742bf513b87b20f5c7b14e1d9c3a16fa89bc67f0f4d37266e4837ca26b491c280512d80e6132a6ecc40d1bb20e0a894c03b07b20252893c4fd0789449602d81368d2f024c34b9276a2134a0c0494cf5809233d2882c08d04da0392871c48109bd1aa624086a910c5434608681111ea51aa6354812aa19b0fe405685c908bd3b7e0338edea197017c01b50c58ae2190c30e423384ae09fc1199276815f16242e585cd015d43060ce811b02ad0c560cf82f504da0c52858c5bf214f0bfc10f82f6a13b1d5c3dd87550ef616f42f98664a12f091c14ec0ff01590a5e14e80cf052d420e18382a705ed41f629286649d2b144c74a4f8184ce0c7a69fcd3f06553c161eb85469e0310c486e4d3f9a7e155a769ced31df30bfc1934ef58ab615ea777c46309ae1212775c4a109093b9e2c88ee38e9a1da2769c4631da53b662ad91e89dab1d943dd4ed389ae48e4242873b0f6d3b3e28486628277142424a41358276007409a4ec98c12198a75fc4290bb53af62bc87670f013ae608080ac9d6b1ca41f14eb38a361522757c7a106313aae39c876b0af217dc24145078a46141a753c4631d3f1ce42414e9b8c42198a74ac0a703093a4632284d29d1b0da4743c46f09313a0e1b4849c9cff11bc24b4e7986de1622739c4d50a9d1d7e3af85469cdf146c2814e6984da0c6a733c7a10c99398e1a585789cbf04bc24d4e5b8ade15b401b4e5789ba121409281849ca7021c04285c09c9f0a248c14e4989e2153a722c28f0651390639487549c770a3c2f84e3384de38be0df822e9c57021c0408e189c4f021c0428e009c43192470ec7a30f01386621883e09c2709e41944e0da4fe38263a98e058f46193222ec41b08ba0392700c55d0b8537f623285049bef09b417a92369be700740f04df180b202aa6f5c3cf1d860ce48554de780b6079a6f1d1ef0e2d377e07a80e901e63e026eec37f1bb34bdc03b47a580ce12ac3d290bd028d375612d83049ba718840f34dd184b64aaa6e7c0c70609373628681849b9701041bf8dc9a5ee218a6e3c267064236126e1c04d0155370613485eb083a175a0b6c19d023605b26dfc5cf080936f606880cf0bb136e60ce814e9b6f065c15e81409a3303bc0238d189b671a0c03b4dad807e01da2d1c033022e04640af85a18b42168c30e4da98aea18726d3c50f1b43188c3314d998112060a6cbc5110cc50d061a183410c39365694f837c9b230af40f5915f03f5363e3bc875309fd36360da8eaf229607ea691cd2303fd361608392ca9b0310940af4d7f881e1c226bcc03b07ba35d64318d71a50602526b4c05b218d35960d2814e9abb00748564d5984d217a414c4d558b8e198a6a8c31b1a970c746a3c2a705f935162e482509a830c2c0724d3f84ce069c05e4d27834e349a69ec4e708de441a69bc545086d34ce197837c9a5f00541bf4d2b885233e2693c2752161348e8e983829a3b4b1c21b4d1987ba025268ac50f092d34462a281ac9a1b166c0af43f7a176005a0bdc10102f60fdc0554d098e124aec341929f00ee001c1be4d058c3e198a680c541094606b4935814299fb12ac0a34cf984ea176a67ac4810255301e86981e0866f))))) (q (q (q (ReplayFast.packedGroup 6 0x4c02382c51322bd1bc608d92728d67069c54446a1823636e20bac06702e901e603c90b48cef195c01380db046a009406c910f233a01bc036867b0cee044403986ad0052037476186b308224b8403886a104b21e0c370853b093e064402991f517d60c7a376c59726390f860d0870482f701540bd40bb8b92171c05d80d1115902ee2e383ce81631ffc043808111a6229442588551f1e209442d8081010a021c7bd88830162000405d80b90b9a08fc11d88cd1eea3dfc71381d705021e1437686f10e56480439a83e100ee10f4784853f076e3e32412c84b10aa020404385c90b8a20940f18f74904b17142e4882490ab1ffc469889510aa216a462c339093521562e287ff11a62254425888307aa02040428855116f0f3c071822f006a0f4242ac1e3104a3dca428c5630b85212e3ff88d3118a215408086610aa6229471588b710a2146c42548a78106021c042874f0eb6389c2e188a70bee141242ac8a51c56216c44183d5015a01548c186610106021c2e288551c4e212c3c287570a0a37f4230849b108938ae44186610cba19640588001017602e40438081010a17342e48bdf048e0904466902b1fd2409c71381d70f0a0a0439586ed0de20f84900873500ee10f4796853f076e40a2462c7ff11a6220c1ea88c501a20f3a462c88307aa2254456ce490159209641281d710a922564528883010e02042e685c9119a389c3c2872b07c60f841a8842d112a38ac46288b70a3622b2724c02107a138ae3308e4891a71ffc28b88b6919310a413780e4916f22940418087116e216c2e288551c4e1e143ab8503109522de04180870b9a17244668e270f0a1d5c28188ac914b234c2e48858910f10c42a3483785ea0ca240fc083010e39bc45547ff8ffe220c3308083010e02049b385cd1ca61e043c287a30e561d5c71583e307c20d2c2168837103e0d4445b888d110e125423085051149221e26a888721f2232245bc6610aa520de729851711064d9c2e68083010e02043c087850ef61d9c39587570f7238ac1f183e10a0610b49b588b70aba4d7c41b536b8a2e19848b188b1110e155a9b4c4f10aad4d9e3308087010202142e087850ef61cac3dc8e2b07c2214421685570aa613dc28b916310b94d963d1864a903f207c90388b6a6c706f4104488789ee22dc1a884f51119220e44185cd0b962102441c8871106173c42a4887a6c6173c4438e270aba1e043b3935f105d4d8e42c8e270aba1e043b3935f10494d8615382daa6bf075c2bd535d89ce12529adc087010a4d662e0878126af1e8c18c535584ca083a9a9c031003a079a36fc6df0002003c6e45351837a08329a7c5e5269b44dc327534b81e600529a4c61b05bd45668ac8862a68f0cbc1c0466f884609bc2eb4015802a19ba9a2c429034e14da923c1b9248d4d0e02d8138a6830d4489f533f936625dc1a88986a67b041c2aa533b9dea15ec2ae8c78a673040c14d533785fa08dc3cc5335a2322022999c54508794cc60da826103f5370e07e8dc2a65f013c099532d93c227ac1a889e2a65708dc2c39329837e0792993c61d067a4c962b98036a647189c87f43c586620f5c1e2530385fa0c7a38fc1c50e3d401e803821726054c862108536a63f27040eb89eaa5d70a542e4829a8dfb143497545d58baa304c26c8c388bab135c26d8c1c8ba7174c07185d48bf3199c3db86fd0eda0afc2fc85909dcf156c7738ef4a63b182c30186110c2e440c98dc2650415489e314855b244e192a96ed2dd0c951fbe3f7807300de135c26e87e91012132c28b8f44a633144c0c253178a1e126a98ac6050bfe134a74fc4651d3d43fe87f8664a50306d49405313a29a07f2988c54d0a654c3e0c580f71dbd4c360f08588a2fb49dc373917ca6170664984c4ab02854c1e0cb92d6a60b198c2f68298a60708547f7530181d602526aac50b1aa94bfe30b849aa5fb143c237849a8f07145c06e80d900e601bc0368029004a184c304867b1d86443c26984ab0f06226297dd1370bc14be615e8790a5eb06d40fd52f38c561932978d13706314bbe0dc8866a3c709748f14d8d842a3632976c7b106314bae2e48662a503084c94052e180da4b8435252e9831606c2972c0db01960a6a970c0dd00e201b40148ec3008b011435952df8c924b7633c879ea5b71c6c8eb90bb23ba002c0a152d98c2e182c26752d784c248ca96ac641253940be10b902ea5a7466c0a051638c4e19928afc5cf014e101a6eec19122c5005600a80051bb93d167a2865322bd4b462ad8578a59b0a3c195515fa2be3d1406e80db00e213bc2dc85b70b664b34967c5d720314b363e280dd01b2006401382150a72079c7fd515f9e8a13bc06e80d900da457a95ac683230a0df2957c1e70b9a198a7a2c7db21f63d142db85b3251e4ada7a2c7db21f63d1431e863b251e4aba7a2d0fb1e8a4ad2965c5b70fe54b262538fa89b970cbc6e550079fc2086480352bd85424ae60eb8ed89e6b084c10a8f34a56f1f140388019004e079c3f981d71fc54ad6039806f255e133c23085b30b6e1f143e787f30ff24ace15081d70ab63bd431b9156a55f01cc038806f0032009c2db81e70fd21f143f981d71f52129c7f0529d80e601bc23784cea5271c341ab486b90d622ec0fa8834a51f1f1494787ce9e8b1f143e781f525253c6e039806f00da3d2c78d84a71e89) (q (ReplayFast.packedGroup 6 0x424487c5273882e49ca9d9c64d0f421dac39c857f09054ec620b83cca75f075c56453ad83ae271a9d5cce509ae32ea9d4c35121a94e8e32b82a72189397e2da889127424e8c1f8824f04a20a249a98e5f1a9603840cf8ec321a64b826a5c16f1a95397e17b82fb055a397c0f353a3a7464e9e2288552a74722449d08a1b1122195c68293a107764e8c51053a588ca4b729d1ca2b250a287a9d0c657051e0934127844307e22f7c761860700660bf49cbc2f7033e05ba85cc50b0aa504861a2812121723b0a1f3c50f07ce105c24a84711d854e5632085a6a723143c9c5c62324454d66047907f092a125c19c812d006d4b067618417080d231604780370262231291dc0e106391ba60478495092e0ce437451ad985a41ec6124ca58a3a329272fc01d004205bc0708ec299bb143c1b88e5e939f1d9c90a4891939e144c053889119ba423c8868183224a04dc129801f221f098c11a508f806200cc11a80e31d85337606f80e127152b760cf831a8ebf1d443af48a9941630da448c9cf11222b74454821f07764d6256ec8a9044e029c0148add0cae144c1dd8d05235a322c3bf8c9495bb22a432b8513043e0eec6828add211e33742e091450f160d949ca870495bb0eec56e908fa476170256ec6570a2634141dd8cd30aba17043c0876726be2b72731c2a1056d27d61b2870491534e7c1138985014e00a48d6899f1352119472b402980524b02448c9cf044e087c1dd908f112222bc45489f5221e30540538513043e15742e187810f0a1d9c3ab9391182611447318704a72339bc0ac8180a21f189c05383bb2476282c7008e218a26282426a89a508a2153a504c465272d27d645785130cae341460e8657077648ec70085131a0a26d2454c227115e4e4484788a91822189c289821f077627d422887050a9e0d2c26a910e93eb087c1dd8c27185213742ae8e20915f4e4414789f5088600a476148a98a26195c68288af13ea30c2448c9cf044e4e444548a09112227d460c4a098a26282405383bb273e282c4d44e5789ba395c327539f8a26195c68289bca73b049474a48a9844e4e4445489f518594e6e1778e0ea4771194053851307761e043c2873b0eae37f40ac8183024a121c1a58705082e4e6a8d6c513011e48ec0c0920702ce46b2710ce210b854e460538513011e108c761802906721c1422a939101c94e6e7618183273300cc0108136a72f19343d087390ea212146fe812502b2060a9c8c16703014b0606e8ec2a4530d1c7614e578a261e8439c8e56a11f144c506c6571d35282e232851326de1d4c39d8e5694131144503c7050756153a4fac0a70a26023c1478e3b08860f9c22a92c102ce03924e7d0c9043e0eec4e790cd2452284c5038a0b13ea15642b1855d1422283c2d585a70c42285c3049285211a28324fac4650b861e043c2875709fe4dbc2918a0d1412423c9c88a170c4e1de470282a109aa47f44fa5395885a17829c9c64109914b762b1862925b94e46276938f8c7a13229c6c73f0ee14e2e11a80351d854e163148e2123e14dce2d68a688d031a0452853718c2e182c2644a5f833a046c0b74a4b8bf612124e7c9cf26e2089c86483bb2716087c52f850b0cae423c33188ed14964e142859372949717fc52b8f030a46292c27584c8a717108c2ec537389aa112c2a74a5fa716297c9b98a3a94bf4e349ac8a5ea71b4e3426e9385a70a17029c6c77f14ad4e2e51f9387a70e29729c4c7a10c954e1e529928514d94e163c087a321f14e0e17f815905f1273e2db89cea703056417f8779053e0be29bfd14526fb1e2c2f04a518c5e19924e7c6570c3e198c285821f077623b42d989cf0b821e0452c89d10ece293e2ae935e939f17043bf87810ece293c4e78a5126f7075c77a53799dea178c1098590a6ef041c14d5375a15a0ee29b9c77f14714dc610f83bb205616e42da8a2726af288c2ae85c30f024d5c51550ed8c921194876536f88ca47e2942c46523f2189c942510f8c4e443a9b5c46526d637f29b6c9c70aba189c36a536ba1de120a9b3c523195d4cae17f92eca643017c0f350eda1da47e298ec51b25d94c062ae86d4a5c300840f35285a1da192a815c227011e0a3c2218ec30052008419c8837250a094c96083e9051e08a481581e6a583195c33184070c0e11546a082f8a50b0a3c2218657011e027c1f880e50cc60c2c30382f88887110c939c4230be149a626e8488a4ab0a341295239889a1c123d8c7b10c99487e0df8588a3eb112c8e1c4f70a9d469e1b28588a33b1dec3dc866686e70dcc8c1c1df0b1145de9b28780a2bf189c849510f9cce1ce48a284830bee170a866c1c504d608d285ac2eb064d41be1cd85a70b7540ae2f8826f0b521772814c4db12f5409e1b384069eff3dfc29f85451bf53fa613785d89f1f09bc9714f7f9bf2150c77d4f7b8cee198a7bac0f524d13dce28692389a03063c6804f2d88463b0a784c65d234d3926317858e9c5703d4942469781da1a5a6ecc06920dd36e607881ac9b23106c8bb4d7981ea37623d2c1990f492fae1308d908b47109c2d1467d81ea19f2544c19524a9234e311921e919b040486648ad820e4b02452c0430125141e2358506912b03bc6bc488384be49da3d5c0f90f55216e01d879c90ab14248e1484b80be4caa1e2c40b078920960d093208fff06840b747838086) (ReplayFast.packedGroup 6 0x75c5404ab1a6820f3c20b80bb156238ee284855295634d041e88347068a008401a83cf084603840718029219202ec1dd8e3b26da14449ac84d5227e189c7398e67006a188c8a28e01043e2ac43a88c2b20f6139c6114e3ba6820f4405d862326ae144471d936f8b92488a71dce3b163d4d5e1dd8a211446287c2d4851b1602289289fc55d0c4e44fa9a0c0bb261b171c9c85269854e234a91cc2070b4d487e2918caca397424432451c38daa29ba8bbc6410c3944fe36a8aa8a1b3189c36a89c6a0571e043b685909823017c02d849a915f146c3a987b71cde11569c19100817702ec22a8b3f0176115460888af183138ee2e2930c982302ec22a8b3f017611541e78423082e172471d8c1888ab16e422a4b5fa3e2451c8ae4b358c3e195c153863f0c3911562da845490a32d7c11745058b8a0f3c1e88417084638ec986445590a202ec28288af1686171c45780bb08aa108c761803500662cd406f830904de0bdc17d8607114e05ba59ac22f210640aa22ac5c7115e02ec01490c9011e0eec608841708aa0fa47619223006a0d1c30385ff21b20c2417b871f16694366072822f06160bda608c5c7115e02ec2f8828b182240ae57a862d0c961e843b58b3b149e29da608d0c90776420c9e0822f0e3e00c401a81cd1d8603840b788a70bfe2cd62d38c10915f171c457902b274122be14785c7115d141642880bb21920f3c1e880e3082e108c01a8347140e08bc2828a071685141620b84232106281c57a862d082e108c503908301c60eec86c8a090c1e190417e815927121d4459b850508d62cd286cca07182339cc59e4a078b9238ea428c0bb140e21446088c130a360eec2d48b01182d42e628d8b00940f02ec5038c1d0c4e157436a8aa29ce7189c8bb91f09cbf436487c4e218696352e8a49214940f02ec60a48518b8a281c4284b01a3e2451c52848a9a3961dc2428c5c5277d1de60eb8a728ecf0d449b540bb8ece1de48e187670b8e0f3c20b86610ef217241e880210b8a00cc05d83bb10a227bc2a784d513622d5c09b818302b24dac448c351165d21463b386610b92171c3bc83cf082e153c26a83bb10a2157490385b127aa0d4490a93b50ed21d6c9e248518ece17242e2891e8ef316e43b385c9077622a41dd87670b9217142e383cf08460f4401a80e3045e038432e889110a2420c58086271a9611943bc855d165a2be41a882a10cf24ecc39b84869a972d4426e862716562bdc1a882a10c9a4ecc3d0873924d1214601a822f068e0d14864885115634e8c18e82f70c1e282610485a6912338845b447678b721d9c4488a091416481c4f74a098ece22445058ab1141628249038a6c9413282c1dd86271a96142c72f80a70a9e13545044d4b94160f3c2118e3b12c52ac69038a5291231d9c4488ab096bf15bc90f4ab1877622a65ab8b61250a2dc2448c7671562224414788a895630f3c20b84231c762ac2454c3bb0ece4e1c0538c2d11524e7a558c3bb185a30dc9428c4a914f195c84c47678b721d9c4538621140e4c341e8850b2445281e3108a0b2446143428583cf07a2038c070842324e600cc1a383391c76352c11b8588914f1d9c50588a7140d282e20b93e2940f42e41e783d101c6038401a8033045e281c90389f2940f481c0b7910b05f5229e3b38a0707760f3c1e880e301c2105c2118033065a38ec4538c3108ca31046068a2b1562143473948a79416229c26a854f0a1a352c10f9356914f119431390f91c0a1e843cf87530e72229c27f8dfd090a149c0948127056605743cb86c10ad2157443f8016941748e426a854f0a1a287a503c50b08a2281c72f4851877621446188a0b187121461dd913f184e189c5af8eaf0ac611943a891450f2e37f49ee8850a27f4a1458d4a0ba6de146c3ab87bb14a2311a3b3c5b507761d9c505913f16d22c065ad846527be15743aa87570ef6380410f908316020a8431985fca27f0eec3138e21227e1de49a053b785424b7a9a0c55d22a31b5453e513f96a20eec26e86270c9a1e848a291f10b622d52876c3511d5538865a9928516b91de6232855d0c4e4dbc28d87530eaa1d5c3bc877b0f760a7c70090a722012ac61a893c90e7a120a505c76707762c6c58e9285164d1d9e3b3828f24e622441e748afa3d6089c45748919cbe22448f547678ece282c61c83bb1cbe2244053825103a23104618913f26dd282e50586270776397c44880a704a207448a886271c423312505c6270776397c44880a704a2282c0e8915118511d9e1dd90ed18723104618936f0ea61d9c6068ab1268143b64ae862709ba43b491ccc290aba4edc602513f8ea61d9c89f834b24714f8e22883cea7bb087c9ee53bfa61a4efc76153e182b20bea9d3c50b274d4f7e5ad936f16c94f760ac829f05f9352e0b78d4b05f54f6e0a784d2a7b3087c70053b386a2157415a93b3268211f48ab53d7854e420c183863f05ca1c7c16d53d58b8e17244f053d38a3a19929e8c63f05ca0b6a8e1c66123851d363a6879ea79f156c3149092a79b190c16f53cb8c820e3426453c98ede48529e3c6290c9549361a2924ca78b47c45b651c388ae470a9e1c4d909ba32b2986c03500424c329dfc0e301a24efa9e0c2a7060e0be29dfc29524e54c361a3833926194ef602b80aa9563075c55853bb84f209329dcc10101554ede1a893b58af2))) (q (ReplayFast.packedGroup 6 0x87c2e14923945a1da23acc02912461d645ae4789a39e1e223acc923163a2d82295c85f0eb214aa58ed1950aba248c58e93d728022d4457c8b390c660a8423286790ed2500a5b3c2a716ce4d828cacb1d27ae248c2ae8b51168e465457c5403a6be29f287cc03121f14656318846b0a46465258ec9231639500630f80290a22488c69e93ff8b721742491c0291246247a8cac2a12329248e9ff89230b662484479862f03ae4fe29ffc51b12354ff62748e7ea32b465474f53fb83ae23ca9fcc66527ef47b48df53f589ae4ea29f9c5f50a0141f62888a0c8cd7146c2ae866b20fa1992654c51b0a3a32a203fc51b00fd4fc628d851d131546768ce93ef8aba16fa9f6c779237d4fae2b193e98c6e07d42c84f059e0a23129f3c4210a654f96211924d1d85483621f920ca7b337f491ad2350b794dae01a84788e7b0efc1a8927926d61cf40ac877b27b20bf29f1c2e723a94f8626684cf084a14da75aceb50ea94f7e0bf818127bb015409b53db88c64732706c62b1c194f56070845ea2230eec88853c988420f3a9c1c4750c394a1620b83cea25744ac38b51ad8a3a294289fc2c705ed3c1600f8031270500a62db80289d3f18cc3324e098c4e46b2702c42107992cce3d387750b212ca628d9322962f05640bf4029a27e00a45ad8b6516664d045b840298052246a3b0c1bf22a500a689f80290ec22472579c66d0e160d623b0cb171c122bcc26e86271c0a19343b087a116523a7a704d3c102b23822594c4dd0a363c14942402996524f240149341167d2ca60148b28a79300a459c53c5821e4efa87fc7290e792bce26e8af30c5a146c87f53bf82ba1b0400b4e0989ba38229dac46521154e8e21885e09c13189c7044b17963a2c8c58b8b1b27430efc9424e099c12467e232919e9c3b3874325539fa19213229c7c2ad05ed4e1e28d90dc8bf318cc2fc42bf854218b415f5383826e05fa011c08b0046471a9b6d0b105ed4d9601381cf045603929aec08b005a23129abc5630b7d4bee13c8322a5830bdc194926984c603fc14c51c785f20bec04690b0a36f022c04682faa1f305a446250e181a214ca858c2ad055e00da6ccc08b1b313c0607180d10531397e960840496e704ac8a181ac96c718848e34b2f88de14449ae475f8a321d7c83d484f80ce46da014c36900511e6697d90f88b57158c858915c8053397c42785110cae00a458d8b5b27ae34145068b6315ee172c5a28b590c662cac28e8f008053397c42780290a22146c2d58b2f26ae144432b85cb21c21e6421687630cfe17846828b72965f195c5918b6f16e24f5c6828afd0b9618cc7808b2ea0fb17d417f85bf0a02087c9f047998a22172c8708405085a151c26a8495093a185c30d81770f3239e272fc84f0b56144483e926916b22cac2188e5f26b22d1272fc51d09b6397a9acc46f26b949a693493578efe0efc48a5341877e1dfa934c51b16de2cbc218862721b941f6014884f0b564384216923116b2189c83e52318c4e146c8d6c64b0f3e42148b14b638b8a3412427c84f16a1282618382a72461213e1b48b61109e144489f8b65165a28341df8a08909f0da42d580290a222d8c58e91ad165a0efc427862724d2214457c5269a782420c0ac821f212a1e043c287a30eae193484584d52473118424a51ad8c4e4384216907d8bc22d569b2878c964f148c8b14b018f1e0c62506c46f09d212522d5c5110b8a2832014c08f00521084412853701be069c875402992460eec864802920fa2c9c2d5877f168a2c045aa507d8052248c83e8b5b07760c643d0914523e216b45aa507d87761dfa45bc51d09b64c8a014d0c9124602ec1dd8b1d00522be45a88b63116e2d945938a09968e11ac291909d09fd22de5a8884f077621463198319210e1e843d3879f06020c0c8a2867f210a17042de85e30bc241f42b480fb22f91ba629186648053420c45b836f0b9600a428893c1210605a442880e304563b0c01083450dd20ec4504513f8c42195c2e5909896db0ce41e84b2788de2db2282c64d0f521d9428d8546817702ec5938504a1730bfc85a4505a6820f3c21184170a0a02ec32b90b90b92281c89f9239235a341291cc3cf0846105c5038c4aa27f4d041e78423082e42e45038505227e30da8d6c511144d44fe28283cf0846105c5038c2d079e108c20b8a0707a20d140108033006a038401490c90a0a02ec1dd8627144e14449ac84d50c9a1e843d18751115e46b430782a727b542e62828922994b195c9344c478a363292282c5b90a0930e60eb8a7c96db13a49c74b018a3a2c02282c0bb0a0a2c9e2848a0b0aa514162829341079e108c20b83bb164e281c61c85b116d930e65038c3096db30e485c8c46964f4d0428283d1006a0f3c071822f07762c9c84190b505fe16c45af8b6c99bb190c2b9861c950b075c5424cb58a46146c65a4b678e3e0bda558c6170c1a48e2504c50f011e337401b8339080e05dc24d48c585fa0be4136822e8a0b00a405d8ab1261a0f3c1e88417006a00cc01083450a0a142490388c48a0b4c341e88035079e038c20b8423140e08bc84183470042141401490c9077644fc288935909aa281c504855d0c4e19343d091450b792826313864d0f421e8c5a98b5d228a22bc8f8860f14122d9a89fd30d079e105c2118a0707a2038c01980e1011e05bc88590ea9503) (q (ReplayFast.packedGroup 6 0x32ac1458cc2a39b19dc0c081850116428c08a921d00ba014c8e2c339006d470e1e8856d067216228d9cac503ea323a8b3c14300161c228a8c10d028544d61478252a1f30bac96650af84da08d2851c035006244348b380e1208b3b0c029504385be0b6c0d18150a04b184c3314feb9e7a40d410b9014900303344004fdd84ea17720b2c16502fd3f268218fdd204a3d3c3c88fc89bbb12ac6ee486d90da0b627ded273079d3cc63218e130c393c1601e886292cf259c78f8feb1fbd389e16f811f0c390c6e06780cd0635384e1548e129103016444044b3896618725d0c10d24d9259e4b38ba09c270aac01b4d4184e6082a66dc51d1955328e7de9017206e3cfc82292f91fad259e10c82131e49224644889669917144483f8037025a125a63fc0a7238931f69f889990a462632567c51d0a362b3a5d0d0051fd63cc236fc06b0dbd2dc602e813696cb05347484b61822e046430e4b5b8a2636fa5abc2ef05b52d3e08a81809687194c82543098612350257bc50d0cc522464ab84d912b117f62fe866690b31b54565484d930a13644c943c9a15e37ac1e490b28cd7073426a866a8e7b245c26c891887d70fac3314489899e359426441cd891200a40e6850d1b3907360e686230052143432b8b65091219ae01485c388962bc2244c1cd09e200a2229c21f0776170a1fcc2ef05bd0a7e2868550852715742de428b877e318a0e6c1cd0052114c22b92070a2e4c8a0e6c1cd0052114c2868657167e189c32487a10e721d4414986070cc617445ab8465090a049414542938c4e19243d08b3f16ae0a4c4488eaa85271194313802916861922145c50d02fe06140ac91b307f107362ae802908a614340e6829f054e0a2c244862716c20a4a244c2a70aba2bd4316866a8517244c0e682a7053e157422984890e7a189c5b041cd8aba00a448984530a1a21340e6862705160a4c9db91c2852715744288af68517189c2ae866a839b43e401491bd0a1a420c9e083070e3e059c194828b052608bc0f1801f039a4d9409b8449030a481c05684210b8e2162426c9130aba114c42684890e7a11948e7890e9687115428b88578896481a244cb371682210c2448af4909b43e40149083060e0ca4131822f25821f2e00f81371b991cf65ac911925520bfc709473784ce0c722fed0a727dd114e014873d053e181c15387cb08a62c745a18b710a1a2d6c42884650aba17f442b91cc8bfb0d444bc44538e7a1f2c30380290a1a195c5b280290a1a114c27591d087f3143433183f9240d114e1538607053e00a428686570cc62d0c5b880290a1a157442b8b5b08a619e42fe87370eae1214092931902fe0fe40ac91b3240d1f2e42687ca8e7b2d3c3e5873d16e121462758d9c8e7b2d3c3e5873d10a12d962e8866290a321445a787cb0052143432b8ca318b2322c1df8b2909d6115c22285d1079e3ba43314b4f90a200a42258029165314348514afd8ed64df2578c50d0aad214642887cb15fa1cf46618c7d19b6118c1a8852309061cdc3a7850102b22bc239ec9790e7a2d6a57ec85116861f2e3e5802895e300a42868f0490a32134428485987fa00a4228850d0756155a428cb7116b62d3c31888508e8b18c43a2866490af18c43198ba090a3148c428866502b21ed4a0582fc90a318c4291846b226a1992426c02910931434423c4f723a12006068853a8ffb455c77a47cb8a1a195c9ff8d0488a711942358c828883114c22080e4855f144424b402980520abc48f47c989b6263a3acc4dd167513ee26d8c7e891315748e7932309f62142157c91d0f92186c15784890a221d6426a8497092a04bc1ad87fd100242c23acc7c9055e1f2c15387590c4e2c8ca078b568f970abc3ac8b7089130abca01848909ba2cfa244c7c9054e500c157862716ae216442b8b3f15fa119428d91cf0c9a157c2b087a10f3e1ce43a8908524f212148cf910106a6049c0c993be855f1f2415382af055a183c30d875928062ca457884890a22211c26a929d092e125409787cb16c9211e313864d21721444424884d22a11226a01855d09121374313866b8daa29da244d4030f920a9c303829f25be157431386d5239e19ac53b8465166e2d642448b1d165519ae313864d0f424514713879f210a1e9c33f8751264619ac88c8b010bc2147c290884706024eca8a8c4e722a14b7e2ae862723852bc6a0187c9054e2bc42ae862d0daa29ca8a8c497092a04bc5b2c35b006d2ca6a018b4528222ca25b0c46525bd1f263e48b6116ca15748a84b658f921d645b252398c8218742b8c571264901ee2e3836300f545463e4862722a117562ea8c1ea44f148c22a4e7f869648e2490c35f09351d163a284ae8f93500ca0484dd09aa504487c935d0cae1f2448b86230a2211bc73f8495025e0d2c91389210c824c9aa08c4db1231503e32690b98a3642e2a06c46508ab1e843cf8751210a1154280540b843e45149f750b98f3e421485c9100a813246c59494028f63189c3d8540784b64ece07d9132891319343d0873906a24ecc2444b4596ae189c2ae86d514f52bde59b8af7168a118c8e751d9a3b21e7a706c4db1c1950162738e7ea8071d6449354018b8e101a8a3ce9f228e16fa933d267086d4f5e07d8232a76f157423291cea2fb095c8be51cf8c5a4eda848c649212246fa8cac4d913192c762e388a6945b) (ReplayFast.packedGroup 6 0xfd46f854b1872a3a5aa57c0f522e914be29785508a5b197c29684490a9d52b60d38550a47f14b491f54ab89ba269a3e1c1250cbe1f0a4d5c4dd13551f0e6cc87c2a953129c2518edca94f190c17154a5871a4e529fbd3f70ccd38762b18e1ca94704543ff409b8136094aa50c2791169365e3118d96868b0d14761549f96c200da832c62305b60b7c0d18e2711a605425a1cb4320c93aae7558e6685a318742d3910305a1527611482fc85a309c41688208a937143c1b78494a5bf068496f54999a0a0bba0d7c543035d525e03280f304ae217aa4ac1bd1bcd5186a3082192355524e28d9162a1b718ac28c90da96e704340c58b72a92314340b754278a22509aa47c0571d7152360eb8a70924711942ae83510af20efc491548b80ba1252a44c46b2371521e316864a8cdf17a433754858a22126aa41c62f21b93f360c4818f031a3f32a40c65f02fd51fe1308200a8fb129ca0a547b81d201daa3cc18d01f24aeaa3bc26f04694fce28d90850e9e4fcc33254758a1e12725aacb550bc92bee0eb8afaa8c300fca305473807e218aa38c2750bb11b5e10b86d6a8df083c10582cd220551b60188130a8d704440a1546996c204c2a33d0b71bcd36862848da0a8cb1424a015463838a08828d5d1ab04fd518610c8076a8bf1b2c0d8545d84c21c22a2dc4a709bd5166199841106fd515e01d8862a8ab06940aa4233836e08ca861c18b21860502a29c1b503f951463898698a89f069484f544d81f23442a25c1c504d60822a24c20f01be055290ec11b2439431e02790c6a88f013c09b5445883e0cfc0af544384d2482c26854418dda461c2c4543f86723812160c06700d20b02a1ec5c9049950ee28f8664a873044c0a9543784e6083aa1ac1a302a950ce13c85e4a86303cc3438076a85f102c21c4917923a137448b542d95fa46faa15cef5283e1dac17f878b23c1477e2f091df0af14bee84392fb16010a4e6a5829307ae178297dc2ff25f550a62878406a84f41fc24a5407881e066ca0354258eea1ee2a11c19b06025072a10c477099d507e8ae91ed1de914a631385630632421c70487a10f4e066c8a287750cfe163c0358528a83b03ec2079132916b15743b7877b116a15eaa0dd10b065209e45804367889a171c72791eb0e0a029c1b38253037e00da9bfd37f0b794e7e859939ea833017c8e2534b84b24d2aa0bc76b0e72160415a8486a1d70be430382fb011a229c2e790eaa6f30cc40258016a53b05dc0b751d980ca464a8c7d1030419435e01e810f01e2058c8c78862a17306642519150a0f71054699506d881a129c699407d820a01b40d3807c9f8f1044199837c9e3715040c78db899fb046c3ff46a9807a1aa244cc19919f9213e2408356906b03cc03b44af842a20d2254d0b90952135444c932289531fa444c80dd01b214e42548f45101112a6318806309b601c4811806f1f8e01cc83684a923b23c6c42780f103161fac26d86310f620984257484f909e018a461c2610609213e26d863121ad1d0646187da895f19343d487650f3e1d043d0875108d6383483d8547095e020c205884ea2d3043423684ae9187230c94e932322d1230e461916900c6136c3f4529d918622628ecc7b1057a47649794a0581e2281244cc89900c545a646190b980c620247a288998a3a146c44c4f2b85720baa6d9c5e90bb5230e06e80d9118614dc89648c38c7a230c40448c78a365032461c62509aa018c326863d0c8a42e43f548bf89ce4a7245dc07300e2403c2559016906b00fc8b48db280c7018c41a486b89de44b2031c06310d616e446348b591764fba435c0630b6a21ac45a48bb83a2087c126486b90d622ec43ec55b0c521b52435c5b100c7018c06e80db0bb1018e43e88c300c6231c43585b7116921ae2d988bb0c5e074c8ae82ff117e21ac6f5c1d71dcd22fe038806f05ca0b620e9c55b0f6a1edc3dc876b0eda19fc9bc40639186074c45d86290c961e7c84287a70cfe1dd43d0914514a245740cd80629137173497f858880c7018c45f85298c5247c42b185bf0bc22c04209859103723caa0e9c8c300e601c403185ad116a37ac9ca889b117e0c643cf90850f4e19fc3d091450ed6189c2ae866722c646fc58085bf0bc2066c29481d31e5703ec8be4deb8c4e01c42d688b500da15648498b010432084c7954a0b879e171c5058deaa5b716946a051f58a1647d2773c62f1dcd38ae2068e2a96b7029c5ad48478a16211a03dc50f00f50dce2e783729cf3172c73c48a581d62292851c6572145468e03391a29ba306346e8440180ce4b6a1ffc4010cc20ffaa0ac18b22a11b5e36b868900ee00140fe4dc99c5642ec3ca801300063722a09c05121ed503e9ae8028a8170a3414380e4a8131dac2c0540389e215429ffc25304a20a1c11a50f58a3643d29f8d083060e08dc194525581364952202c089011e10129dfc08b011205f2011c08b011a034c06a8d5100454ede30c860b05b9463e8c78684a7671194243538388e6443266dc185030204548924ccd8556443265accb519b63332215c53108554df601b8169238d4d963229382859f0b3c30e535d8cae2bda993c36f080d4c96045808d05f9471604791c4a5bf069c17c52c1883614e214ac0c901aa0a52936c263046148760ce8150a2df037c8b751d1833e44326f9c0311be532ae18382ea8517)))) (q (q (ReplayFast.packedGroup 6 0x3e42058543086e1cc48eb94f91f8d540e8eb8fc7093e540c0c581891ea248747a95503a8c601ac043840b01f21c2439683b701f2102c7b595031a6d518e12a825704b23d6c7ac94631edd540e1d7913aaa0300fca7a54ff86423d7aa7ec1571ea101f620a807d1ed953ee1978f62a9f31284a7bc3b71ed553d607a8076a9e7108c1e754f185963d7a1a2c421068953be1638f5ea5df021497754ed85720c567ad83151ea553ae04280871eb63d9c20b9104a9d30ed47b4407d882210347b38f69011e01f2a5acf55021206346938f60a48b0f541e545a182ae491408e85a0a46748cc7a85481831606247a88f53263233f2a17cd3b1a72198a9cdd18d1eb54de60788f54a6671a8496dcf5303123d528d8c243110116662cc91b08973238447384dd11e112c625c84b10c393fb625e84c322053f9e2d294369fcb245c4934fa788d648d2749ce931f4e0f6c7b44e9387ba0f5c7b34b7d96fa3f9412d8fe696fb095c12f8fec852303d45be816482c70a4414794e1076e058a6a8cd1f069a34920b1c163051e354431194471d253c0e2138f028d3b188434e4f03a5b6169401a815e9d27197c30f82ef0d6a53947518d9d1ace383a72cc18b094e05126a8c291051e53823d5c40d26650a4630f828f05de1eac32f8d9d02c6379414887ab0a7a197c2f78553254e367c0c580f1247a51ca3d5cd510522058c311828f0bbe379407893dd29ca359c75185ef1d4251cc72c868d23361cd474987ab1d493a4e30f862309f24a9c24f94151b3d3966078868328e5371607888629aeb0ad46bb4d519aa203d42e48291007e187c14782ef0f86024c349920100ee085471a85b129c5354630f828f05de17bc7504beb894e0d9a59dc05f06ed20c60748d748f87187c1778d4c8d9f015409c434d80b21884311834c85230a4442d85e91abd0d3619c94b485230a3c12182898c3e4e6a0b2c3d7285d058e30f828f05de058c0b28113022a371459d862126a6383c018865f0c460a241478291026a060411c8d5082c703840b281131b3e04546e281910c424d4c7078b3b00ca042c019801d0062188c1448291034e3a9409a8dc50106197c3108623030208e40538e5906ee0f340db8e971d3a4de427e86c102c50a466cf85ff0c0e0b7474982091c6a08540da8bea82cb009401580310cbe17fc303861f0c0a0a44144828f05de1b3c0918d9f069a03940b2819f05ba3a4c10488db057a38d21a6c6cf16760a3c30f82ef0c424d4c70787c31d4617bc75080f506991b3e30f828f05de18849a98e0f02361884a4088e903ae235a1a6cb3b007e10240858033003a00c431086230512177c1cf88630d061a14346919b0e6a10e41ea83770bd216c41058db5069a38fc71e930b07ae39342108e42869b1b3c01f80650c4608540da81db1e063b041a8834d106219c2781d30b1da23c0c1eb84211dd91f0e14787c3093e0d9ca72c61f05de35da3e1c28f0bde135432f85570f8552a607a843d258e218a257c333095d359e23e83668f8718849a9861f0f8611f49cd4b3b803a0a4414794e488fb188430f8b3b08fa136467281d715cd2cee310861f0c46135c26d8b3a8f8718841b38d6b1b06359c2a287c29b4b369476d8d7d29520d9aa73c61f05d2345aa72d0ad29c1538e8c6918704a1538630f82ef1a2d537e1f683caa9bb03d4a3991751c29536e76f840129b3004c1be54d785fa067c17b54d580ba227e0898136911f03540648089011a0a6c12748899112136426e889e9113222426d888ea9a7118c26c8484a99f172ca6754d189e23672a67c50f06de1012a64c36926b13a0e28484f11d053516044808d1a8908ce07d8232a46b0efc91a84fea98f186c99254c38b9e4262a4cc0c9003642b26a3c08d0116351a97fc5c91a09472e287836f25fe39e28c1d1cb2429100e203840306960eec75e4837906e093a74dc5cd1d350dd62e6837523054e2612880ff015547fe31091558b9a488a2bec6210af9439e73d83951cf93c261a892149077181c016808d003602249928f09107530e607a80f31d0907fe0da821503fd2cee64d81d7159925ee61c8b5c8f87455456843e587ca47fc2c0457d8486078a296c6210c4614b453b452fa30a1d1a296c1d7167511f63108623191a075c56243678c3e25ec4cb861f0c462624478847d090218844da890d03ae1f0c26a81250cbe0d9c4d6852d137e16043b8872b124e3a540c28979012210c41f2452d8c3e049426a87c30c462624240847d11e20d9c4d68621136a24340eb85b11376156c2be94c70ed10d9e30f8621136a24340eb88090cbe14b44df852f06cd14b630f8621136a188c4c494170f16530a1b3c65f0c02187c32e852d06ce526417590e70aae1544194830d08b90d9e31086231d2e383c0f1935300be079c01a836706ed25ee26a85ff0c461814a64938911fa25ec0eb93cf13060e3426494cd8a2e38229c4c48108fa4e24a64c4d5024a197c3108623131e23a44c0847d09ba269418c87a10ea2532428b899b29972c5c28054c98cbe17fc30284c90736153a9c4c627282e4e22a63c74f0c3e52040ac919f1345531697b8fc6a987197c2f0842d0aad455e8ab8578a983197c91f80e4a6271c740da8259262552fe12c8e8ea97b06d4a5dc25903f952de26a8f7f296e37d2a5cd1850e1552de2a085451de552d61f78376a967) (q (ReplayFast.packedGroup 6 0x103c7b681a71ec206947a882bd1eaa068486893310a8a430a008c1eb1ed24cc47aa80111ec2068c0cf81a71ea243447b681471a023daa0a3cd1d1e0e0dfc1d08f64802307ac7b49331070a347478381471eaa071c7ac8069030e098442f86cb00223d440d281af1ed900460e38f5900d207ac7b49331028e061c13091dd24120af410180112345051e0f58f6926620dfc7b281c71eb2020c05c8f53033a067c0d08f511ec23db40a384a30f5d34760f58f692662071c7ac8d1d010600040058f53033a067c7a88f6122b236da68ecf5503d63da4998837f1eca071c7ac8f6f0b360e547b1953504c2097412c8f611eb63d740d3866f1eda45d474985431a3954d61bf8f65072a3d8c0f58f692662071c7ac8069030e47749009174a14345d4850533181f23d521c2c37f1eca0e141d18f06915b06fc11b822e870b22b40e38f5904c207e40f98f612a6a0e12456c37f1eca22b4850c3951ec522b60e38f5900d2061c02091752a761a0c0fa919b0e12020c0058f53028206747a8437f83d63da40e38f5900d2061c07080df081a22b47a881a3033a06947b08f531eda3d54130808301f247748eb90a10bbe4cc42508f6b1ede0dfc2c585daaa5f01047b15331838e3d644568f5103463d841308187033a3d4c04181eb1ed23d5407c81a51eda01a485085df081a47748eb80e101be0e0c2c585db1edd22b60f58f69081a071c7ac81871eaa03e445684ab1eda069c0d08f611ea6434413082bd0106468a984c3b71e0d22b60f58f691eaa103407c8dc91e0e53dc7aa81eb1ed2061c4568e59a3521b24a2648ad838e3d6472c93092a7107ae0f586b7876a3c1a0f5c1eb1ec2068c0cf81a71eaa3d448688f6d01e20e9c1cd8f631eca01048ac930a89a30e6c7b241eb83d63d447aa80f1034a3db40c384d1036215041d88f6a89a307ac7a88f5501e206747a98083034a3db40e38f5904c201a40c386c50e121054a978f6483d7071c7ac82bd030e13440f581451ea606847b684a3095654dc7b544d1838e3d6415e80e101be1adc8a69331042a085c7ab8f5d115a17bc11b8f5b248e162c2688f6ea663071c7ac82bd030e037c96b933110c203cc7ab8f5b1eba54f611b88acaa77071c7ac8069030e464c0418f53033a067c9198f60aa730af47b0552f81c2104c7b3833f1d8554ae07b8f54a613061c0d1819f034e3d4486893091ed90e160d1819f2a563d420e3c1c72a5e3c1ca788384aa5f54e40e38f5501e2068c7b0952f01be01dc34192132a760824a2581b311063d6aa9dd4f1038d54e60e380df01b2034c69d8d39007e01047ab8f63037a082c104864305aa052486541c7838e3dbaa9ad0bb0d1249920e3d539019a007c8568f55038e3d42a7dc4152a69071e783952f01e23dbca9c81bd1eae00fc03b86830d16466c37781c729f63d820e3c187033e071c8688142870b037c10480cd070954bea97952d019a037c1c2820aaa73037c1105533a17a0512a7dc2832a663d721bfc3ab29f60dfaa9bc3991ec954d62558382aa5f3c1ca978f5704323d747b7953381c2037c2f495318b3a175aa97c0df22f254b62ce8f6eaa57205c7a954619e0e3d8412d80f126c651847ab5529a89602147ad5527846e0a62a92c2b90411548607a91d8827f07147ad8085037a3d44a90827109563db40d3849f0b1620047ab8f5109563db40d9802d004e007c072841b08423da47b3813f2a4742b4783413f866601ac01f91a10cfa1c5c09f8670838f16740e28f5b037a3d5c24f8035005a009ca8f8f650956129c7b68f6b1a4e069c0e39503021154860e28f5b037a3d5c24f8035005a009c7b794f91a4e3db42558f650b4a547e213815ea9f33dbc12b8f5d0b3a071aa29c1a302ad452e12d8f5d1ede041c20e8d6e9fdb512c7ad43c788160cc41e347af87423daa2d0c58b04d63d6c033950723ae167c1c18f64828f065c03382bd028e47748fd92090022080a0a3c00b001a051a258c21528a50c5e0818f07007e041c7b480e7019a34ec69c80c5081610342078f671eca3db47b784c5288a16842d282b929f23d640fd81c9a29601da0e3c1031e0e3d540838f6901ce033c3d78f59038e3fb410541c781ce040c78381071ed23d543d78f59019e07247b281c7041507267aa81031e0e062c03281071ed2039c06880cd1b9212aca39849f1eda1a3490087352a0e3d847b78d2b0bbe0c5c29c41c781ce040c78381071ed23d543d78f59038e072401a80d11a7634e40af84b11ed651cc2a286892a3b1b2c9744fed9a7634e4205840d081e3d9c7b28f6d1fda51123d7c0850316097410a8d8d0f5e4b5c15c840f1ebe3d847b68f6f2a370c843595519829e3d42a8bc49f095653f2a8ac18f1ea9544e2628f6ca143103c850551187363da2a87c1cb0469433617a90cca2cf1cc439691a922cd54360478f67076a3da41d187ab1ec936ce2c58db2aa1701b408180e4aa13063412d8708aa0f021412f91dc8403452c100529b84b209747ae929b1eb5540e20e9310a9f308547af82cb1eb1432e19e90ca8f5703e4035840b010e01b4a7c8f5d28c6540c39891dd031a063c0c581891ec23db47a88f530236541c3d592a71ed5541e04585df1ede36f469354f9a9f23db41d7913b1ec6040c07c840b076e42b47b5801d1a6e1cc48eb8fc720da127c7a89505834a0542a7cc3af2276) (ReplayFast.packedGroup 6 0x48c7b682651eba54ac05f8f5104e23d840cb80e300224b9c2d0422182463db40b9826b1eb6021405c82651eba54ac05f8f5104e23d840cb80e3021600c400892e711050846012802b0022039c99880e508363da2091c03102463d6410882712a4a048c7ac821104e202fc7a88199070a3d94255807d1ea602e4085822123f602148668f5a844300c418f421182463d640188f6104220884a958f5d04ca0c7e23b858b041508867b083851eca042c05f8f510422066425580b923f6056c7b7421182463d645448f5d2a560ae405f8f5103320e147b284ab006208342d0820882473dbc091815b80660842091c15b1eba09a4110812282b702fc7a88199070a3d9425580b9021654ac7aa8f6f1dbe00c40428f5b28ee01f47a983851eca02fc7a8810b05ea3d8415e889902b63752108c0870d85048e05f8f51017206641c28f650956042c76f407d870a3d9405f8f5100ce02e404181911bba3d74981952b0b1601f495f8f6c80fb34bc7b0802b1bba3d743d28025002254ac98d8f6f04223d6405f8159070a3d947a88033003a048c206807d1ed23c1c7aa87910bce0ae47f4929a824734bc7b0802b1bba3d743d28025002254ac98d80e5017e0564019801d0f660ae418f90b102451ece04182111eb202fc7a881911bba3d74a9593030b160e147b280b9021647ec3d984a7042e4c247b54d2f9bba3d741088f59017e3d4415e8d2e9bbb3dbc1088f59017e3d440c88083070a3d9405c810b004a00ac008826904424c6c07281071ed210347af8ddd23463db415c82bd2a363d8298dcf6f017e3d440c88083070a3d9403380b90812108c21492bb1ece3db494f939aa6073dbc05f8f510322020c1c28f6500ce02e47ae952b26364aec94f9303084610a47b38f6d27370ccc255837ca60700447b78f5d0f4a00ac0129302a6373d743d28f6f004a00ac008840926074974072529b863e42c49814d2f8f4a54ac1088f5925360e147b280bf1ea200940158011081210340728f69020a3c1c97c8f548f4b54ac7b782111eb202fc7a883851eca00cc07182751ec20af4912929a8d7f46847b342039a5e080a23bc3851eca02fc7a8810b004a00ac00880e7266203947b4841b082e3db43d28f66842300c4a9682112a564c6c7ae421182b254b4108803102e609c41328f611eba1afc94d4173aa5a05ca108c3851eca02fc012802b0062004420484151ede3db4139821101ca0aac091c12308ee200299bd4ef04114a6e05f8f510106019c6e88f5486ff0dfc7ae4385870a166c7b74385aa2202fc7a8917f07094a562ef8d2b1edd0e16019929502be02fc1d18f072662127c7a8810b070a050a94ac0bf1ea202e40858409084a107c20c8f6d1ece3da40cc808726623b7c20c8f69266202fc7a88067081210947b681990172107c7b380870e121a0c2518f6b07260e847b191751e0d00160028076a3cb085c2008005800a07ea8bfc18b1ea92a2613280312a49220e8fd86bf8572083205fc0b9021600cc08d8f53010602fc94d8f6f04d209cc7ae8f592a5601a499b91e51eca1afc7b68f2d1ece2a24209917e8dcf1b9c44151e5803a02fc0678f6f04e63d641348f5d017242b478380692a564a6c08d8f53010647943429295082210347b38f69080214d4a9751e5817e3dbc13a826f1ec23d6c1398f59037247944415379842e548a99bcf6f023e047469d8d390b314b6e1d18f64a537046c96d40bf9ede02fc08f811d1a7634e42cc85dca4ef0b247af5181884e3dba05fc0bf1eb249dc204806902363d4c04180b902163dbc21484231eda3d9c0ca9180a4ef49dc9bc8f06a4ef4cc4a7452459b8e3d7a91bc2c92665489620892139d863d9a361cf2d1ecd1afe262951e878b103c20a95111ec90886012802b0022039c99880e5083a3da205fd4f1017d05ce018820a817f00c410440b99ede02e412a8031044102e612a8025005600c40088f5904b209747b78f5d1eb602e41178e4f0bb102e67ac825d1eb6095401882351ede108c7b384271eca0ccc2148f6d004a484c7b4825d1eb609647ae82611ec202fc05c810b0066007401590b105ea3d4c27e8a890d7e1b0c0b983c51ec64cdc7ab81b50cea00fc1d78f06a4273dbc008841d25354346783853f081e4cc41ca8f6322ea1a3439a92450f59428600881509d27065c90080672662541c7ad868300161c241308f590b3a46326dbc19700ce4cc416285a50d0648048c2919b028a050424f80131ede3c0c7b2840d0f0e541c2c5939a8b4b4cc443142c5832e001c001803f02823d5c35c9187253e162c3c38f650b4a3dba0c9cf61032e3d440c98f530236004499982c5102f0bdc88647af9b8e3d8413087af1eb606e440b4d1d84d23dba40bc7af1eb61a0c90992768f5f098ca9e4401842e20d2167d29f1ec64cc40088d3b1a7210047b2840d20da34cc69b8f51093e12841ea8f6f1eda48dc0a894551ebe0aac08f82ce8803151499884011eda103c922843688033dbc2a29331085a01cc13c83a3072a3c1c7b191750d121a3436587350802023ca5a81b088034cc42168f671d26102c21b437f86420c720f5c2692449071e6e28f54828f10041be401183d63da4998837f1eca071c7ac8011081e3db40d281a703423d447b08f53057a051c7838817070b42ec34490a0828f0dfc7b287af038e3d640f58f690022))) (q (ReplayFast.packedGroup 6 0xbcc7838097024608447ac4273808253d20d8c00509a100560028f652a2209cc7b6809702463d6412c952b05e63c1c10b801503623d840028f6500e6102c7b78f67011e349a139c09702463d6412c952b05e63c1c10b801503623d840028f6500e6004420784131ed23dbc7b38275235d00560028f6500fa00440a884c5078a3db2002c29106f2025c0918f5904b20bcc78382172a560044002840d1ede00547ad808d04de03940378f5122fe1ef40dcc065252100560918f5905e63c1c04b821704b21034a9580150b163dbc1bc800503723f747b041b982463d640dc8085081a0bcc783809704b2085ca95806500fa004413991dd1a12482424f87a503f509ce20682f31e0e025c0918f5904b2085c03e8011032e3d4413981fb0db645ac3418401000e054424f8d9484e7065c3d54123824609cc7b7412382460a462d08f68824754b40918f65012e0044105831f245d0a0612b828082473dbc2cf8011084e48ba04bc2911ebe3d74091807300223dbc134809701ca204419091b689633d8415e951885233d748c0812283d7010414841238b42048c7b284b100223da43738f6703d63d6c046922b1ade3d6433e86b70f2119f60378f5105e63c1c8bf867d04c21afa0f5cf6509620bcc7838f690dce3d9c8d0871d229a1b0c0f58f5904ba491c368867d0f570ae49998f5083d7048c00881eb1edd1b9e7b486b70dce1b0a3d2c2b9057a53f23c8c01125ca48aa373c1230022023c6b78f591eca12c47b7826901ca01bc7a886d11fd23d6a368c40d05e63c1c9988065043e3d7c1908f6103260af4a839209248d17ae131952682473d9436886c3081212c41798f070bd63d647aa80f11ede10a421181231eda3d9c8eb80871bb21afea7f8f6082470bcc783812308461afc7b445eb8bd61984a9694e28daf512c88f82508da3038c69d8d39260a102407182f31e0e0194a1792eb047609147ad8f57010a06dc7af83211eaa3d84078818d04be1b9c92146c3812e3dba35bc5e91edd17ae6ac8f6e83b708540da803f29ea076c368868a8b43048c7b744b18b163dbc2f485d283ff07fc0e4c03f03911176881820a870b544c7a842f3a5b611747ae9463076a3da49988f5505e63d44a7b840d0316129c1c2800f29b511767aa950d1ede0ed47b48f5500220e8c2588f650f563d9a179d4e908ee3d5403e80111a7634e422e818f031a06247b68f611ea613142638f650f563d9c2109481079a443417992508963108c134950a88ef01f4850445da5b611741d78f6288bb10347aa933100fa0cbc23b92a71eda150c22e4477865e3d5420693311ed6151422ecf5500fa00440a8849f06fa517c38d43858316129c0a3437f881a2dda002cf651eb209640359331081201f40088f6f084610a47b38f6d010e0ccca8a92430e1247748a6868323ae0df4a8b84a1057200147b5431f9ede10a47b681b300d64cc420481c51eb654548be426b84d64d52167cd651ed909ae0838f6904433d7c15c82cb058e3d446db8f60838f00fc0e34211842e54ac900926484073d8c0208217252a0a447b3868d0e6a0e541678f5483633d440cb92328247048c0828f0703623d7420e85e704063d6410b82592a5646ac9324203819e54c2091c41d0022080c0d88f5d04220ed4783825900d23d54a95841d0022499434586ef074e3d8c020822105063d843e280e50246022c0c48f528247107400880e529d6048c8c9422184ea0a0c7b04211883a00440f58f59042e1ada101cf5903d709cc2ce922e836337042ce8f59076a3c1c2c583a71ec601047af8dc71eaa3d846e282610d061ebc8b584b11ead056e1329336817f063c8b040bd820e07aa05ccf551e0e02e405f8f5d0bd602f49228f60817b01cc7b284111ece02dc06280711eb2036c06584091a7634e415e8d8d1eae0a641228f7b0a960fa422f40b98246004405c82690179048e0478f670822134205fc0b7018601c47ac92f9042e3d8493286890d9606c429e934481733d547838f5d016e030c05f8f59024602e415c815b0a7a430c0d8800302e71b249008dc482b71024008853681733c1c05c946082473d5478380b9268a004484440bf817202dc06180c500224be47b093450a7a11740d88d2b0d96162c36b40b984e609d47ac92f91ec101f601983851eca01f4204922480fb3d540b98f6f02b6048c7b6821100fa02fc7a880b90216062c76f4173840605cc7b74203aa5634747ae417380fa05cc7ac80bf1ea202e4085827504de3d847ad8197057a484203ec1231eda0e147b280bf1ea2004424f84a71ed601f499882111ed2038c988407d817e3d448bf831f1ec201f413a8f6e80fb09ac05f8f5102e63d641018f5f05720c7c7b083851eca129c7b58067017200448ee9201044201f41bf8217261101f60b98f5900fa3d4c05f8f5100ce02e497788671eb606d417a8f57045a44cc7ae422183ea49949844203863e3d841c28f65017e3d442538f6b093e048c7b68025005600441108f6f02b610a4a818d27040636cc1db8108863f02fc7a881731eb202e408582bd1ede056c8d14005800a4c22101c0bf1ea202e403391dd2412475c0b98f59070a080c7b2426b82463db4019808721663d9a110c03301c608840439212844334747ae80cf02e63d6405f8f5100ce02e400e91dd24123dbc1378f5b26f221820b9c1730442) (q (ReplayFast.packedGroup 6 0x156c8ef41b186c651d20c9c5cd0b11056e235922682830d2c1dd8b5a827f17fc7644123834e14e2084c1010151031632b8d968183173c63f40b98c32182c16d409781fe015c056909923cd01f61f78b6c8023045494e400d81f235fa002c0110572048c7ac81931ea200340028097223e3d5ca7c8fec80230bcc00280110b420422008c1231eb200340c98f51000a03047b080111eb653e47ab81bd02b500460608f6102463d6405c81931ea20bcc783800501ce01f400881c5027e3d4c43a8039007e3d5c11b81e0818300140838f6902463d6405c81931ea20bcc783800d018a030407382c51ede01dc3418e9325a5048e7af81931ea20bcc783800501ce048c7ab803f001a09847b082591eba0c8412e8f5b017201f400882e7057221d47a9813f85ea4432091c00d04b23d7412e8f5b000a033c45640b9801a0bcc78380b91eb20964130825d042a3d747b78f611eb63d5c7af83210bd208dc14b40b9801a031400280c905e63c1c00880b91ec2096c8a58f5d1ed208840f840b9801a031409f400d801a0bcc0918005021202e42684123801a02e47b2800501a23dbc2cd92ac8173064c7a882f3081a10547b48f6f01723db2006c00d02463d640a0813fa9de064c7a8800501ce033c1798f070412083c8908f5704323d74083859f1ed23d547b2813f1b9105060c98f5122fe00340918f590282064c7a8800501ce0bcc78380652326000c01f91a31eae0ae40f94141810a020c7ad90cd1ea5048e0a0800501ce06c47ae91ab0282048a0d8c141001a064c7a8800501ce0bcc7838f550316456c7af82b9064206c40428083062906c60c98f51000a3d540c580e705e606e47834141801a064c7a8800501ce0bcc7838065042e08547ae8f571ebe041c1908f691eaa062c0a0870923ba1a0c8eb917503623d8c0038003234607d43c3831e8283064c7a88f550316021404194ed028106c600280e705e6218c783400d83263d4400280e705e63c1c0328f61032e00347ae81c71eb20af46c681b11ead071e0068f5d038e3d840f8c2f31e0e447c7ab803f000a064c7a881071ed2065c073806528963d6ca8392010b49003600280e705e63c1c03281931ea23d840cb800d23ba4824384868303e23d6415e91e483e3071c1798f0703e200fc7ab81f3837a0014067820883e3071c0c98f511ec2065c1798f0700ca0014073800d0e121a0c067936303e63d5a006c1c71ec2064c7a88005019e0214000800d1eb607c47ab81bf040607e4341916b03f64d8c7ac41fb857a07ea101c005019e0bcc783821704123d620fcc00501ce0bcc03b8f0683e3071c0c98f511ec20bcc783821903e23d6415e882883e354a40e3cf61038e07c47ac41f385e63c1c10c800501ce01da0f8c1f10016000415c81931ea2065c00280e705e63c1c8c4886283e30ae40c98f51032e001407380cf05e63c1c032870923ba1a0c8eb81f903e207cc7ae8f6304e608647ab925f22f23d942c5837e83f3001407382f31e0e01947b481071eaa37447ae41f383263d440cb82f31e0e001407380cb019201f469d8d3903e23d747af82c3059a07cc7ab803f043247620f9c1bd219507c617982211e0d071e15c81931ea23d840cb800501ce0bcc783806525ae363410b8f571eba06c60a0870923461a0c0018862828300140c98f5101ce0bcc783808500163d6c0a0884b21763d8c34491748327071c7ac81b10406064c00280971eaa039c1798f0700ca07cc10a8f571ebe0b247b0818d04c21c240428f5b045a07c40fc4203800a025c0838f6908ee103420795131ec907e60e38f5905e63c1c0f982151eae025c11b86b7052d07ce0e38f5903620ae40c9916b000a49dc7b0947f0b1649747b741f1838e3d640d882b903261bfc7aa83071ec2063446141c7a9e206c604b8477000a0bcc78381c71eb209ac32081b0838f001404b8f5508ee071c7b284c51eda063c0838f69081e12ec7b5854505e63c1c99e819301ce01940f9838d15c22eac3fd81f10e1107ce00280971eaa041c7b48477038e3d9425d8f6b0a8a131499e8f6d0326039c1798f0700ca43447b380bf03e607e454541c78326461400280971eaa041c7b48477093e039c1798f0700fa10347e383831ede3d9c2c5866f1eb6097436f818f059d06c60c99185000a025c23b849f019e0bcc7838d3b1a7209ac88f858b1eae495c40684c103663d9418b8382832711dc00282f31e0e025c0c98f5904d6190434180e70196032403e8d3b1a72071c8ba8f571ec6447c0de82d52195064e3418005012e041c7b48477093e039c1798f07024608547ab8f5f22ea3d8c4258f5b072a09747b2840d0dbe48dc0c94123800a039c17992651e0d025e2d082f30212001200ac4db09ba303a002c291000a45fc7a8400588ee00147b2838d070a3d8414881b11ed200147b282f31e0e025c0918f59042e54ac00a8f5103323db425a8f6b24ca0e54101401583623da400a80051eca048c7ac80972a560bcc78384bb098a3dac7b6853f21a208447b38731086e0e5489d4385852200147b2819703360e12148c1b11ed200540028f6500e6025c0918f5904b20bcc78382172a5601f400882911eb60f147b1804104e647643418087001a45ac7b381fb083e0ae488284b0878b001418fc3951ec90a4600a809702463d6412c82f31e0e54ac032808523ba) (ReplayFast.packedGroup 6 0x2ae3ed867700e201bc15e845703c20a3c2e480ab1e1e198c8ad86070bfe0bac3df82e3240e0bfc28b8f9681571f6c2da80cb0032143428580ab18fd07860f0850d0f7d078615e86770032009c40782eb03c2456c2da85ed10a6383c331481d80e201b443a881d1e22084c789481d842a08647cd480f8f7e115c3ed80dd01b601c403780250032450c09b881d0cba181c2ff8ef905c60c8497185f0857b1f6c06d80cb057a203c79588bb853222ec194480f8fb6036401294910a1a4f044074f2b857a19dc038806f1e56198c30385ff05c60bfc84388089e571f6c15e80d9004a0064795823b048e420c4078dcd030204dc9c184f102763e661d385569e5717343ed82bd01b200942dd87bf06520c1c795910d27bd3e5e97688089e57037406c84f125aa14ec14f4f0f8cee00640138dd3255d3be6038806f0c0e17fc16f42bd857a1f3a45dc3070fa921d6038806d1f2e3c3c10b8f98902b09e45aa42bd9e560af427582b900e201bc40188090fd2521c3d087a70cfe3be440a928f1175205639c84f109d61fa43f188750aa6481c2d6850b102921d643a87da9df320243ed86698a2e3be497642bd9012460440194870f3e42143d3867f0c5a01cc038806f0fd2468c8ca8fbb202a413c15e84ab0cd1468e3ed85090aae21d621688749aab13dc87d481d8cee032c00c8dcd0dfa355240ad195103a4ea440a51958fd213643f14d559aaa02b27d7c2151f5d464e8b586830801462e206837ca31317346cb5181a99a44b28bfc6290f1d45de28c8886858b029c16240b38166218a45dc8bb1f613a460c781ac9b6f01cc038806f1b6e3a428bac63b0ca9459627784f709514586316878ea2b701c403689669667156c5994af38aca2bca8a5c4d921a93ca610c8f28a2871424a684f5f84da3d7a89dc511093942a685485e096c3188c5b0848d1b910d862b6911506c21622526ca4d0a462912819c65f0a9d3df68198f8901f63df2819c0ed01de40ca0a3c199095654cca7d400fa9b6003c0a350ab8a8642aa89cc6b10e1a0d62676cced19a232649da8c74a26b13c4284849ca26741fc24d503d894e128c81e512799ca33bc3bf8cd2a24312042974fb789423eda373c62b0dcd447e02890ad019e45948bc425d8b9e0972882c4d909ba2b42834c40d081641a287bc4290a754396089925302a1435e2b19234a1a318d495c42cd8e720b3270ec6291c39433602b81e69d9301dc764803d0009432e26c8986a187108c1e64de39ea6378c68c48c9811a2322855c40b01f202fc96150a987ae16f2850c06d009e527a84cc08504ae477283dc0a70b9e397a81ac42324b140ae2398130a053526c30b8e789fdb10c42f24f7b89ce04d27b7cff9206a084c80a4f6d8112092a343c25901f652bc10b86869ed700cc01081389ecf3d9c3644f6983e609c46db4f67a35206427b2c46f02753d8e14d824a9ec318643c6425f84c2097c8014f5f8c1e181c30a861b2a1d371e0c48dc69ebb062486b4173808205ca7adc63127a53d6604294969eaf195c8e6466b8aee19aa0e6c57703993d5627885c2878f0f5c1e344f38a1213ca18ac50b06293d4e2068d329ea308e493449218a1e248278dd18b242d3c1e07494569dbf0a3ca1e4ec9807651ea755c4a120f53a362738e8c804700bc0114e93833a44e2713c1012965377603694129bab0aac71347ef89aa1fba011c01b004533761548cdc8887171c2214dd183c6079c0df91c09b93016c87b4dc781d606b20c8c19128d5025e12180969b83142c2ab4db78c1a4d226d9c12f025a15c26cac50b0b96112c6bfc36507f935be1da83af0e093566138820e9a7f0d4426e8eaa9a77156c9fa938d05a934e62e48d969a5f00a4453c5cf114d2bce2ad856715e534762bb85ba999b06fca3b4c7f8b920a3c36f9134981f0c1c7224b77840e073a58bc62f15fb074c52844f389e6125a544c50d1a7e0c9a4bfca5f05f11e3e3c7864a9187049458b48ad8a124da244cc67f0bc1220e1c6864108de132243ad4330655219e2e7922290c3156c9f4484b86a24ea49c685789053070c2c18de6901b190426747fb831e06343d847bd88ae13e23d9c55b14a2509472447af95fa48523c4c7890bc11eae28784948f4b15ac8bb4791899e044c244478d85ba0b7c138845c8e93156c16a46ff8f1a1db49f44439881a10e2376c04706ae514404a46e789b6424236fc1e303ce172495146d189e204da361c4291fb91afe2068dc88d6f069c35b9345085214ec42894708d6f14349a246a9852215d4872924a8cfb1674a1b466f9d3e47b490a45a589be1d1c3a491850d920df406180b7035914be20a854109420df429784de8b430f2c9d883b882e705cc78d44d1a89a450c67a44c1821e1aa2259c413224d12c6a7a840d256912160c0805502fd11de02d805703050f163908fdd05ed0e1608a816e863f01549dc431780aa02aa18ac5ff0c1242a2179c76b0dea48642bd42d586a215e2167c371262d0b362fa8484858b173c12942978e3e529a148c033004204c2135d4ab1305097622590aa845b329c28e8cc6844332a466541fb83f626b44c484d7132d08460d093e6841306848864203854e33320fdc1fb232a25fa0fdc4dd205107e64b4896f09ba25e20f9c60d0c360b720f8d1f10ac640aa0e3c61f0c7e43ec9e882dd064a1bb4259921c8373)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x534c5524da19b42184c42a46e792b2257c4ae88f903ae1b9a948d4070bc1460e2e9905c988b16ac6225091a12215748c1928f83a20d2c22952378f9e08a493e51e98a2247fa0b5d23713bd00ae015816a8953137425447c58a261f1269bc0f91a6d3d7e07c81ae8d7f03c435f448d891a47a27abc65b1ead0bc61788f5e924311c449047038cb2094c3818250809b196c026804f030934260358d08838f0b940e3516780ce459a946c0f72a1100360c7800c83ff08540ff515ba2b626ea69bc40d1a6d06be0c781aea4ef085c9a54853a36e214a5b0d43916c1114e06e845316b549a64a184d91289499601080a500ba397a92fc31901b61e9a92bc641071a11bc2738488a33f028c0304f65871a190423787911d0d3c4e7b28036969f14345a78dcc9d6713c4789438fa1e63acc1c7919ea4a700a458647c98f92269214ec2430539220e2738882a4a308a40e750cba1962652925d2f728b1176620e85d89df3195c77c524589ce3a1a876c2592861311e1b184068fd7311c876416b8066007442987eb044e05ac0724393899a0e4c26944fba78613ea116c22d0a364d9a8dcc465237148e65d584dd172948d62889234a46f00a458152358c820e34273846f0f225012265c1a70346132a87fd0ff07c546068c0824ca467173c6d34b638c462d8a915c1132a09080e10182e2a44f03fc18b5195a31a4652912c05700b6061290fc03710ea4d9290cc5cd26b9485e15385aaa4272c3c01489ec935726ac4c3521193e200a4589520d8aae11644384a4ba4f22402326c64d0f421ce437a8a4b056d47a608c8b70a3cb0c1c17751df88622aea8e9c2a702b5473606f91c7819a0a628e2c0e302bd39a693d8e69049946568ca820aa38309940838298a20b0bdc538445f819e038c22f507fa20a41fa8d7cf1b00a5468e27391a30999316e26e84d918b5468e0d393e0a32b09941264bd597aa136c5eb4015802a307c26c8c12a3034ef4127516f8c8a11bc844516584ca51ba7cbcf97131d456e4c184d9132144ce4d284dd130144b61ad880283cb00d401081e4a1db487c66250e18d5251a286dc0cd01a214da14bc2a7060e00a414b50b1819a438284bc2a7060e0a5e9e0908314be0a5a844c6230c3a196c24b4f1b808a3c6a840c6230f9e22a2753cea70f6913ee27d8c8ca0ff2b0426d8ac4a0a70c4418980e4a09f1b94128504b849a4334127504982c645ba7f0c14b02613eeea4584968a0b189c2824fa986b600da7cdc7d50aad3e5e26c898092ff25fc1714f87854e0be490e82e29f0b146c6684f65825a322a6eacdd520853d1618780e4902b143431380ab0aae0bfc216881506513cc609294849d73142475c4f2b89ca3d9275cc4e50aa137062288dc0890b14341958327259a3e040d3819f240e4e9c0c084851d713c4e1758a889e23029c2898180951346f4544829e815702ac9764f0f88d64aca77ccd390051399e3b4875b27dd2d8e2378b629cb719841294e4f8a2212740c28059212d37266e48e139c260f641eb8f849c2741241ee8f869b933e2482983db209536de175832a9b6709341288d7f81fe0a6a693d0b726412d86350817e803300645b04c8b803244ca464c019119131fe00c8dc8974300646d94a8980322a222b8c0190ae12d8e00c923895fb00648d748bf8032506205ec019017922ee00c94c09153006479848758032396a435c019284d214e00c936c903b0064a05480f80324df2404c01923890c2600c8308900700646454441803211023fec0191c251fe600c920c8fe7006485847eb8032471a3f4c01923d11f8e00c922a8fbf006472747db8032349a072c01901c91f5600c9088806f006401b47cf803241fa3e2c8670cd51efe2ad86350ff91d0616494348beb17dc16a44ed8b9e3412254c3511a7e17cc2fa88a90af10d7e8768e6681bb173c053825081b719fca5085e280e70efc75e407180624daa037c2c72895009e1af87aa804b044c0a840198032009401384ed225a145c3ed91d305ca1f3c3e285b30b7216dc31987f910062bf43f94019803200943ed807100de036c17287e90f8a16cc94780730952129c06e8fa889531f6c01280db05ca16cc94784a90b6e4ada039c019004a01cc0388fe101bb075c96540db895200942dc80250fb6195431d80db01ba176c87d8071251e4062254d1650049009e0128f450a2e21ac2544019804a0064013929889ff0cbc1ab4025804a1f1206cc29f0652145c99540cb8cfe50742f040ab8a2e0a7a031c3d709fd009601280ab0e820bac3ea87db00e201bc153830705c500960558741004a018c3ed80cb117e1f8c40484dd0f7e144c3ef87eb064e0bfc06c87cf21021e843cf87390df649e415f8351251e16b43f940d981ba036429b8db68fdf136c86d46779ffe3d2c10a9022804b00940558741117e12a215ec2131a15009601287be819702ac254406d83ea17e2012c0ab00c6009400c806d026e20243f187cf0fde42043d0875102fe05648cf87ea80db00640128137015612a424f93df0e820ae403680cb0fb6061406c8025057a0ca4183910c857b1f6c33b807100de091c3318607251a3be2065c7db01b6032c45d41e18b9635fa036c1850cee032c037806d0032009c5b181e703c2214c05685c70cc635ac6eb8d071742364a0f0c7db0cee0a3c2e48e45103a198c17f83672669) (q (ReplayFast.packedGroup 6 0x2d5666c93eb19ad276e31686490f421ce43d387750d4a49e466c93eb0b5a335a352c62d0c921e9c3ba8ca127d616b464f42bf8c22014c0c982ff075e0afc369920524921a9206cc9db01b216d458940d9871200a42298f8109aa2bc4216829f0a2e16d4316864b0f421d447f68b5504f203627f6cb6f16622d048dc8b589f030e242da84530052143431686490f421ce43a889d516de2cc45a088c316b1278631686490f4e1dd44f04f6f8c8e3aca461d3b5118643ca561c2eb1f0129a63138a558c92290689b93a294730efc56149e1a7d6484a1c4c5b513b628041c489db13c229020f8c1f503e127864ed8a6b0542295423292dd26e5276e22989d58c8e24ee17592fa87130da42da92bf071227e446c81930ab224cc49e892d147224ea1c4c8d706d2275426a91130b5a4afc22986210c8e276c2e681930c2e1864305856f0932463c17589570f220e8c1c48967051a0c5c12893ff0fc61a8496f84d293b727bc3a6921293ab0da42d685b5257e188432389db0326185c30886190c16463c4ea8f6f04f22784500917f13f92786327879f210a1e9c33f87a1228a27848e78fed142a16ac5344fed8e9a3fb451851cf94663fb453549e194b61d3452e49d58b6a16b495f89d113b617344ea82790c9e1e9c33f89d90bca45fc8ef49d5849a087c4eb8e1d13a9276e95f83690b6a276c4e092d30cc216b42298647239e278496551cf892a11848e792130ac627ba965d07f25954b4e2d6862106d2162430b86110c16463c2da92bf0c8e27047b789e184f218b432487a70cfe27a44f885e5086227827b7d2cb05d63dba965c3b705d6259a961c1a70a754afe1b48e8310aa185c30d8473032604c400f838511b94ae65098e1d142136ce0d080e4840b46341028db2a56f191430e84cf0592014a95acc57062e033c11a52af8b7e2e5c64e93e915914ab614f929d8762481a89fd18d227d4a3e8a9832105ed2aee2d58abaa2ef03349ea514b8ff2101a2cac59525b1073e0e7861c9ec7023404480c901aa3d8a799c02d005e15d20e7c1cf0f9d3c9e48e89269ccf1b9435a824e9b53117c9bb4aa193460efc4bc4a4b8e721d445258aa0935326a44d3874d126933be8038f2704263cca669c90b086223ea63bcc7719a60efc6774bf99cce46fa5eed0b71b512c1e5fc8bdd09ae2fa214ec0570539026e2e4809a95672c2c5829177160d2aa6648843118a92a865608ac9156652245614a9595562a8455484a915452a4e54a8a971a7e2a4a51cc3bf08624dfa51bd14b146e11ac51c5111a222252286fc55d0ac62ba23a6d4870e9a4faa639ca9727462a4a236c46d21bd318e6318c72a4534eac64d514b88ca118c521511189b6251248ed411123941fe9aa820f04e20ca2573d07f15ce2b5c26b8acc98c7135c631507b9316452c4be4add8a2641ea084cadd030102a672f8055021202a41fe80d124513cd679a82f897c30ebc24a4bd58bc244449c249f593ea0ff2462cbd509b213745f04385918a4a3c1c2529b8b8e113494ac36328514a3e06f822f29ad08ce11985e2863b0bdca6b831ca197432c4df4d3b926224bc49c892d126e34ec49a523b81c648ea943c55b0b1e3b8c2bd43498c360d22638c0cf01a2176a62bd3890499232e29d85548d431a8494382f89147057c1dc489798e2137462b48899112225c46584d7114548663178788a3e732648798cd089a713341cf84d2a38f0d042674985a85a2612887c6410ae2169a804d0c9091200cc9cf4ff3892a19842c44fe3839e23242d34f35a43a0b62794c9970a46268a791cf291e6a3c8c10b8ff29e5340247948fe2a12303ac8b94761846e1d82847d1f3237d32ce01e803b000932a620d8550844332a411043498c320d22110ccb30a4608827c6c51d162d3e0619583271f02099c8e346ff8dfe4e8a73fc74d0c9522fe86285711151030616291eb0e0a03040df808d00be0ce445f880f211d38861eb83dd1f1917d62fa9416989f077c6454c4d811a022412847df8aba352c94791be813735143ef809b01c92a9662784db189927d6a2283b88af315742bc8e7f0cf10ab6156822912c70bf4a6b838488a7258c229892a91c70d2c092913a88a7114c48948e191c21364471495791ce136c471445391be24fc150862d08a6255c4ad846506324b743d089610f2e15742d6895e88a7195c150862d08a62a948c489f512bd2a96288895d09b62564a648b2f1c42257a4fac64b0f4215746a5879706964242229c9631256114c552862d0c921e9c3ba89c727d616b45124955934e10c44b9445392262a9431085cd08a61434911893e88a7114c552862d0c921e9c33f895d0bc210b421889f512a9114e2298964a167188490c509188c22152557c251221e094a552d29508a618b432487a10ed62a94527895e954b18b432487a10ed62a943d3867f228a2abc555855d242a42448548aa0817742cc05d5299a6aa50dc2f850ed825e04b443a44538b6a114a6d0c21721d9202638288090181114e2298da114454a5631686490f421dac3738a229b4318b422986490f421dac373d3ad237d114e31686490f421dac55286e712be18b432487a10ed62a948a2855d237e48540e8834b08a648541a5855d0c5a2cbc36a8aa306be2a82552d3ed163d1b9e31686e712be172432487a10e721dac8df9215069636840eb82b51546) (ReplayFast.packedGroup 6 0x184352451585de1452352c6a506311e3e8ca86450a2a02e40d1874da15e49ec12646a58f421e7c8a29085144e280c90b8a2484d7137452d40618b5a09ac03083690d4a17348f48897005a02249ff46a580c20da41358b2f0b6a03643a6830d060e0c3c3c791110d491e3e28891bd09e23e6a3a6c06106d209ac59785b506523c048e6874d0052444403085b506523c041358369239a1a943a6cb2f0a764ab2101c61721da52120bcc64f0f4e19fc3a64061a21609ac10185cd02f20ca414782790f1e0ca410185cd04d601840bc828f0c9e1e9c33f82790e9b178c327879f210a1d320bcc6210e4e2bda030c20306520a3c2e6826b01b2188432b8d4721064f040b38229101e3d448c68169057e198c0c981790c16018450483b7074653349b8480f8452203c15f856d0325080e06c8203061e0c1c186826b0b6a276c52588c50d49292e06c830f061a0bfc13591bd0faa2d5490349db93b626ae8de87d51651080e19482030b6a09e432389ab1602432a4d5c6270c921e9c33f85e31249080e194827904d603642da82030d4a1e3e313878f1355080e8e68645165213ac22c91c1160a2af4749820293b7245c352426b84d6036418385b51495145630b86111ec109ae193832904d60da428a84d50b5a03644ed89dd0b9a064c14686170ade126418b93fe93b70a9c9e0913f13b5145613583690b5a03641948aa90a2a2aec4ee4aa984d616d41b485ad065209e406c8aa90b9a064ca2086190c1625fc57f4aa98b6a0ca406c91cd13ba0a9c9e0928f006205ba4edca5f05c618343058ff28a2b1734554819284d716b45bb85b513b6236413582790a2a2dd2135c6270c961e9c33f87a1228a1734135824d043e4d5c5bd4b778b5a16d45bb8328971b191479a4b7784f2276c06c8b7715fe14562e686210a2a488a5bdca6b14ba4e8c5194b778c9e1e848a289dd210627bc10f935724252bfe9548a1493b7036457f83070b6a276c13c8b7493b7276c26a80d915fe0c3c18682ff11b21734126808d0faa15545aac51725d92bfe57f85ad01b2276c19482790b6a2d545bacb0114292d5632382a72106087c8c6897f0c8a213470e915a93b703644ed83690a1213c4741885508e62d54186830f0262006c7cd4b5593b62bfe1b488550c2e064c28494c90b6a0ca478091cd0a76500a4edc0d915fe23642e6828f0b5a276c2758b550c32182c2b7919516ea0c1c19090af2086007462b4b7592fe292a5aac3ab0325276e46c8aff051e03644ed83071495276e46c8aff051e276c525d41b1429276e06c8aff11b216b414782a7210646344bf860b0c4a19140c9864906960e9c1d787a10aaa1ce428b907b149649e44ed8986960b351c84193c122a6098c01891cd29223e6a57fc0d915fe17341c4824d0b5a087c95c4aff81b20ca418389dc95cb1444097818495b7014c19086d2957b143490146a5a69a1a9255dc657054e0c1c5b38abb0c16234a55dc2a7060e420c38f8f349553510405c4a558a12154c2ab84e5100126a61548b76913714e496084290be11c9e8e1805287130c1c19441f187563e6206cc3890c8e03640f884530b6a1c9c75991e916fe2dd45bd8865a5e24e8a0f8c0d90b6a1c9c2e681f1113621942d683190c4e48e43d386810cfe1e3c2f082790a7e09345d68869843e3872432c0d903e216d4393889b0b9a193c3d087a70f3e451433f908513522c048b1911904f2096c0cd8e530bc2093418280fb081e087c96285c110be21941df886893532e349d18bac91372e645db8b8f175e4e845d347278b6a114c06c941b15fd0afe1b6835d101d036606c81f1057e16d4393474d97e2524c5fb4727953e18b432587a70cfe31ca15fc389057e173432b8d970e9a0e2406c81f1057e18b4325879f210a173439381930c3215bc2b69325160209e412980a1101e0bfc33347278c961e7c84287a70cfe1e848a287270696226c0488089014217841ae85ad0fe626a455d8abc935310c41f18ae3077e2b6244dc5cd04a609e43c7474d81b207c42da8acb15da2afc56d93a115c90afe2da80d908a6275454141f18712143431081f10b9a198c3088193075629520f8c453283616d449240d98c5a0e2406c81f10e9a226c2e691c30c961e7c37d82be9137144401494c922211d360f8838901b216d431686490f3e1bec3a685cd23860afe15f9188912f14440c990ed11351d3631686490f4e19fc352c02924222c149d18b0a83e30e242298f6f01b31a941c480d90b9a18848e1862d03e2192c3cf86fb057e2bdc2d6862d0c961e9c33f87a1228a1e3c2f08279155209343a6821f18a6425464246a58b5a0e2406c85cd0c42470c316864b0f3e1bec15f8af70d4a13744d441f18d4a03642e683890b6a18840f881930c222bdc4d541f18b6a1a9426a8389054218b452a88970b5a2d546508c89193e0efc0f84b5589ba33ac66593a519d129561d38af08d4b03645aa81930ad61564352862d0c921e9c3ba87a1228a173452a92af043e4eec3c74a558c5a19243d082a101b22d540c985590f2e15ac31085cd23860e243cf86fb057e1a9457b8465198e2954634874d18cd29563168a54998f33243a68cc696ab1a9431685b5075e16b44edc5d307561e3c7a6821920011a9606c85b50c5a19243d082a113b60d2c0c985590ad61e5c31686490f4e1dd45aa84650d49))) (q (ReplayFast.packedGroup 6 0xc643d3867f0f421ce43238061071209e404d908305260bac1238a891b9a2d3c26a812527322dc48f983d11c26179204dc3190f421d44323809b27820564a0d8cec87130ca4655832a8527143491182510c0e0bf417b8177064235d47074023840a005c2e4828f004634e47de910b00a5008e3a68293040a005c01183190f421dac313875907122a4a3acc3190f42189c1888a9326022f623a6c293002e3b7c10f820500460c643cf90850f421dac77c874d0eb2524c3c6cc69149e2ada3acc3190f3e42143d091450c4e0c443ac855d1c021b5451c4759a926321a3a6c76b0d4a0c444b746a59922293c5624293802e0a4c102802306321e7c842801517e6524c5f645059a5a3a2410c8e228527081400b802306321e7c84280151df22694a498c65133626c49d08980840b141414983190f421dac10285150e9a0c643d3867f0eb20c643d0876b0d490816282829306321e9c33f8015040a28ba3acd3a313a10a4e14988dc8abf15841c4c1d7237e2f4a149c50506321e843b58017002a157c1c482930e9b15840eb871fa37e28ca2b0c3190f3e42143d3867f0c4e2afc417882d0cce2c049488e0885270c643d3867f0f424514313851500fe0a4c4eb45158c4e27649808a6a8713188c32b8ecf071214522afc3190f421dac2af856113921a960eb85f5a37e23b22b0c55f06321e843b583111396293c51f43118ed60c422afc01511d114564ea8a628a0b005c46e8647259a303c17545019bee46621c7c0c50713420c11d838886db4b7c29c426d99d631ec2548ca08137143411c81811bee42d2011cedf051e008c19482ff04da0c3c976809b0a2e1124903435d851e22d2192d3a317e5081652c93a314c50186a0d8c748047191c87c40178046005c03088f3064a081418c87a90eca1e843b581d7237e0bcc2c081250696521489d846f09aa0d740148b0915662c4a1aecef916210c964e081d70632189c84989dd0ab20a9c65289e502b6279a102c325040a13c48a1881515050c964e0820586321e8403fc76b03ae0bcc2c0812502110186011801506321e843b5832503ae46fc2c08b3f06a22452011c015123d005e00b8205004601844e08a7d14ea29c491a8ef914f22a0c53d84db08621412030c0150046081400b806106ba191c46c82eb246a01fc29881d71ff50d7618c87a10dea1dac4bd8af90b02398c585834b024a27a489d948509ce2d4430d815b168d005e00a8325002a0814030801506321e843d487650ea21ce43b5862706da0d745968841107e075c36a84dd05e6157c2b08129024e005c59586c1071d0db618c879f210a1e843a8876b0c4e2ce457a88451086075c36a82f30b0217dc2af856100922cdc28d90f50a020c0c9e2435d9a7e0d444bd8580864b0c643d08a7f0ed629d453b831186a217d2102c2050c8e3acc46c4205802a081432382eb064e2a2417f84d50f620afe28b929c84d70d442c0420586321e843b589eb263e4cb42c04023804609ac10289c084d7008c00a806106321e843b581d702f34f3c8df8b6a80c3494c4f54023804601843238eb31381018632380231d660184313930113dd04261a5913480c300543238eb313d5008e0848627002a008c8a4806102f225ec0eb84dd14ed05e62c08ef506321e8417984811679008e00a8109004605e4102c02914e1064e175832482f3042400a802300522bbc4f08b108047008c03089c113c621f413540238c4e19243d0876b004627ac4f18351263e3bd451841098c8e0bac46c83270656099c17f91bd25da145c9038457239a1f5206cc20f04e20c9205cc2750651008e32487a1004627aa030c75916b9008e3b5931f0b0100562d686a5017200541b4886f112d005635280b90b9a008c03080d90c42191c2da810902f200540c98f63040a1864305856f03f60bbc28a82db029642bc43a80a104a1005605c85b500c203641b6835d02f23d8c3fe810909aa008c32388c5002905e62da80b90b9a018406c864702f2064c102860b05de442c9b04179817203646a386a500c216d43f4803122160afa084c3110b6a02e42e6802300c2036432381090326081430c860b0ade0bbc0bc82db04f22aa2188c0b901b2351c35282a70c8e018401185b50c9e1e9c33f85cd0c42174c08481930c161454177905d09f2052c43a80a104a609e42f1879f210a1e848a281f3988a3122084ca4b0173008c030816a815b052c3c640238d4a143403080d90c8e02e41b484f11d06532442a9113025e04b4177860d0c2e186c83281930e3e008c0a481f31ed20c6c0568108829354142a840238a1a008c5b394d7029102e62da86a50a1a018406c86470172135418891c90e9a49a42e686211412064c2b782ef0f1d28261ae836d0ffa231632285cd072a081417782db099639a23a6c6a521660c460308b0301721354352806101b2191c01188910c8a14341778b67062605261888f9a817316d403080d90c42191c50488c50b9a296c0c986190c1615bc10282ef0a2a1e3c05c904302921d32554d0af0499296e4628a4b80c2191c2da80d90b9a15dc1d583af074e0bbc7fc8f3d20aa076c80a8205840a4652462c8c514131a94286806101b218848aa8a088fd31734153836d0fd221d4102925094130a9c327879f210a1e848a28b230b562c824edcca90aad23160308b02901f015495a46a581b2) (q (ReplayFast.packedGroup 6 0x1eb251cd19b230a12ac20a94d9261528ce0208863295e03c47e9407180e242da517c15302aa007406690ac87d728bc82043e987d20faa517d03d1f6a12847d94a09941228bc519821319de129c78b4a339e42129c78a4a2fa00e086410b92c88537037c14d4a099412129c7d58faf1e310a6e066829a943f038c905429581aa032414a8d450535286ea259355049528662e5908c941333bc7f749ff8c7e19521b8c12f06e127de15590e893d30edc5f0487d8c1a21f24f3c5d30a6232d482f458d8b1a169a1e0c429078127968078415202d2786856911f22360b6a4eccc77224d27564bd837510a926a627a90fa930b1734557456d8b9a46341059441019e4602056c6210c2e18442b680ac8f63146c3d840ad8c8a1ff4056803692f717342b781dd0b110dd630b83750f9d225e28b90dc86df0dbc44b4975a47e03924b7c6490f4e19fc5ea49218a3a24762a38ed514a120fe85193de8ebf06f441f45ed8bda16ea35dc3630e0a2d6c216875e8d37075c4c241418f5e05049bf41c78cae071a16ed043223a45e416e80df02a1110634d86bb0d3e110437041c7854e0c1c0e393c0922b0a4449048e3a49a0f42462c4e70be622d6097836b290921f630b861b1ba921d67538f5a8ebf0eec3af4865a3da4b4242cc1cb18ad0dc61b8919e90af316c5524449820e03942248298908b0a9c45f4841a97213fa050c0a115c920fe6a091870be120b606f80e10bb915863bb87b50ac1203e18393608f1b02347b645f3a25a21aa2dfd107205606c21f3c09b08a509b605385131d2a16fc0c041f98a26028c8134179a2e20c9a04dc09b02f20d8c1c38179013607e43828b5b090a0f9a0fcc1790c460e1c04d864704da1f140fc864702f20e1c311809b0f8a2b0a136c26d02f234f404d426d84da0bfc313891d222d170e1b183fe8b7f04545b84179870e026c0bc8e95014e144c0c081150b9e4e645b88e5e890b0eac1d88704839b34b442d8d5a82f307341c38029090a16fc0e689170b620e1c0e680290c4e19243d0876b291a05e2242c38700522c42228c11327bd11062a1897a84db191c85a41cd870e46f404d8513039a029c2e7818110ae06847b983c9106e0a1c22041cd81360e1c0e684d50b85073613683870c8e0734561426d870e026c22893a704da391435b8a0684db0e1c04d8dc109aa191c0e681f985d6121204dc01703a20e1c13684d50136457c2f9864b0f420bcc4719408813709b4407882d013607e2136c01703a2203c1c3883f0c9e1e843b591bf05e604942c0834b1082144424d861b08de09b43c68bd302b63182136c38704da2fd44328c02908700d49704841802e0744407883f0c9e1e843b591bf013625d241fc577002e0e1c286922503ce07443f7864f0f420bcc0928dcd02fe09248518d97105b191c1c380170aee1fbc28682eb19b6090c19541f98c8e07e240acbdf19b5203e32390f90aee1fbe0f180168a2b13745d643878a2a114a1a4c38706911fa6225850b26d11e3e28785cf2715145647683190fd21e9c3c785cf01b614541aec5cf06b916fe18c87a10ed646fc2ae87a70cfe45145898b01149e16fc0ea93d70bc11fa618c87a10ed615dc98f91bf13dd1ec628e8a428f531474443478f8f1e27dc316855903a2424c2ae8a328f1f189c2ac81d10632424c3d085f70aba1dac37a875113fe160473183110696049451f9245226a294c5248a5d0fde0f5c8fc4559802e005451180170ab228623acc80f155d156600b8559143a289c2ae8a1f0d4b148c7d34559802e1a943ac8a03054e195c51084a91436234c2ac90d88eb3005c51386271a960d2c1a88f2b14351d361a884868d4b005c229456194a21284724455f89e214240d3855703e211149ac853a812f085c04b43898ae626a2013c471004d0c9632d85310aae112c9428053088a4b0a102c46f2345025e206934a80ff15f404b4061a2ca0b8a011c181030a04548e84017802a0c643d0876b0046005c030807f040a2544432855e840b0c643d0876b152e293c5fa407f97fe2f3c18c87a70cfe0c92030c0170046081418c87a10ed6005403f8061071209b618c87a70cfe1e848a2862704da15746a586d52152242a136c3190f4e19fc13693a30a220c643d0876b15c6075c2c082f306960494a4294050c3632c40ad8cc884db0c643d0876b0c4e2bb40eb86d50b020bcc2fb834b024a2cbca4282210c36115466c406186321e7c842806118d6524c632406186321e7c84287a70cfe26c403093a322c6145c2948cdf11061faa030c0611c1101fe011801706321e843b5807f0712026e18c87a70cfe1e843b5862706221a9404d83190f421dac18886a50f4e19fc9d1826c813715749d1885880ff00544b883190f4e19fc03f89b101364e8c4d2409b99c64e84668407f991a4e8c64c40619f0a338a00bc023040a0c643d08017002a01842b0809b00fe506c54f45618c8e0e3c759406180460c643d0876b00c215843a683110abd1d363a6941b15951d360eb91bf17b115860308023002a026ea0d8bfe80c3008c18c87a10ed6018404d83898ac2075c149d1bf12e9026e3238205071209e400b806100460c643d3867f0f420c4404d823b048e420c6e68b4f05d604949cc8b7105e60f440eb8e130bca2b2a04dc2930472373409282f303ae2b2406d8aca80c300540118017040a) (ReplayFast.packedGroup 6 0x3263c1849f020a40347e880071e4a02640809013019238d471b803d007e3e747ef8691201e1afc7d884c7097e29aa142c065031a4a34142478390020262348c345020b027c80a80071e4a0bc47bb8fd10202404c2a28099020a28cc344868d0d961cd434880c31b710bc61788fd08e5f102c80845d79c6a38dc33142f1800e3c9401d80990202404c6e2868523de175c806878905e1175e0038f250076371434291ef06df040468c9012800f001c1d1900e819b0e5c807400781fa3ddc04f90150132040480985d7201a1e240809013081a3f4407e8f77013e40540668d370e621cbc8eb91ef0f063e74525800706fa127c253836e949703f41788f768baf3f4407e8f770202404c07383dd008e34dc39791ef0129027e1db809f073e403c04c85d71fa120fe24f8f528baf3ddc79281012026103407383c704221cc444a900d0bae10dc3c4c3d507b21b8ea1f90108baf14f485842f181ce0252108c49f096e1afc7d8409f81320e7c04f810581fa3c940809013201e103407380d1019e01046e588630b161a0c34692010e6a04142ef92ce820b040480991851ea6127c7e880ff200a103403580e71c6a38dc0b2843d202214f41088fcb01060624946909920164064082900281330bc404c44b3873e403a178c1012026405c2a18fd0813f0eac8064099a02e0bc4807809f1eee3f44040806b0202404c20780e7031e026400691dd0e5a0f1c21b8f2507ba0bd61d7900c813340640809013081e1b8c7928103200a096c12b900b20061e24398872f23ae48b48f7809920220ccc1ec8fc7096612ac7e58fb105ea3a4a04cc1012026039c04c83d507ba175a3c4c1012026039c068843707aa0f641e790108dc740640809013081e039c1e38731086e0f541ec83dd2022175e81a900c878f480478343c5886e0f5492c409f85e2403c80b809f203240441998fd101fe401407e8f2500d604048099017078e0f1480643c7881e01043d683d71eea1cc439790ab04321c3c916825706b22fe41e343c5a0220ccc7e8818f01fe401403581012026103c07383c5200642648eb837d09421b8a1e2d01101fe03f479281012026033c1e285d7047a38ba2ebcf2512ce54047ef43c58202404c20780e701a2033c341868d230a1cd48d0843d0b16177c2eb409f8202404c20780e7013e1a0c34691850e6a0f1421b832d07aa430c80c409f8202404c20780e701a2027c21b83d5079d1b8e1d59014878b04048099019081e039c21e85df01fa3c943c3858b18e1027e7e880fd1e4a040480980e70e62475c37180ff200a03f479281012026034412b90192006027c1e68035065a51dc3c3858b0789027e07f900504ae400c80c80fd1e4a0404809809f07de38cc806896704e50bc680b82f10f12432480847f9a47a3c1a3c4c1012026103c3c487310e5e4804387922d23de1fe480280ff02063ddc7838f248ff3040480982570ff23ddc68c834490130e5c79247f981fa3c940809013072a403402083d704e60cc41e3835904322fe23c4c1012026039c21b83d706890bc60809013202e103c1788f7701fa1a447928fd10202404c07386e380ca1cc43969201001a000443146918202404c073843d0bbe40642cd8c70880f0f2c80842f185e23f421a2c39520190bc604081012026405c207834505e200321a2c1012026039c341872d086e0f74806839728ae3c92178c06507463c92082c2f1068a166492e410181ce04040828f771e4a00ec20388628c2b22947ce44078d0a47bc0828f2502023ddc01d80e70125100e3ff8fca86e70e6c807436f804a3ec21b2c3b120290a1636280f31a21097605385cf0a16292c136825c828315740538403085a05020d4c25b0bc5060e1628ccd23d502be47888eb1c3a23b203ec0531e364a2436940458cb6195c2e6804500fa07742c3823d28ee1a44203407d8c2a1844304861306ca20fa022c61106e604842e6818304a202bc142807d075e014c02282ff03521b8a0c1c1210306479c1b783290b5a16d4907436f8cae280a0c1c5870cb617341278407249e1a42090c1830b0e2d6c0ee81df1d2a3c4408a8121090a49c20c1c7890a26029c1b785cd0c42198c30986090c22185438190a3107e00c45b881828f13023c1b28b5a8cd708a433541f98b9e1fe40fc88088467199c3dc867f233a4fdc1198788957b3914014475d8eba42147ad46e98c621ba241fc6210b12196430e4815a6a6489440a883f03cd205640a81e295772f2c1f38bc2941328247914ab789423aac38d874b09c52ace3148b33278d2ab600f946c901f0c1c1538b8d101d2aa609787ce950b2a145b44aa5845200a254fc621243d28b618c87a1228a1d4428d83bf25da47e473782ff0bee056451682fa952f11ac2918d8e9527074400b4a83854e44fc7c34a7b9966218a030c60b0c3201849db4a7798c6316253ac06b010e10448ee469984b2084c97a44398d321cd4349870f23ae0cbc1bf843906b2162c2ef8d1c94d7044c19e8c7e94bb06140c08115288d1de63bc8b1e94b7017c02c8aae94a7409424d487583ae2ab2422c6571a8e2112432c86514a112b630382fc82eb118c317851d09ae3d6c43a87450f6a1edc3dd87390e861d9477784ad0a9201240ba837b2271293e2e591a69433188450c4a4b8896311a2a5d48f0492152a521c3dd214a0dfa3d6c40b07ae)))) (q (q (ReplayFast.packedGroup 6 0x25480a83451f620cec1d983a12026403c2068104867714f47928fd106764ba21a2c095202a01d429e800102264a9c80b877d1e4a3f440c787f886770f1c36441879f9601d429e8f070d121b2c0b9cdc71fa1025604a8fb102e60f541ee83db20264a148084173808e000404c877d1e49025602380750a7a05cc253900f1fa24ba436391ef067602520b9c075008e061c38d869502e60254807833b87aa0f6c203418780ea14f4365817ba5d23f420b9c0470a7a3f1c80890191fa24ba436391ef012a0f54a7940999e0e03a46b8407580ea02647bb83b5013f216c792409980ea026420b809e8267127c248409980ea02641b2409f80aa23340bd85d68133000404f877d1e4a404403a839b201e02647bb833b093e128480b841b034a14ca04cd01100ea0e6c807841101324034000809f0efa3c940208065010e022409981771fa23f2c0788dc502e6062434190170e12106c0d2814384aa0392099c055030e04cc04fd0110132403403a8fb107620e6c1da9015201e3c9425380411f8e4a7c3468dc51fa1026603a83a507520e4480a8f25201e02647d884a70a6a404419d8fc71eee1c6c71390bb02ee0dba04cc18729a901d60c38099201a017444f8fb1202601d480a8099201a050c80783af013e3c920cfc3d91eed050e04c8344822346148cd837d0026050a01dc0f900763c1c34291ef012a44a41ea86e2813301d480a90130002026480b8fd102223ec43be81731e4904460c780f9081e14fc251819f1f960444680419f822a0d5416c816f086e067c3989167201646a4180814486ab05dc0828f7681333f441a58075000202647d881a50efa0ee421290be8133026425f8f248133062c8098075202a03e4020809880eb404c00084bd00ea0d5216cc00107aa0f7418b8f7680eb0eac80680751fa222547bb81771f96062416c4355830e04d216cc4b51e49027e04f8fd0830f0d5480a818720260b6427f900d0986403c24884c689870e8c79294af0d1a1cd426187ad202251142cd9018898f0d5427f900d202a061c809847b0d22403c1d18f25295e131c344469189fe40341aa9015030e404c23d8f53098e1c6a27fc2d906aa40540c39013072a403c7e8854509222632270cf070d1a1cd427084a1202e3f4469b83d91c0a4042270cf070d121d2c19d84df202214fc259ce05202d0b661aa9015030e404c23d849f05b2403c25984e1165d12ce0c3835505b2403c69e849f202a404c23d8001062e3ddc259900d09c30ebc7928e2b098f1d2c26f84c38a8a3f42259cf53008e0f7442042d99a7a404c23d800107460e54792900d165e0104a5783cb062e1a148088dc90e1a0b62248c4a1094e405c9158fb086ab061c809847b00021244806835507aa12cc25ec8711e4912ce02094af0d0a1c3427f84b286ab12448068187202611ec1cf900f065e12f425f8f2500820d54a5744bf800221c225ec491201a00041ee8f7700aa0c5c7e881771f9612f48568f24897b062425ac04114090d569498684830f0e9c0c3901106aa4034198847b093e4d640bd8f77008e0f6c1ab870b0e2646143468fc71e0e403c1ce8f2486ab14c463e9016830f061c9424323aa0a405a0c3c18706e50b661988356830f0c8c80a83d508f63f441b1900d0f560cbc237852f202e10fc2998187034e06840d282d91f963ec408884a702861ac435c870d0e0e0d541f384e086df06447e5433ba98a3c1a191c3d508f6124480683b31e4a3f4407880410732218c80786850e1a13fa178c1350262046424a42d3876a404a142c4f10269040600090ac81ff0f7437640e7800235741d6900d254e405c1d983a12026279407c8543020a1b947bb4001850a3ddc07f900501fa3c9400090171fa2063c0809013081e039c16986c90d9648047ac9003146651cc431900d1fbe00e42c3823d26510b4e00090171fa204047af9012850b000480b8fd10202404c2a1840f01ce0a1421b87330d963d7a142c10120260f748068101202603441ea83d924b24042108d2831a3104161ee92671a310006000880081930e84807409f894e1afa000c1012026127c000900d013e3c94a578683230a466c7a9900f096a131480a81051f61027e000900d0202404c07380fd013e3ddc7e8900f096a131480a8fb10a8a0dbca8e8694813f000480680fd1eee011c080901307ba127c7a9871723de292a000c101202600042068007872a403a000c1012026000480a83ad1e4a027c7e840018002032426a80070c1e186c1088397099d0846003860f0c360b4c08e84c50911032600080071e4a08440648fb0842304048098fd103163964082cfd10316127c080901301ce1e54001809881930b4c08e8d6480033f4480580c91e4a040c1918001075a4052000c0c91e4a040c802825b031a00047bb81012026151404087d9212103260c680011eee040480980e70076027c04c90148003040480980e701fa03fc79290051fa2063404f901501320004142409f896a084480740998a8a4982003c1012026039c04c809f202a001c79282f11eee3f442a28105201a1e0c25e80c9067637148058689031a517a25ece351c6e10342059019201e404425e84c307de490219dc78305e23ddc082900d00b2027c80a80071e4a3f4408090130a8a02640738e351c6e03246e294a90d1a177c39a9019086e34ac1ea833b0b31) (q (ReplayFast.packedGroup 6 0x1b14021900d0d924804a578f25202e3f440058a3901cf039c7d840998762002a021c3ab00170264080800b072e4032005c101067e107c0058fcb01d6405c0ca80751f3a043c0218f77202a0f341f6901309a23f42080c0eb202e4054807809900ea3e740058fcb021e040417a409981d6405c0058fcb00863ddc80a83bb0132404ca6f8133201d03ae9e480431eee00361f983f10bad002e0bd9013202a010c7bb800b202e108492d900d00ea3e740068fb1021a33d4353918520da4324807400d8016405c0d08421011e000408d8e931aca0a9c829886c801705ec80980431eee40541dd80751f3a14fc7e8818f01d603e40d686c9235242e47d8819d001640341f782d90799002e07c853f031e06b436486ab0d8a023c1dd80751f3a000467a800900160b640a1800c81333c9407a809882f7010c8a78f7681d7150403a8f9d065a0ce419f900d201e120425085a48087405403a8f9d0122010c7e880eb053a004c80b817b1f9614d48068481030e3ec45b9853d1049061e20b8285079d05ee7e8829d202e01d47ce8013202a043c0bd81a503121aac67a818683131b240c4429d87760a7480a80eb031e150400981ad07521b2480691d71d5605c214ecf2501d2026680a901100ea3e74792803d053a404c29f840f10c61a0c34691850e6a10dc1ea82d90546026216cd01108464062151d015053a404c29f8f25081e01d47ce803d10c61a3439a83c4853b01d47ce8f25007a0a744318683230a14d480a80998132403214ece351c6e0fa204cceab0796403a01dc391201d004e14e8f25002601d47ce9013008602641ea83d920220ce4702901700763f4214ec3af0027404c8068d190d26475c44a8f2500ea3e74021829d202a004c23f82d901923464349870f23ae1a3c1ee808100d60cbc7a9837f06b219b431a81d505463b6216cc0751f3a04340878fb11f961bc490e883f201d004e68c86930d5603bc02180ff002604aa14ecd190d261aac077848119ea004c07f403b8a8600ea142d31914bd06260c4800115fa40640cfc26901ee40120bdc0751f3a05ec79280f10982061e29a900c82f701d47d88f9d021e0ea48068cf50d4e466ca3e8171873a403a07bc0f7035504ce03a8f9d021e14d480681019d5644ac67a409f834a05ec7d84095a95e4b1c3d6407580ea0254080809f201a05c47d881130266404c16c8187265e3c94142819e830f14242ab413382660dca0b8c133201e05c41cd901282e312fc7928171022a3f2c099900f013e403471a8e37295e1a0c80c919b0b46127c0c84171812a061c7e581711e4a013c09841719fa2027c806809500ea14f40b986890d96371c0b88f76833f1b3c7bb4187830e405c0809015094604cc807809f201a025403a853d1fa215541ce8f2502e61a243a584df08f604d20c3c09f0202025403a83e1027604d20b9c0411b8904ce04f8101202a025403a853d026611ec2848495023205cc7d884a728b61d1c8cd8a390322100c80b417380ea04cc284809f0202125408c8f2b08f6403419790151fa214bc19141338266000403a8101013e0de42258871077104ce0008095062e3ddc1bc8101202a01d429e81731f62129c09989e51fa2061ca518fca830f3d9c6e341738202405404f900d012a4cbc7928f070d064614755901719fa061a099c0950202405404f900d00ea14f42538d330e3642ec3a5819109c63f2c2ac81152685027e080809f20260ea479280951c4e3ddc1ca900f00ba405478386830d12466c365874b026611ec09c8113022a3ec47e584a7032104ce0809015012a01d429e945b09be3ec4250811302e5027e1ca900f012a000404f8731240204cc808819f1eee3c1c25e419f87de0c5a04fc395201e0a7419d8101202a103402e809500ea14f425f8f2501ea027c0cf84371eee40441ea8f0706ee1a243a585870ab2138c25084b2867702547b5419f80ea14f407a809f033e10da099c101202a475c0998fc6853b040404a8001053a00cc19c8027202237c47bb83d9050a0ebc792429d88f6403c04a8001075e3c9414e873124023c1c7bb8363062d0a7607a8101202a103403a853d013e10dc7bb83d509c10a16783868d0e6a1a2436580e9012a01d429e8437081e05ce80b87ff02e63f2a04fc0951c4e404c000831700ea14f407a809e820301d4142809580ea14f404a8f7700aa05dc7e88fcb03120a74806833b202603e40d686c9240252bc0808f2486770a7480680951eee3f440bb8fcb031201d429e83b51e4a01040789260853b02547bb8fd102ee3f2c0c48075053a0e4419d834587523c9219dc53d01e206b436486cb24020ceca398fde867722041fa8e351c6e46c411e854b200a400c4f28f58853b02547bb8fd102ee3f2c0c4808300ea14f480980f9035a1b2436692010e6a0cec807806b081a45cc1a28f25256251cc04f843d04f63f7c14e9004868b404c19d900f081a3f4403a853d01f200041d6835520290cee40480951eee3f440bb8fcb031201d429e901301f206b43649201000238d471b94731fbe0fec57b409f87aa0fbc3978436807703a4783803b0d12405c3658e90812b027c7e88345202601d404a900d067600041d690150a7a0e5c807840d06ab04443be8fb08223062c97484a702221b121a2c0950752403219dc0ef0752404a04ac09501d63f4204ac0750a7a) (ReplayFast.packedGroup 6 0x457a142c46f1189097e1b485cd0c42195c3318ecf189a25ec2c48375232a1864305825f05d608e64f38e8d091e08e212fc30701f108e640789e70d42133496f93e0835f2c044bb418983ea37aa0bdd2d10ed61e2c3b4908522ba06e452894230bc505c60fa800101b34d5406c40e981d2442476440bb89ea02ec47880bb09ea254c2788ef909aa13c427a80bb137e05ec0b8897909ce26b44cb875d110d05c627a84e709e205c405d89ad132e13544d186bb124d05ee05d84f509e226b427389970a32268a0b8c0bb09ea23c205dc189017605c40bd893d054e135427389950c5619240ad89a082f705c405d84d509ce2654315817b136619243d086f506d2201c15088ef0a22080c0d781d1056e2494092897b189d06be73c801482f71354273817101762654315817b0c921e843a88189035e08e49e0815924fe268211cc171017625920d7c1710176026c4b24189817605c44a840bb8b6a02ec47480bb09e206220d6c2a702b6266a0c4cef9129502ee1f3818900f606b448a80bb11b906b60c4844d06c613c4382818f805224420c4c4d50c9e139c0c7893f031225620cfc79f210a1e848a285ab12e5063e26a818f0c9e1e843b584f11df22a4c0ced1bf129d063e32787a10ed615640e885f483130a9c0ad895a82f713c40bd417189e205c40bdc4d509ce2634979879f210a2c9c4cc412b825624420b8c4d50c4e05c4324879f210a05ec7ad836909ce13544b589930a1e172c2d6896f132105ee26a84e702f622dc3f38993030f189c324879f210a50ec3d091450ed646fc3cc93ef22c64aa421a81b70a4245f20bdc4d50c4e19243cf908509ce3d6c4c7417189aa29a20a1c9a5131e25c43d489b28283193c3d0876b152646fa099caf1053e10b444b412b8052236208dc3510ab64b44425876b0ac1045628588668223218477192d0821f23ec48086a5121104365368a57077e28d2080caa1137903e6153897e81d743dc6b085f081cf0c2c19440e58c8a2d5a066c6210f49032e57d8a6e81932a1470740c3a7f6247a05fc6630c0e0bda05accf71a0e359c69640b38cd6089c0fc409f8a26173c0a0409980aa04540bb8130812b18a473f859080eb0dec2b2858e80870d04264403b9e82085c81c400d807616e40218075191a003460940758b6e00ea021c5b3007700ec6468c950026026c609403b992a2b140098b910c5a192c3d3877519224fac2d68c8e8027304c64a801317ae0c1c55e8a3a80270ae4445888d19260c6458087a71c12421c33f819b04b6178420780fb25550036647888b111a324c0068c95279e421c340831916022acc0cd87a704b2084c065400d958a075c647942b1dce0b948d98b908017103452140098a1614342ac400180023f42003c0491a661c6c94f90bb0d1a02cc8a8400180120004809854301f2002c808841300ea3e74006900f000e4034024833107ae025421b8f250e620e84387884f2029001e003800d80020024809818f00164044199800d201a0eac80a84a123161c6c365944c801b002c808833300120004809854301f2104c1eb8095086e3c94398801323ae462a000c009031e002c80880751f3a00048068049001a00ec1d983991e4a403c0788863240229d201dd015001640440438001201a0024209818f001a010c79280751f3a1204198839d0a5e403a009c009094212ac0739014801b0034004839b201e12841b2400d816a003479280751f3a0004806804900164044004841310c61a0c34491850e9634cc8078399202a1504871400d80164044000900d0662002403a8f9d073a0ecc8079121202900060068fcb0116004c0ce83450016404400480751f3a0004032803d01e2218c34180bf04aa039420e90188027002403a8f9d1f620ea4792803d01e2218c3418a3900750036004800b202201d47ce84fd1eba0d12004c00b20220024208840b201e404c00683912019003680b800d001640440049019202a01d47ce80131e4a00f46e286890d961a1438680c308120004240833106ae0f6c1de8f771eba02247e581a1033e0392009c00b20220024208900f081603aa004d0190026402c0c6800d202a405c0059011010e01d47ce800100123c9401e80f11b8a0404342868904b6097c8f786cb200a2324086809f03423ddc2a28fcb0472404c2608881201900261da80751f3a405c80c80010026402c04c80090236097c46481a11f96043c0d28fb1031a003480a90130a8a134408880cd2019002600690150016404403a8f9d001201ac807812b20260e5c806848107ae0322095c06b02e1046e009900b001a40540c6800b2022021c38486c5289a0b4a086c0750c290406032912f1b8903ae1ce90128193002c808833100ea3e7402483570e221a8c095409981f20b4a021c06501e244bc0b94013801a405480b800b202201d47ce80010086403402484810662004c79281730d0a1c341ab83db0131004e1da80128087004c1a280f100ea3e7401e90171b8a1a148f7804301263dda021c0010085004e80b8001002602667bb804381121f6c80c400da02e0e7c807800b202201d47ce800d0a62127c25b8fc700863ec2006c3ab201a002c808853d0a9a404c04a83b71e49002e0058f770132004a005c00d1fa2026480980f9079e108480b800b035d010e85e94148017010c806800b0d924804a578f250192))) (q (ReplayFast.packedGroup 6 0x260c4dc89a712aa135c28e90551b22416a1aac1250caa18340dd9175055e23aa160d19722ea26440ddc1bb22ea43ec05982bb83ea17e400082ff231a08349c78048837743ec46d82bb21f624bc54485b90582465c87d8931037624d2160d17521f624e215dc1250caa18348ba90fb055e27f432a860d024a43ec68a84f309320abc2dc8625232e27e41a58a0103ba2e1c28e88650b6e2e2a0eec4310f6243720ddd0fb127a05d628e84d714a224743da84310ed605d415a8ef480e314f442191a526a602cc26b90fb0b6601c49a88937135e14740fa902280e3135c23d849f21f6187c2d98651037601c463e84791dfa3772038c6d90c3e0f5463e80711e9600dc41880571f2106ee23184d708f6127c69d8b3b256625cc28e835120cd06b63698da6833f06ec15d819f0f9213541aa83690c8e3c9c4ab911103ba077c28885f3298e12520cfc1bb035a067c26a850922263a6a0cfc4d506d204ec30d89191236067c0ad8318835b0aec1608453063230840d68bc2858306ec15d9143283626ca15dc2bb133e0f9c0dd82c10c56192c8e9894e858330941f38b4d14920e3c5f342bb8aba06ec26a82c10a220aea160c9570aba06ec26a85090577189c32590930f421e7c3b582b10af106ee15d8f9707ce191c39e926911220c1c0dd8e45219506ee15d8f970c8e07ec426855d058200240dd42c183a2457a15dc64703f6238402490b30e7906ee18c879f210a1e9c33f864703f613548b185e10a2e10b42a74117806204b408b8384833b11bc3c84187941228720a0cbad1712061c5d183bf23ee0d440a0800c830f075c545414195f2026c5d88a8b0b66075c5d589f90c462eb48df87690eb625244538b8905b22e8a095c1d72855036e6ef80fb01da3c2a03ac5c50c42503a024c8dd0092036c4a780750b5e254203ac911033e252c0c38949013e04aa024c0db129a05040ce81871292036c024851d09de2512024c62f033a13540c3894901b61f5c3e98a510f6a1edc3dc87bb0e721d0c3b6867f0eca4e8c05d84ef12862514777854908c6435403a916900921d1457987970b2206ec15d83f6833b06744a5819f8b6e036a0cec1871292067428d8946833b067406d8865058106760cf8943033a25441a8894111ba244404f894e833f036c0cf834b06b2250428787ab0c2613b44884359830e25244a3851b01b606744a8843129060b062d9894c833f061c4a489470a36036c49f90fb125219bc4a7419d8b72036a0c3c93f01b613dc06d90fb125218cc46e8af1053e10b428b90dd028316e44a840db830e1e7c84280db128a1ba44a340db81b6252c0a085b512a105064a981870f3e42143d3867f0f4245140a089410fa6251c4a783bf0c4e458c33385bd0b8217842f1819b0ad210cc217917c830f0c644a9414181b6252c4a9894f018225242d68d95129a0eec73940db91ba254c18c87a10ed61e7c313814112820c444a18511129e067406d82b1129213942bc414192a6244418c87a11a7a029c3b589430166075c179857f024a395c6e689488257250406dd341128d030675791450ed6189c06d91bf03a2050409587df002e24fc0c38eaf228a036c18c879f210a0f9c15385ab018216c44ce418781b60f9c1538eaf228a1dac313814102561f7c18c87a3018222bc1df85b1033d050646c853d031d036e29e80db031e236406dc0db0b6a030206dc0db12e2252c516899a81b7036c090812b86321e7c842949311c9036e18c879f13364214a4940c18c4e14f416083190f4e1e7c33f908506b22c049d186670bc209e417f842d0256036c4b880c111d1036e160835906321e9c33f879f210a458c2f0853f030e14f409580db0b9e05021acc2c10c4e26cc2ae86d50165061e4af87d9030d0b0629e83190f4e1e7c33f908505820d649d1949302560d9446f435992ca0b06160835906321e7c1b98951278205649f989a086e70c643cf90850f4e19fc29e93a3292604ac1b288e486b30c643cf90850f4e19fc31387cd0fa224f458091632876199c2f080fb04b6148495542c186321e7c37d90850f4e19fc3ba92311d5e4514313853d06b20a8472991632746178c33382c10bc2148412d941d02564fac1b2836f8b5a23aa1b2c12112d90d6691889a085e30bc424e435783ae02ca1aad0290029043e4b380b3921223e447b88d711e60d5c48180b306aa241430f87c511f6195c087835911f9043e1aa89051a7216cc087890686b3235c1aa890511f223cc47b8357120602cc30f87c511f60c443c585b91216334c2f040b386aa24143e3890d07ce4f04841815902ce05a448080b30452383447d88ff09520a1447e435791ee195c47988d711f20d54482825d06ae24341f393f1002d0d5e28685b309ee355497f890711ea242c31b813286ab23dc32b835511ae23cc2868e9a86ab16dc4868903068b16b448386810a362402087c10f11fe242c1ea855b068a240c669937f077e24021a2cf2b069601cc480410f87aa156c087406388d6148ca418a510f6a1dac3a8806325a101d631a807481ef063407b4341a6a2286a19dc36913a90cce2b98fe2865b10148a5432388ea471a102cf2b04090bd6161913e8533139c7b2422b860e420c9e0838f0652454c11581670892295414c42e5807e464c34c42d98ac646ea169c2ff032505ee088817a85474274a44429d9526) (q (ReplayFast.packedGroup 6 0x46c0fb861f03c6210c8d2801924de44ec1e88613155252546cb8bdf036606fc122809316f20ed41d185b30652034485882ff1fba011c116941f0fd5011e1f5804720d241d2023c0ff01da0b0402380ef0d2e40b207fd0731f2203bc833409383ee0f4408d8005093e16cc049837905aa0e6c0af840901fe08b43f58635250d03fe23d80b301fe05cc0778f492042085c81f41739ef23c3410b8f8281ff3d0c80e8217207503be077810501fe0cc47ec40938b66091c937913b155206cc28886131a7243ec002849f16c2046c1dc842d06520bfc2e98531064a0d541f59077012603b67e184a720c5024e076804701261a5c3498fd51e5e48040b943558236001424f8221243208b2192c49f0a6231f483b82c19ee2129c7c540198196469442181e3048e43ec002849f0a222d8430f805f03ce070c32883af072a0c5400c8bdf030907060e081bf272e434a123d0fb016600142d985b711d223944758f0f11b506ee24e804f05e1046e002811b016643ec284850d0581046e002849f0c3e155c4ed8551064a11642db811b03c64694682824506520c240dd881511b906ee2a88005093e16dc08d81e3064a3414122855f0651046e35783650aa2155c002849f064a276c6ce90fb01960d542d980b30c3e091c08d8a090642198c0dd8373103a08ec0d0818105f623721b9c005093e0dca123c5b321f641fc35783650aa2155c002849f064a367487d83550166187c5048663048e0dce8e68d6086cb0e6c2ab43598b6641fa0fbc84703ed0d56a2a8550862b1b6433d84a70d590b062db831483ef0b040fb85b70166001487d8315893e23a446d88ed03ae18e4150855d237e1da451b867885ab16cc6c042c18c3e34bc0244233828204d20fbc50f0166001487d861f0b6e16cc0d89107024a118430984ed03ba34bc0fb8aef0c720a8473186f70de61dbc33c8233135e46fc4db4233854243442b189b083ef075c58641dd8a1e441c30984ed11b107661df8a9683ab08a417b419da27a05c6936832882670b542fb874c800b02cc2d98004825701a4a2e41199ba2094a002c5b7000a43ec47588db031223a2002c5b90b66001408c85b7026626e44d790fb127243ec095898303ae25cc1a885810ee21cac0b889a707be26741df89b682e30a7c28b866f136d04ce87d812b0266144c0a0c6e514b904ce31e90fb0c3e16dc42481331a5e2fea099c1d72426530c05383410c261a7c80481e3014e46ba08cc005023216dc2d98cb7197e075c0998c5f013e32f2099d0fb173e18cc65e942d026610c46574119800a16cc5a5411183ae2d22002c5b7000a43ec4878189123d01f61298501049500160a0858b21f601f437283410b7218f42db812b076a0e8c6b78af102220464002855b26be06243b589350f164e8c4964005875e1b944c0800503ea24da002c00512e22694218901b0902407a002cfa3000a3e846f18f9e8233511c08c8790822304444d9407d8b72032c87d861f0ca216dc0a0812b02e226cc0eb81112986426c053869f201201f2088c93d267e04420b8c0cb028216dc3288171031206720ddd1b71021067631b806d05fe06744b88133134a266c2189386833b43ec30f94c321364024029417182e243ec49b41718ab64d7c3b5878b03ae43ec3178b1702663b9c2f085e3126a14fc2a182171e3905062db85b921f618bc4ca8141173a2c5c09989350a362e6a0a0c5b7031205042b18cb8828316e44ca862f0c3e06245f188a718ba04cc37f8cac825718f483e846f055e0e540ce411ba1f641fa065c5b9019608cc8ba90fb121605c449e40d9a6a64492065c23301960d2c08d85b701b208cc8ba90fb02e2241206cc2330196177c8ba919721f616dc1d782c102562a340a08a510f7219fc06c85d30bc6000410b8f408283148c5d2412b8466032c1a5811ba5a21da43b590850f160772065c5b70466046c8cb90fb0582032c0dd86550c1a43ec0fb40cb823608cc0dd86550c4a18248cb90fb0c3e04ac413942b0196075415889c31512530c0ec814085832a1c0958b9c83ef27ec544926f17523b4c5c941dda2ba0bfc8f0411b8caa183408d8233037618948ba919721f605c40fb82c1243607744e442c1939a3b4c4e541f7a1f645d432a81bb046616dc0b8860d02361894304919701b2000403481f724de0b045698ed3158d0b0630f82c10f8a530c53842c1854207662ad942b03b22b3c3d988652906294419784310f6a2ad441787971da611b208dc2330caa18248ba919721f6187c2db817102362b4456f89d114fa530c55c806315b1046e3068a890276274c15089cb139a118c08d87bf13920c5498f42338b6e0d5432a862522ea0b04570919715aa16e428e90fb151e183c54d8aeb21be08cc853914686ab0b0432a862522ea465c87d8355173e2ecc5d5851d03ae4fe45da4355858206ec8ba835503ae398c37b876f237e339c1aa81d703760bcc3da8e630dee1dbc8df8f5b22ea465c65e4355a2ea26ba119c90b15d608cc57442c18caa1834160813b0a1207c2160c5b7151206ec32a9175232e0d543b8873f06b20b0452389ed08c60c543a68a3086b32a248ba8a3c86ab2a248ba8a3d151219548ba82c1151227b418a8a311e12299a160d17514c106ee0dd86550c1245d430f88eb15120b04a61921285830d540dd917511d62a2416091970b72) (ReplayFast.packedGroup 6 0x4f8c69e8b2f01fe010e0218b2f1a7a15640168299248a139c24f8005051e0a3418b85bb12f6097c4c24043a6b219845978d3d005a0a64273849f049a094c3758dc3021e010c00282eb021d010e9f182ec806f00dc3f9949c805b11bc322805900c200b469e84e700860d6c049861121120f440298645019a0e4c2678425034e1e6c1c88af10a6d033602f8645029603e416489e0812700b4311805900c2010c322846f1a4d010e9ac9245165e196c02d88d30d52139c2378fe10d7900b603080590c8a11bc3118093008600b40448f330e061872021c09300862cbc1ad846f116a035409680cd00ba1914311803701ba463488182ef0cb2413c36940dd88de010c59784e7033a033402e80590c8a0fe469e8043165e50fc23788b506b60354096803701260334273806100ba01643228623029a03740e5864516ae03b417e817704a217b412540eda4f650f42dd40dd8cae03e4029831b0ef9024e0218b2f06b611bc45a80d5025a139c02c86bd1106053406e8037040e024a06ec0cd052a1e32021c0d509ce11bc02184951f7603ba021c0d509ce34f403080590c8a11bc31186610cb6142424988d301ba0ab4076857500420d0c1918043289e436c9ba40ed89ce11bc35e838d1106513c86383b881ab139c69e806100b219142378623280a046c922916f055e198432d836b01da31345b18172819b139c69e806100b219142378623019a03544698143280a046c157866102e5050e31180d50c8a016423780cd00c2234c79986a9050a072c76f805d0b7503562738d3d00b2191423786590c22196c6269089092a3eec5b680ef00a604b492a830f061a25d49f0877d01f103362738d3d00b2191423786230d7a0e34441814b01aa184484493c9256e014c066911b0ef90356273846f0d7a052c69e80590c8a188c8628cdd0286035414288bf14be3eec9e0866101b90356273846f0d7a05340a588830036035406b8131135614da0a1d405248a19841b58c4d006d03e60668339273d03760a18758819b1b4c8a08052815b143c932406180b20374469846f019a017432286231d1a0da42738855165e03e46b493e1040a034c0308329015903e61b48b2f1d1a34f40fb805901ba234c2b7846f019a173402e8645232a1d648f280f883ef016406e88d30ade11bc06685cd00ba191469e8e8d06d22154a648b2f0b0615b42da80150eb208e407f40dd8cb6532202ec05d06d207dc9fe84e908de3eec02e805901de037430887230412029c7ab420988de188c5b68395256d03760fb805d09d20e9c2ab805908de188c322805d09d207dc7dd93fd01de0cf4391801925fe519c7b18803039603741ca84cf25420bdc4699371025a22fc4a4851704122f3c5fe934117d908265e48a91162e2f12077c0ef026107de02e80590c8a11bc31186610cb6143c28888d3067a16cc0b9c57517ba050e00f885880bb13a402c864508de283483e87ab1d0e198432d872311a62ab441487590b6e1aa42cb8595254203e202cc05d00b20aac15482a709ce491459782090261017602c82ab05520a9c02e850f0b9e101411d92fd006e04c419f8b5a80bb016415582a9054e11bc11d92fd026205cc788405980b20aa41558fa906d20aa4155805910de04c40fb940480b30aa4153823b00ba017c02c8a5b041219842748185028508ee23785cf014a0b3c02d8aae841311bc7dd86610a22296c74387190eb107de33081e7189906761ca91fc82e70aac153820916ca44320a1c559142d046e1ad924481ff156451540ed875619140a580ec81df052c3228f7b01db0e54a1040ad8ad615bc0ef82ef0159032e02f80510771024e320838d003e0ccc88785b11b7901f6945832a808f16cc0234071837a4332023c01921f6001424f8047145e046c0fb80b3075e16e41da83a30b6e01f404980cb09ae2604038898281973f145a1906b267e12ac2a388990ec5024e0498071136610c44b8409392aa26e2023c5b7000a046c00c90fb016607dc03e80470126156c9af8769210a46b2038c07126f625a44c3876b0f164e8a049c04721f6001405981f7023600642dc807d136625c44c0843109ae2482023c9af21f6001405981f7023600642dc807d1372011c0eb898312e6255426b83511e8e216c1f2407d801a269c4d280718c6a118c24f81d71a760a8476c4047823600640fb80b3000a127c87d8047001a118c69d89a5134e18e495e4047800a127c06581f7023616e400c804703a201f48b6832905fe024c6c8807081272604a0f898280fb16e400c80b3000a01f426b898713023e344c1407d8836011c0658019000a10b403889211305011e002849f21f607dc08d85b922ee055408d85b903ee117c002849f1b2243ec107839b074e10b400c80b3141209e4023933f0bca1e2c3c9876b0e721d9403e84d70286075c9fa933a80fb1a6c4c04047808e147407640478cee41842558fc0803316cc00c8247008e49bc89d812f10de21ac87d907f24fa046c5528019048e011c937913b025e21bc43590fb20fe49f43098d97033a08ec120807d0651011e87d835901960ebc3288019048e43ec002849f0a222d840fb80b30c3e0e5418a8a091b2e0c844378e4f025e12341ad85f30396214c0244019848e144400c80470b0e1252023c019048e184c2c28d968033074412390fb000a127c2888b6108f6))))) (q (q (q (ReplayFast.packedGroup 6 0xedc69a414583da09e430f8145031702b493a80b2828b0514155859d1bfd0516155859d1b6a03c401f80bf0572127c0c5915902890326310861f03c6032205fc621017e078c30f82eb0186383a0a7c3b701fd02fe05f861f015902fe00e828d017e005c04d82ab0c3e0e340a782eb054612142658326829f007414680bf002e026c143883b0c42187c31188bb05d60a8c89984851d4502fe00e829504f217ac04d86210c0e421c17f82f716022ffa00ec0bf05120abc0b1865d055a187c17482ab0c0617fc300860504ce4ddc6bf86d7294a1acc269801d029d02fe14482af02c6287c155861f0cbe180c300865d08a62f2c05f944b1fd25292157c61f05d218840f187791c1d0ab6824829a851317fc303861f0512099c1328b5685130a2415593771afe4ce42c5849f0c3e188c1c682ef29c21f0c6f28ea11d3210346f186bf07063a5c6cf8717029647bc5b888a529c902f630185ff017a1632155c6210c3e0a542dd42a98c46245a151c62111d10a665428d6a8513058c31081e30ef20a2214ac1630c42078c14a85e91c510a560b18621018509be3c087b70bf9045e0cc84ab022d09b642b8a76817309a405c425f8f62293212ec26f24e61772116cc2315aa097430f8cbd04be32bc1368cb703ae46fc3b58be5148e1e2c3e28c5f274632fc77c8c81194e08b4491426d8b6e097212fc09304bb097c12e8cb684bf2d2c12f8caf0c4217345f2935d148d097e4dd825d196e2d2c18c87a7148e19fc0908c5f0b6a4e8c65f425d93760c643d0876b15aa075c8df8cbc81db03b460b85ad182a062460e83190f421dac12e8c18831309b4076c0ed182a06242db8c1c828703ec20781428313062484382ff17760a9c17b8869183103b612f8c1b0aee162c14c829501da2a8a14cc25f183618bc8ae81d315450a5612f8c1b052a0a642f0429584be306c14a85e305331e2c3b5937b15450a56207819b03120ae443c825b01f60a166e78142812b156c15c8319012a1a0458093cf210e1e9c34c87750cfe482472485e1081a03ec0c1418988a630742db8c1503120f9c60e4189831209b62d98c16831330545c081891545097e12f85b51829097e12f8c190b72307460b83e7278e1e843cf9145210a485c5dd425d84ba46fa12fcc190b5230542ae85af04ba457c60e425d83ae2a8a07bc18d04b603dc3658176849720dc9e0412b8b964c9a040c0810255091e0408af2847702046844239810214aa11bc0812a4108260409478840b02048bd41f7810247620e5c081283906be0409280833b02049874183810237620c0c08123b505fe040867082f70204336417981024aea0bbc08110bd05ce040870882cf02048ee41438102490a08dc0810ce9045e04091fa821b0204898401d823a047c24f8113021a12dc00e410d8b3203fe07f8ea2803b00cc796811f27960e340a58081023e0474085801d00620edc33e859900023a647508d171d3a374c70780f5095d04262148122808b17340228726820344943118c7e81ff0d9c6bb40f9867e0d1c2d340ef85963f9a076cc15162e305a073c41b1b65037606f830b02ce039c0bf818121d63f6c17d40ad937a03744bc80ad135a4d044d140dd81ba03b4986804881db23c407689b5137e26f404f892681db23c4090892681bb23c449380dd077603b428980a704da36fa076c10101bb26f405689ad0efe268a056c8f10123024406e8979137a268c08080ad131203b42d689ba81db119428691f121ae1e043c285170e761d5c14f84d5118502b6048836901ba02b2048c0dd01da02441a580ad9e5602b2048c0ed0a1a03744bc89a3020203bc0c0809107c6249c39280190e9e265c794907881df03b44da89bd02b203bc4e7875281df037408089a312f226f4845850308d6145c75c899681db03b409289b50a1a03744bc89bd13120d440778091030205644d193b321de4ed2077c0ed01ba26d44bc898906a204944bc89a3020243fc9d940ed937a26d428680dd12f237340bf809102b2249c07789891346040407640ef8a1a05fc0ac8dcd0122037400c8109132e26f44bc89a3020211ac1f18e41211503b61a88eb527690376478825d124d03560538dcc819b02040bd40b1851e2c740c18a06815b265c4de89791346040479482a2810f045c4ee40838a3e3822040c0810106192c31380808107021c3d08751015a020c46040ad8ea2207a043d35b0101020e0418087115637f428385031126228428b8eb8810302043ee40858c7e2a0a040c081010a024e27b8046810b2084040850d010a21dc32b885d1d3620e446781d717f22352040c7f1010222c40418087010a39bc3aa877b0b822352040c7ed016202043f287d7018a1f02040c087010637f43aa8729008e135430f80810fae1f0469787e10ece38643fa85b5100901ce1868f4480b34a9416240438b9e02b200cc0431a7a00b400c923524ae16cc1b4834b26a615645328d3d14da043475e401980b2006401690f90032010c1b485ba80c34a8c1294059805a010c1b48019069634f42298c4b181a31040398c3080a70e1c511401989ce00b400c93e280872cbc02984e7093e0014021802d1b6d010e9228043165e1c640168f2b09ce34f424f82790d6a489c11b896300b2001414782eb052216840bc91771b9206bc4bc4059965e014e01693e308a628aa021c02d0086) (q (ReplayFast.packedGroup 6 0xd340468e1f1dca00fc9258108811b38a4776803f02124bdc8d0407f801603d2037c05f0d3901861d880610c42187c0378e23073602fc2dd406f80de030c030807f07360e9c025808d01b21a0c8c2916b028a002c05a8e7d1c6239ec1978215017902d610c94bd020238f4a2c93471d56390c24f8e4d011e02dc728408d80c2030c037807f07360e9c02580b5011a071458a80d90d06461474c8e97268e3aac24f8ea5016e3aa205ac0b50d06036606c8dc500163784084c219106902d613883a7230a051405a8e5d1cc24d1c7559459093e39b473281a7011e1f540848e70828b385c70a9459268e3aac70d849f1c4a023c05b8e28816b4614032800b036e02d473e8e7b065e4d1c0bd849f094e042c6cd82d728a502d610c80f304ae46ac03b407f8b1601a2037c61f0c4201bc2c585ba80df0e6c69083a71a3e01846838d2d0016344c06186210c0617fc30f806f1a1641bc13a807f04264c4a03fd34728b23aac23e8d251a6211640d38afc80df018468380c30016188430f865d016a112c68b806f058e093403f82e8816b030c30f86210b7601846838d2d0c0a006c05a86bd2542345a080c00b1cfa52f471f40c3876201a42c580610016187c311839b0186382c6838e171c22388c0798065074e096c0258e150046389406c8683230a51649a38e1b093e38a42ce8e03042e2b9c22593c881b3002c70580f310c5008e0cd841500463aaa061c0690016036468980c3042603c468540c381b20e9c68f8069073634840058d13017e162c216890b01e2342ca5e86db253e3aac061934681e3167469a40d98736002c01f80d91cfa3ac410c80f300ee1a2c37782831bdd03661d3803f00d20e6c05f858b0016036473d821901e601dc341916b297a38f42ce8ed081b3002c19780d901e2085408040f1807e162c00580f10d0646148b580bd020338c407ac59d1d1d03c60058dc51bc10366197803f0b1610b410c80f3121601dc34191851d560e04061c4a521b902fe2c5800b1a5a3a2476d83a7007e08640798ecb00ee0cbc341918522d63bfc2ce8e4b017b06d4935407d86ce35ca034c6210c3e16ea025c0691a3e012c683406180c201f205bc65f04ea069c7cd810880fb0e6c03e80bc8103412c0f1407d816e002c31086030bfe187c311860507624d4c2dd858b010204f435e82eb05de449415c80bf00fa0ca42d3830f21ed02fe09e8da5017e051c6c440bf828e2fac77d40818c42188c06c861f0c4202dc2dd858b017e35ec6b1804105d6002c6b982b9059602046b640bf8c3e188405b85bb26a60ec400582ef017e450419440bf8c3e188c30286bd1b5e368c240819f131102f63108d2107624d4c69680bd19f602fc67b8367093e1284a828d30817f188431180d8817b188431184a706ce036467b40b7816e3a5c030c05f00161884311865d03c6210c6e9837707ea018205bc00b0c42180c2ff861f0c46210c73a8d17008216ec1cd83b10b163a6475180b70002169c10b840124ee1a0c20891851d3a4d1c24f8ae70896430a05bc2771d51020610b82590402100203fc7ef150901a6020803f1c29007627d92288037188430f862315ce11f40eb84fb1975002e32f8623003a050400e8069001609e42ff86070c3e01fc17782eb064202046eb8d071c2206340c58a0503da00f4171801b1ad5020600e861f00d201fc177800b0c42187c31180ad0166030c00b81d7090a029c7cb81cc80ff002c310861f0c46379468b80f1015a02cc707947303ae1a247cb86cb0ff606aa034c65f0c4615f466d401d8c3e02b413c88d902c62c04477401b8cbe188c90e845080170aac2c5849f017e0ae40a281f90016006c03484bb096e0eac1d8807f01e200740ff8e3f1c9a38f420a8dca80ff01946ed8def1bd237ec6fa8ded04c2066c20a80f5268e008e94f8178803b01a4310801d017e05142ff800b0c3e0aac0fc84bb07620eac25b801b00ca052c0a6858b093e09e432f86010c4619743028023234a01fc42181e327e2040405e8cdb081205b47e680b70102062a05bceb71d5a3ac46f18d4e810303c4040868314f5008e7018e251c2e384470a8e1f082a0984011934680d3006c00e80bf028a17fc00581f90296053415c82ab0b16127c32f86030c3e188c32e860500d24e549c98269078202f40a78367016e35ac9ee8b71015a0cb400b40b7807e02dc6ed8e39031a281205bc1b5042a07fc05b80f11a4637ba0a7cdf91c963aec71180f104c2363205ec621234a20740f14069871a0aaa00dc2ab071a01a405f81450bfe07e40a682ab0c0618149ca939304d20f0405e8103215a006ca8540bd828a180c155939504d202fc0fc814b029a127c32f86231a5a0d9c67b813516e2472405e83b880d3051400581f90556162c24f84bb096e0edc6988d0b1a06348468d841500d209841d883831a52008e94f8208801707e400e849f0642002c68b81030efa053a005c0bf003a0c1c19081f90296002c24f865f0c4603fc09a93dd0045002e00e832103f212dc75284bb1d3237940788145000202fc15c82ab0b16180432e83ab076207fc74b8ea11c1e150c03f800b1a9907e60a280bf003a0aac2ff860705be0c84a534145855602fc103826503da007413c86210c3e05140a6814b015a02cc0c581d703a2030c3fb82a303f2005a0a2c2ab0b3e1674302880d028a) (ReplayFast.packedGroup 6 0xb2c6998eb71c8e475c0c1407f8bfe1814269406f801601fc61c8065007a019c00785df0c3e025c7448ea31de23bec6d7874105d60b2c2078ebb1c96066c12d806e812f197c30f86230aa613e203fc03d0016019c00785df0c3e188c6898d291a6233ec6968061081e0e7c690806b09f2487468b853d19fe1d0421e81951a361cb412d817280d300f42ef800b1d0a344c0f58e8080cf04f42ff860509a6003c01e800b0cba17c4310806903a2078c9a9827700ce01fc30f86211976002c303865d1986423c5fc8be9043e12b4a6b824f02de029c145407f8c3e04f400585ff0c0e446417f82e30326114a033c00b007a19742f8862100d2210c046827700ce34c47458e4d042e02ca033c067033212ac03f408d884e343203fc03d0bbe002c76b8e7d1a4238fc030840f04b201be10b810c80d3003c01e800b0cba17c4310861f00d202cc040859d231a3c0c126806f150a4c8c2558e7d04323482037ce250956385a034c03d0b62187c007800b0c42188c0348ad315ae2b04313835f139a2ad41628a7880d3002c01e8067001e19742f88081231a3c0c126805f075601a46838e1f1c4a382c7038e171c2a30e40cc840f2132475c7a940698c42044202fc00b0a09003e01e800b0cba17c432f85ff0c3e188c30284d50a9e017c09e84cd0b622b9c00d80691c1e389470580810332128c94c918d058e3c0c5be8e1f081e03ec0078e1680d313542ff860500be04f426686230cbe153c30f803d001616c4310865d0be2078c421951f0772032c59d86df014e12e2030c00b00d1017e005806100be01a661c80fb1a25018632f84d50a9e00f4005865d0be218846d58ef300c2360c1b3849f09423b5c2d8842702be359c4218e1e80c3044c3118b710016197c310861f0c46197489293dd1d42387ca00825305de005c542405f89aa188c0308d3100be33ec207853f00d233dc0898b7127ba347c0828cf280d30d9c24084a11a3e0e546904061807a01a403087312402197c26a854f001617fc30f86230c0a07ec24f84cd099201bc73a80ff2962044c89280410212383a037c00b0c3e0bbc17582c9065101a6005865f09aa153c32e85f10bfe187c31186051d1636c40fd8ea5093e1324175836701de0ae40a58d891c9a44941728e2480c314fc207843b0079017e6968d290c4634c4819853f001900fe26c8366807b01bc030800b00d2162c01f805f00fe344c72a8e311872478c8b58683001618843118dad00ee382c01c803d26a604dc6b9407f80be00fc034858b00de018400586210cba01fc0f1904b0366023461c80971c8e09648c894ba812f002c61c865d0c42078c82581b3003e4d4c2c58623016a01dc01e81371ada362c04b859b1af902d6341868b22d61bbca5d827f04ae38b2046c03f0cba002c310807f03c6412c0d9824f00be01a42c5806f00c234a468580b52975017e01f806900de018400586210cba02040f1824f00be02346948d0b1a2e343c2c5861f05d60ae492380b58db64a7c69a859b016d023632e800b0c42078c825801f049e210c9a98c39042e391c2c5808d1c7a52bc341918506fe38fc2cd8e50811b18843118395069a2cec71f8e43014e468409c929f011a35b202fc03f0cba002c310806f0102078c825801f049e210c9a980690b1601843118e851a2639547188e751872017c73d90e7069a2cec74080a7234204e494f8d73011b1a34782405f8b16002c30f805f1cfa0dfc38e914d05d60ae4923405f8016166c747403f80c2002c01f81bf252e374c02f808d1d0a344c6a488951cf50236046803f037e374c02f929700de018405a82171c8e350c44a8e3c816b002c030803f252e036c0df8dd300be00e4034861f0179023601f929700c206fc6e9805f00b600e4034806f0016187c04680db016a02f66948cf31a3e34641ee8d350872166c69040b5816a03a46ab40b58b1602d471e8ed1012e166c76040b58b1609cc3418685230a47bc1bf8d191abe166c6a9408d80163a146898d491cf60844139403f801601fc705806f1c6206d4689803f00c230e4742861f0102242c034858b0c4636b40ff81db0d0646148b581fd297e4584150859b159a39f46bc837f0f0e18e4231833522ad01fe037808100d2162c030800b0cba023405a8d291a1652f469a86db00fe166c94f8253016f3484a2c837f1aa102d6034806f010202342c580610016197461c80b51c8e394403f859b04a638fc6d68683230a46841bf8e43069a38f205ac06900de0204046803f0b16464ca5e408d8b1601bc0308d071c06023470f4081810202d468382171c0502d610c82bc8103002c6898e0b042a38c203fc0690b16188430f807f00de0184005890b0102344c7058e31187207fc8b08a848103162c0408d071c06023671480970b36385a040c0fb0c42187c54290871c12096c207819b035e342c01f823680ff01bc030800b1a52391c7428e1f1872085c0e494bc80df188430f806f0b7501c600586210cba06f4040406f81e2167c037807f00c201c42ce861f0c42078c2c583ab1dee38a477f8219007e2a142968ee109b235e2038c6210b3e01bc0f1807f00c2167477b804b0b163b847688e2906fe4bdc084406f81e201bc2ce8ee080df167403f858b00c218840378ef71da201041bf8717253e47bc3468d190212357c0388e2880df002c32e806f04a6))) (q (ReplayFast.packedGroup 6 0x1b94001400f80060ed400183b700de003c0058011003600747448df91df63bc407d840f1efe206407b9118803b188c24094b70019006e0378d87000617fc30f86230c0a07ec1d184c88023188c00894b7001a006c01f8d7a80370ebc001401180060ebc765400f8006197c2a983b30aa1000e0088041000600f400585ff0c3e1974302800f0be20ec4267801b1d51003e0078011007a16c43614011807a010432f88510bfe0044303801d05c6003c0d2803d00161974011909f0be1008e910800e803b181c00e82f90016008a020c60700be00f40258457001e00442ff92c1034a0b8c020405f801e00f402584570836048a025c00f007a002c32e85f10b6220b487b401d801e00f4005865d034203ac025801d229e0074025834d001e000c1dc84eb1049012e007801d084200f45058824803b019400e80610096017c0058011010230e403b868d0e6a01a202fc03d00c20074025801101020194007808b0bbe002c22d80e70bce0954a188e8e803b00f400e8065001e068400885df0016188494b86df0072016c033845707624b0424f805f1b42392c1b38d6c80cf003c01e800b0cba17c42148f8e80c3007401e85b1001e002c32e806080cb019400e4061874e01842f84065807a16c40078d3500c310a4390405f801601f4744401d807a16c4007801d0d86068402f860700220204005865d049a441202fc6070c424d4c40b401d801e068401e800b0cba17c422b909f001d004600e803d0022000c2ff86050082017c2d8820d0062122202fc3b10021010601e8457001e106c005860706da048c011c3290c42187c55d401d807a004422b800f0b620ec401192c101be0072011c00b0cba00f42d8918d00e2093400883b108ae000c2ff8605099e0b2c75182a90191007601e801108ae116c007841b000617fc3028715245d0046001800f0a2e00f42ef800b0c42188c32e85f10b6209dc6a09299231a093400f80350022341c70f8e0b1c2e3fc47038e0f00ca103412b82cb058e364c70881972132060490083d506ee5372008c6210c3e0072001c00f0a2e00f400586210c3e197400185b1073617c40088277231a019c683401180060e7c696839b1a52002c32f86070c3e188c68185570a8a004419494e701ca1752008c39b001600f432e85f10b621b0c0074003873600f42ef800b0cba17c461c85b1073e0e540018ecb1d123bc402080111c46017c08481eb0d163ba4377828104ba39aa008c00b1d1200f42d885df0cba1d7c6d08e4a8007008c24f800b007a0e54310862306ce000c00880390082012c36f8d7b03c64d4c04b93428023000c011849f06ce002c01e83950b6230e432e86210c46218c341919b0022078c9a9875f00c201fc9a1809700b61b7a04bc0a7079501fe01e85df001635cc6c186871ad90046001803d001619742f885b1001e145c310861f00220974033c24d003b382454240118006008c24f8367007a0e5400e800f0cbe35ac6c981911b760f2c0d080112801000e011849f072a007403f800b1872019c39892010006218a03fc00b007a19741e185f080cf002c01e8c390bbe000c0308067007a177c0058e8502ca3a02030c03d0bbe002c03040038016000c0208e7b1d8e38f47628da3081609640ce8dec80d300f42ef800b00c2002c61c803d0bbe01a4033cda11c86059472340619cf6368471e4023801600f432e85f10c4202347818843010202ca00ec00f007a002c32e81a5098a00742f882e10119007600784c5034a00f4005865d08ae226a00dc2c905d5003e00783b1001e00f422b8061001617fc30f86230c0a01fc264801d00ce025c2d883a715ce006c05a8e8f00ca03cc10b80b71c7e38f471c825b004502de005918d00e22df470a8e110046385a05ac00b1d16389410b8e4d231a01c204bc03d0bce003a033c00f007a179c77f401d8c0a17fc03f84c9001e00f4223844d08ae116c03380970bce16c477f86230c42187c00e888904da006c1a8800d016a136c583905306120ba205ac61f0c4608b49e78c82812f18142ff807f099200f4007806700c2025c22b800b0c3e188c1d38ae7003639ec10b8e15251238f204bc3a71d9501fe1cd800e80df188c09a4067801e00f475280671bca115c1d88ea30a820e6c7518ea50bfe181474c84c90942307a033c00b06550186007803d0bfe1814033806f1a5a1334030406f801e00f430f86230f7a019c00783992629019e0078067076234b2033c00b007a187c311865d00c2127c1b38cf702264f74892825308ae3f92030c61f0c46115c0fd400f80fe345c03f806f00ce33ec0078d2d097634840358d291a62103c030849f0c3e025c68f8f5323ae0bac16482cb016a346a04bc00f00fe0eac696407f80de003c01e800b0cba17c461c807f012e002c30f80b7073e0e547448efb1d463b2c20782eb01de01041648e4b017a3aea05bc49f001617fc30284c9075602dc74c8e971cea0cbc02084b10432085c7078277000102de005861f05d60b2416580b71d8239ec7668ead1c7a103412d819b042e08ea05bc00b008202dc76e8e7d1d6238fc20780bd8336096c10b81f6816f0104032800b081a3d4c19791d7096202dc05a8e8b042e393205bc00b1c72085c73b40b58016066c0c1816704b638c204bc00b1872127c30f8ef11de63a8425d8ed7082a0eac1758ec70592) (q (ReplayFast.packedGroup 6 0x71c00e93411811023e04781c71865023e016808b19ca1fac704408b93b222dc0cf8a6918b9021e3c7801d001a146c7048c9b038e3052040c17f0e2d01fe0238a0280fb45143b5855d21524852001c00321c101ee001881480f3000c4224077800621f2038c00311c501a600189f680cf000c22e406180061f1202fc0030df9016600188a68097000ca3340438006530a019c003163900be001936e804f00bc27a804700660d8c0138912806700bc27a81dc805f0124001802f1a5e3d54017c02f2722172c2e7803307ce27aa019d3910b9e27ca017c033122600cc017844b1a7a26a4021804b031e078c4f9931f0a62097c0cf8ffe80970ec40174043805e010c1d890288087000c017844f087e533c03985cb0066143c88a90450cc500ce001802f0066010c1d984f505de1b4ca61850f0b9e0194501404386c606c401380430b7d009e0138adc8067143c1b1803300961252019c02f0766135401985cf13521134225842d1a7a017c05380a100c232d4110934f04f20162030c5310dc248ca02fc02f0a1e0d8c2e78405089e10fc0398915208a48ca019c02f0a1e173c1b1840512f60dd41d89106805f0d8c287802f0b9e4a543728d3d006602ec4fa404b8c2648ca019c5ad005e173c94a80a506c6143c11184050e0a34f448a806105e213d437290c91d86038c07084090846009402f848b0132012c01993c105dd017e24d8ab11915012e00183bb0572122c5568131046a042c01982ef2096198c190807902c21c0489181170cf500ce00186d3279a165c454402f8a1e34f43f48071005e171c2da81e3006500be001802f00e2019c1b1850f1a7a012ca6785ad0b9604ac0f089f500c23b0c07180e1004a017c8bc8a531be6122c09f800305c619cc63f405f8b96533c1b1850f149e472c10180a8809700bc03880690fd20d8c025808f1d86038c2dd850f1226078c14b89dd04620dc41c48f12809700bc03880670fd20d8c2878d3d07fa170c32c80770096017c1c5842a80bf022448981e3052e277404e80a300e61f3c0b883888097000c321836301120184287931719ba012c30e805500be021c2b8407780d216ea017c02f00e21fa42878d3d0b8e16d40f28033800614c42208662805f00bc2e58360805f000c238807100d2019c1b1850f005e0ff41a385bb0c8603e40d682c3044a1872017c07708e201a41b1865907e616ec0018021006600bc1a488be80ef000c2388021006600bc034806706c6143c94d929502560ffc32c90c9068e16ec32185a705a222fc1618327122501c603883630dca0ffc761850f08e227a2038c6e501c60344856801f045e244c8418ae513b901a64d487e902d5019e03385b90b66174a033c0030fd20d8c287891300d2126c30686130c2e186c9f281e100f6170c2dd81e30112167414b881300cd01a600189130fd20d8c28780690ba616b432185930b360a5c40981e3071202ec24a80270772184ca4c90a080df1e7c8429493129101a603d85e90b62110c7ee832880cf073c05189dc80cb000c91140618c361ff402a931680bf0dc45d09080804b00940a8847309350176166864c80a7000c331404b800630440f44041800614342e7800f01aa530c0538f1124ca428c0f38aae807f524c00ec01d00a613bc023804b003a014c2dc84ef008e30bc0208c29007e2a9c43d849f0c5e2c5c0e98b1b22ba01740cd818900be30141a8874903721dac207843308621e2c0d4823880bf239400e805309de011c0208c290b7230bc0308b1a807f017c472803f003a014c2778047008230a42dc8c2f00c3027c616403f803a014c27780470b7230bc0208c29007e309c602843100be00640c483510f5e30b201fc01d00a613bc02388e500be00640c48b83008230a42dc8c2f10f616cc01f8c2b180a0d44066405f803a014c27780471635014e00e85b700a624cc00e895b008e13d44cd898b003a011c26a897d0092000c31982a111ca1f144b6835127b615744cf4053803a256c0e38048809716cc61540418b6e007201fc0a70b9e47d422583c8803b02b400e8453007e00745df403f854e02b418c879f210a1e848a280410b56007461585b1007d010600e8c2c807f007461780ad003a114c18c879f210a1e9c33f82b90c4e2c048b186670bc2096c0cd887b007b0c140638142803b02b401e809b06321e843b5801d012a00fc48581d7237e336201fc003015a00f45a288e5007e1134058403f807a00742ad829d0159007600e80ad007a0c643d0876b007e005c0e891bf19b216c466a403f800600fc00e80ad007a0c643d091450ed6189c47287df19b22c745f7403f815a2d1401ec03d007e00742da8b58807f02b4a0d8003015a16d447285cd19b22fc432b8af70182332a01ec003015a239401e850d16a6506c668936f17d900f666280ad0182333a011c3190f3e42143d3867f0c4e199c58085e11d3e0c0c18081ca803b506c056401b853e2bc406e8d6080230c1c014832706520a9c84193c1251e3d440b4822b0f95003e001811480170ae402940038006188432e800b00a2078c6e981bf1ccd002e00183b70022002c1b3849f024a003c30f862311e207ec00186e51b99002e00780030016188430f865d1c462a1437282528023000c32f862304661974005801104a6003c310861f0531003ea66800f0c46000c32f81408023) (ReplayFast.packedGroup 6 0x56402640098012004400989ea80130044009800914c60c643cf90850f4e19fc3138011002e191c8b18b010bc2199c13e827b081e066c00c8305057224ec005401980264b1440d8176801300240088032801300640088013005e002401e93f1144500f6229910b1c8900ce0098a0e80330064011c02306310066008801314b1004600b8013003200cc31383190f4e1e7c33f908500b20ae400880412782056400e93f31166338c8b18b010bc2199c293827b0079010600c803300b200440098bff01162522008c045237a004402040598066191c02c80450fde112c1758669240d016600e83190f3e4214313803300260064323923119c62c04333827905a501060098b0c8067189c00c845306321e7c84287a70cfe0ae4009801710fe30fc58085e10cce458c13d819b007900660098033178600cc0098019008a2c32019c0190a1a00bc01980130fde2c7a00cc04100b20064229828f003a114c32382d326390066020803f00b200cc18c82a7003a1e8c009851b02b622bca06805f003231741df8cb880bf325c1df8c5080b300fc019801306321e848a28ce118d600741df91f10b62337a01fc3190f3e421401f89488083004c929401780820d1400b404180262412011c79f210a00fa00bc023138a005c01189c6802f195c00b9083043e010401183190f4245144e889d71432170400e83bf13910106011801313a5008e00980231556004c0118041008a1fbca0d890b00662a62011c041002e16d401191bd008a004453840238b6a242c18c879f210a1e9c33f882b0c4e008a026c477180d0106419801315be0c643cf90850f4e19fc31385b51216008e8b18667160217840cd825b0395005e22980130046005c53889c5008a2522011cadf13a6011453f4017802e2704537882300ea008c485401788a616d44858017008a20cc0118a8a802f16d4485880b0046270a009c3190f421dac02c80170ab207442c0834b237e004c02f801d08de186c23082f3024a284c89a825f08a9005e18c87a100260184288807b002e0bcc09280790492061200bc05903a2005c009805f00c214440208d99091607443c6827901120f9c6a3861b00f61724309860d00b201c4237819f06321e9c33f87a10ed6013403e92151c4217945e4404180be004c0e8806100f617241f383190f42451400e804d0aee191c020807d0aba46d410f80a10b760e243e7407d80be186c0098319003a11bc5e3815b12b101ee02f86131b2e004a03cc05f002611bc28883190f421d443b5801d08c246fc2c0834b05e6049489a804112b230dc28c94ca80bf0f9c0098061005a016403e8559012201e403d812d025e189c026801d00be0ac44ac855d03b1024603d801300b201f42ac807906321e843b594850696485443a407d83a201ee18c87a10ed616041a58013237e01e41798f31144d01e618c87a10ed6004c02c801703a216041a58079290a0494179407986321e843b58059002e07448df806127e2284a02fc3190f3e0ac402f86290ab6309433c846b0039017e5e3807918850136009805f00c2013403d80590aee005c05081e680bf013404d83190f421dac02c801703a206fc8df805e80f70c643d0876b00b215640e8871e809b01342298319054e1e8c03d80591815004e00983e6809b01645dc401380b20c64009804d01221e8c5dc82a7181601ee313826e809b004c18c87a10e721dac0268133056a09aa026c3190f421dac02c8061002e074402691bf047e017e8418bd2809b016418c87a10ed601840e891bf17a6420c11e87610495010602c80168027004c02c8bcd0c4e0c643d182a704de3152009c04d06321e848a2807b002632842ae801d236a087c8418c1a8027007400983190f4e19fc3d0807d275d004e02f807b054e018418c87a10ed615dc323857b0bee115428d8013008203b203dc3190f4e19fc0268bdb0c8e018402f8bbb008a4e8c009405f80b20c643d0876b0ab207448df8a3e809b0c643d0876b009a074403d805900be09ac18c87a10ed646fc605405f80f60c643d0876b009a07448df8c18809b018402c855900f61724323809500be0bbc36986e5009a433c129409580b201ec313857701da2a5404886d50aba302a048c31906221e8203dc059002e01ec18c87a103a21dac77a83190f421dac0e891bf0b62327203dc1d100b20c643d0940906a21dac149405980c201ec02c806100f60c643d08091273a0bca048c3190f424514030807b0ed6189c3ef809080f701ec03085cf11de497c476409183ae2a7203dc3190f4e018403d835d11d901ee18c87a10ed61b9c5134077a34a3d8a030c077122615dc3f78b1100c227ba03bc91301360c643d0876b237e074400b879f210a451403b82a70b56018484b8a8080ef0c643d0876b291a46fa039c61300ed0116020850d1d3616d403985ad241e0112039c041237a0cec2868e9b19b6090c04b40418a1a01043728b4f1b9a483402786d08083025419480730082157c03d8017012101ee286807a8123024c0484073812a024c194832b237a481c22c844500e60baa04bc329012619cc05c86b7053e481ca3284eb0f7a176204ac041012a4ab49e48ada812b143402982450126010400b8090811f13bc023408b86321e7c84287a70cfe0ae443986270bc22c0470486670a42096c01e408788f6021c047802d0116)))) (q (q (ReplayFast.packedGroup 6 0x1060238040805b011c0164077808e01da06ac047164102160238bb88017021400540cd808e2c62065c0470e6d03260238a1e818f011c4ae40c3808e0a6a060c047144502fe4ff800a817b011c91d40b9808e2ef205bc047152102d60238a028163011c5e440af808e3082056c047164902ae02394428153011c50e40a7808e2892052c0471441028e8cb800a814318fc005409f8c76002a04ec0471879026e0238c08812f011c4b04095808e30ea049c04712550246329800a811f1954005408b808e2c7a041c047178501fe0238bc480fb011c1798c3e80f7057c071820a80f3011c4e34075808e256202cc04701d900e6277800a800f002c02380071fee16dc05981d712bd001e00585b90046001c8ea800a800f00e490e800b008e16dc4218fb900ea001c82a84a312b1001e00585b726a613d41cf8059076e44948268f3b1f4a1054255800680eb002c82b8d81209a01d4253905509ee14c203ac995290608b201cc00b016601242db807503ae3fdc86981e700a200e402b8f3b0f3a3e2203ac04712bd01c60238a7280df00d43f981d480db002c02387f3166a0c72032c04713bd018602382e680bf011c4b08f8d12b9016e51480478016011c329805a80bb18bc318822c80b7002c00e85b3011e024c02685d30a6200fc82f4059801613541d583b116850156291851b1489013e7df905f09464172026c5b90015011682e905f09463eda01fc523007d010658b8b84801300047f58009205e3cda004c041042e3cfc0048f38808340c40049036807f146c4c6403d8016011c28888de806702cc0058047030d008e2d9800a8043125409d87ab093249bc0108023001600c418f8661008e00b408c40318b6e002a016c5ef1b51008e005926f004200b42db81e7002a008a017c00b008e271c5118a29144a416482e8b170a7e2f02016c00b0f5649bc24c80050b6600bc18b8dc301a200b2017c00b0b7212542d986610f5649bc0108c57093200140238e5b04c64ce450f802d87720a440af40218016001402380211f7619842d9836b0932013c02d80551cb609442dc82631b0a287c451402380fe002a00dc0df21f90066a568012802f118c3188678802b00c40e04005801613a4002801505ce1c8a00ac02d002a144400584e9000a277a00ac02d002a002c274800502d5005600581f11419004e2a889db0a75004627b800a800b127c002400d8ac618bc16c83bf08ca1e049ec938116bd00260048ab6801702b4004c0090b5a0074005831900de0024006801b0a22002c8ff8028801b00640068011161e0044009800d001204845084011802600340088009002e00542da8121142a14a4509401586321e9c3ba80151621004e00680110016002400b85b5002500569f58aee80270c643d3867f129200540118012802b00545bf40238a5229045e9401586321e9c33f877500264fac60193a317a5004e60093a317a1003600980090036048400a81d1001616d418c87a10dea00340088017004600bc731851500b900be0058011001a002400985b50632006c090801503a2005c011802f0f3e1bec3d386dd0f42189c1598129024e00cc3cb85650ace00f45db8ceb11a207d4878808304360874181830101e6081201ec00b0022003400480130b6a0c6400d8121002a074400b8023005e189c15987a100661e5c2b38565024e04a43d3867f007a31bc5d688bd00da1784580811b06060c0407d842f02cd00f618c87a10e7213742418a41110a091a017ccf118f22904673402386321e9c3ba8627004600bc26e864d056600cc96e89b88067119400e402f99d24fac5d7402386321e7c84287a70cfe1e843a886f50046178c2f0827d04f614a431388b918da2eac8b18667085e398c0cd812702ee0074360815d2769006e18c87a70eea006a009c00b0052004c90989ef0a5227c2006c00b001a00a44f1400d80160c643d3867f0eea00340088009002e16d4019802f024200f49d18ca127d6327a01ecc5327d63152017c017002200cc18c87a70eea00ba019cb95172e14a45cc402f947e4fac51e401b8022005c47588ed27d6236a008c0090b5a004401790830036191c10f80ae805f0024009801b142a284c29485ad1421006e004800b0026004400d865700520a9c84193c1264a04842d6801d045205a400a81df153e0a9c18c879f210a1e9c33f87a1228a056c1169217198231849d18cb08037002c01f40198b5a0022008c011002716d40044011801600240088013003216b45138529144900662e683190f4e19fc0908019018a006a00cc12106321e9c33f8019003725249d18bb88033114c18c80ed003a16b415388c7186e1e7c84287a1228a231c2d58c348027002422983190f3e42143d09145179216b415381f2802305ac005c00b11da00242da800b11de0024005852906dd002e004800b008a17342da888f067614340a080090016191c02282ef0a1a1b4c74d400b8022002c18c879f210a004c5918b0104f20ca417f80ab057e4402009c0110016002418c879f210a189c58085290cce09e417f83290b5a2c82008c0110012048400b941b06321e7c8429163210e114c15c801d0a4e1494580883d04fa09ec1424011801216d409085cb0a1a0194589400b801216d4286800b299213c4592801b1625002e00e8009002a0c643d0875116822cc45b78b13276a) (q (ReplayFast.packedGroup 5 0x1341d88007076e0e7c05981d71fea3c7c35f84ab1ff6006c7fe400f805e487401580090142013400080210aee242c1db86d3006a054406981a3018600ec0398967001e012c0be403b806a054406f8009000202ec1db86d30142019c9b5820a801f0024050800f12ce0b6c02b87fc806b002400080a1076e00842bb86d3023e01a2017c0210166017c03a402b809a000405d8021026a016c053802b1f2a0ec403c8007162e150c052402b800202ec026805b014e239c00482b900b205d40544021806202bc00080bb009a025400482b9134a011c8d687b50e7226040ba8eee8013008c04980b30576025a000c09f00020134018802b005e0084004402f8002028c066402b800201c2010c5230039002605680010116000458b80d4800302fc0518001001203840aa40098012028c00090c10042013401a809f02a6055408e80df01860be42ed803b016d0026051943500030084026809f006a000405e8cf9001200ec05940098186032a000c001009a027c2e940018042027c01a80a3000200240af8031108602cc024802b12cd003e4b38031108500260008021009a00d40648419084a001c82e8009194614fc0634009884a10642aa4001808a0024070802f006a027c02090470042028c20d83b9006214c4369800f011e183c17b82f90002014c01e8050800300d4000823f0482259c7be8fbf260e3d02004c02f006a027c02091b70042028c027800f011e00c430782f705f2089c00487d5077214ec2a88e3b00a30f4ca484009811e183c29e92df0aaa02cc1d38008809f028c2988044805f00d404f80410057013406180c9005e00aa022c0a3009e01d2017c04d0192030c0518107000e232c05180e50a7200bc063402b8fc60112010c04d013e00d401080c3019202ac08180cb0fc600ac1d18041008b0bdc307808e8083013400080a3017201fc05b804503ea00c428b8041010500ae37280210206013406480c30196028c87290c102ae05f401580b4804301441da80210dca396c2ab40518dca028c1d180e5076a001c02890e5218205f400e8531014a015406e405181ce013404f85d3014603947df84a700e900be2a2853f1fad008602890ad075e023c306802100a200c40f381bf0386210c0268077076a027c06780fd18e201b46e88cdb0aae00ba01ac09f01d602fc04480a3041a356401a94372892007c037905120ba028c0748fbe81d702fc04f834081d3129c05c403b80760002073c04d20a2008c2e940e581ca027e04f808e81cb01348c14035841a083c01a91c481bb15147eb401b80363afa06dc20f00c2043a06cc425007a00140af833708e21252023c047187d) (ReplayFast.packedGroup 4 0x4491b40058006005400d4003800e003c01e8001093a0dac24b8023003603149df81850022007c124889c80030014000801b0cae0024018836b0046000a002c01b00020e9c007803d03e20ebc1ad836b009a009c0118005025a21bc01485d3006e007404c853107a2002a000c125004600c4007803d0036001424a8013018a04bc003886f0002004417f8019003e07440f18007009a008c018801b000a017433387b505e601f4043809c803f01340138031003648dc2e84013801e00f424a847324c6007c30d8009009a009c011801b000a001c55681bb0772004c06f831322ee082c0a482e28027003c01e81bb077201340138023000a0094009802d08be082c019401f801e00f424a801d08e201340118031000a0e8c1cd815f01b2023445680e301c20324012801f1bce01ec06d82b9007e3f2200fcaad003e003c01e8005092a11c4011815f073622b404680d9004e00741e583a308e6006c01080990015008606880d7006e480a00dc031009a009c0118005010601fc04280b1003a018c03a400b807e3d3c83a8f9320e20f64418400180160002008c2f50001003e048800080130284003c061000300040088023000200e400480a1004215dc003935305ba0a9c02440078042001c1ab8fce800f0084007800706ae3eb2003c0010042))) (q (ReplayFast.packedGroup 2 0x18bc00284670cf1001e05981d705e6156c9bd87690ee21dcc39f86f9056e17ec243834f06a61ed43bb862f0cca163c003800508c63baa003c2a508d219e2002c7b50eee19942c78591082a01ac0f7808106f9000e006801c8003006c0038d4700060194007803d000212741b584970f9e001400380230036) (q (ReplayFast.packedGroup 1 0x26c001809c801b00c400280828017195c0414009800a00c406040078062022c002c00100b202cc0eb8ef50ed61da40038127025202cc2ad82b3002e) (ReplayFast.packedGroup 0 0x2008c04b4001801a00c400280070012000402c800b0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40599 : (runProg 6 (evenMask 217) (s40599,get4 s40599 0) p40599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s40599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7563 u55 55),(R u1 Z4 1)⟩,⟨Z942,(R Z4963 u14 14),Z942,Z942⟩,⟨Z1973,(R Z5578 u29 29),Z1973,Z1973⟩,⟨(R u121 Z2950 121),(R (R Z6348 u55 55) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u22 22),(R (R Z5068 u22 22) u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2151,Z5756,Z2151,Z2151⟩,⟨Z3341,Z6510,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1571 63),(R Z5220 u22 22),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5968,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3609,(R Z6700 u55 55),Z3609,Z3609⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4862 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1789 u36 36),(R Z5433 u32 32),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6148,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z6987,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4115 u14 14),Z7624,(R u65 Z23 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4984 u14 14) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u71 Z2018 71),(R Z5619 u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6384,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4607 u117 117),Z290,Z290⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5116 u32 32) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2194,(R Z5783 u117 117),Z2194,Z2194⟩,⟨Z3386,(R Z6550 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4779 u12 12) u22 22) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,(R (R Z5242 u22 22) u32 32),Z1637,Z1637⟩,⟨(R u63 Z2411 63),Z6002,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3663,Z6799,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1853 100),Z5479,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2651,Z6200,Z2651,Z2651⟩,⟨Z3859,Z7100,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4211 u22 22),Z7727,(R u1 Z39 1)⟩,⟨Z1112,(R Z5018 u14 14),Z1112,Z1112⟩,⟨Z2058,(R Z5641 u32 32),Z2058,Z2058⟩,⟨(R u121 Z3058 121),Z6424,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4659 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),(R Z5148 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2230,(R Z5811 u117 117),Z2230,Z2230⟩,⟨Z3446,Z6602,Z3446,Z3446⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4815 u12 12) u29 29) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5274 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z6044 u80 80),Z2461,Z2461⟩,⟨Z3716,(R (R Z6847 u28 28) u55 55),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R (R Z5514 u29 29) u32 32),Z1885,Z1885⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6248,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨(R (R (R Z3975 u12 12) u14 14) u76 76),Z7268,(R (R (R Z3975 u12 12) u14 14) u76 76),(R (R (R Z3975 u12 12) u14 14) u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R Z4316 u29 29),Z7799,Z87⟩,⟨(R u7 Z1146 7),(R Z5042 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5721 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z6466,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4741 u12 12) u14 14) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,(R Z5173 u84 84),Z1392,Z1392⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5839 u117 117),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3519,(R Z6650 u55 55),Z3519,Z3519⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4833 u12 12) u32 32) u76 76),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1746,(R (R Z5294 u22 22) u117 117),Z1746,Z1746⟩,⟨(R u57 Z2516 57),(R Z6100 u55 55),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3760,Z6892,Z3760,Z3760⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4926 u14 14) u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5552 u29 29),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z6306 u80 80),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R (R Z4007 u12 12) u76 76),Z7494,(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4042 u12 12) u76 76),Z7584,(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R (R Z4970 u14 14) u29 29),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5602 u32 32),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4556,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,(R (R Z5094 u84 84) u109 109),Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5765 u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,Z6518,Z3355,Z3355⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1581,(R (R (R Z5227 u22 22) u29 29) u109 109),Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z5976,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z6725,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4866 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1796 100),Z5457,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2611,Z6158,Z2611,Z2611⟩,⟨Z3826,(R Z6996 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4131 u84 84),Z7674,(R u65 Z27 65)⟩,⟨Z1054,(R (R Z4988 u14 14) u32 32),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R (R Z5626 u32 32) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6398 u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R (R Z4634 u109 109) u117 117),Z294,Z294⟩,⟨(R u121 Z1276 121),(R (R Z5120 u32 32) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z5793 u109 109),Z2204,Z2204⟩,⟨Z3413,(R (R Z6566 u28 28) u55 55),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4799 u12 12) u29 29) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5258 u22 22),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2418 63),Z6010,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3675,Z6814,Z3675,Z3675⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1857 100),Z5488,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2693 116),Z6212,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3863,Z7202,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4222 u22 22) u109 109),(R Z7742 u28 28),(R u1 Z44 1)⟩,⟨Z1121,(R (R Z5025 u14 14) u117 117),Z1121,Z1121⟩,⟨Z2064,(R (R Z5647 u32 32) u117 117),Z2064,Z2064⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6432,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4667,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R (R Z5153 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2236,(R (R Z5819 u109 109) u117 117),Z2236,Z2236⟩,⟨Z3471,Z6612,Z3471,Z3471⟩⟩,⟨⟨Z531,(R (R (R Z4819 u12 12) u29 29) u76 76),Z531,Z531⟩,⟨Z1706,(R Z5279 u22 22),Z1706,Z1706⟩,⟨(R (R Z2477 u46 46) u64 64),Z6058,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3727,Z6875,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4910 u14 14) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5518 u29 29) u32 32),Z1898,Z1898⟩,⟨(R u126 Z2813 126),Z6260,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R (R Z3982 u12 12) u22 22) u76 76),(R Z7291 u55 55),(R (R (R Z3982 u12 12) u22 22) u76 76),(R (R (R Z3982 u12 12) u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4337 u109 109),(R Z7822 u55 55),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5048 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6476,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4745 u12 12) u14 14) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5178 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2271,Z5844,Z2271,Z2271⟩,⟨Z3545,Z6658,Z3545,Z3545⟩⟩,⟨⟨Z631,(R (R Z4849 u12 12) u76 76),Z631,Z631⟩,⟨(R u100 Z1752 100),(R Z5301 u22 22),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2525 57),(R Z6112 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3775,Z6896,Z3775,Z3775⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4930 u14 14) u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1952,(R Z5557 u29 29),Z1952,Z1952⟩,⟨(R u116 Z2911 116),(R Z6314 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R (R Z4014 u12 12) u76 76),Z7506,(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4068 u14 14) u29 29),(R Z7591 u28 28),(R u1 Z15 1)⟩,⟨Z969,(R (R Z4974 u14 14) u29 29),Z969,Z969⟩,⟨(R u7 Z1990 7),(R (R Z5609 u32 32) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6366,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R Z4574 u117 117),Z247,Z247⟩,⟨Z1224,(R (R (R Z5102 u29 29) u32 32) u84 84),Z1224,Z1224⟩,⟨Z2177,(R Z5770 u117 117),Z2177,Z2177⟩,⟨Z3373,(R Z6532 u55 55),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4770 u12 12) u22 22) u29 29) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1590,(R (R (R Z5231 u22 22) u29 29) u117 117),Z1590,Z1590⟩,⟨(R u126 Z2393 126),Z5984,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3637,Z6735,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4871 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),Z5466,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6176 u80 80),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3830,Z7031,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4151 u84 84),(R Z7690 u28 28),(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R Z5007 u14 14),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2044,(R (R Z5630 u32 32) u109 109),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6406,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4643 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5125 u32 32) u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2217,(R Z5798 u117 117),Z2217,Z2217⟩,⟨Z3424,Z6574,Z3424,Z3424⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4804 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R Z5265 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6018,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3691,(R Z6829 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5492,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6222,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3880,(R Z7217 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4227 u22 22),(R (R Z7753 u28 28) u55 55),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R (R Z5031 u14 14) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z5711,Z2070,Z2070⟩,⟨(R u116 Z3106 116),(R Z6446 u55 55),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4709 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z5158 u84 84),Z1378,Z1378⟩,⟨Z2240,(R Z5825 u109 109),Z2240,Z2240⟩,⟨Z3495,(R Z6626 u55 55),Z3495,Z3495⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4823 u12 12) u29 29) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1729,(R (R Z5285 u22 22) u109 109),Z1729,Z1729⟩,⟨(R (R Z2503 u80 80) u128 128),Z6068,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3735,Z6884,Z3735,Z3735⟩⟩,⟨⟨Z864,(R (R Z4914 u14 14) u84 84),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5537 u29 29),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2821 u117 117),Z6276,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R Z3991 u12 12) u76 76),(R (R Z7413 u28 28) u80 80),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4392 u29 29) u109 109),(R Z7841 u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5735,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6490 u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4749 u12 12) u14 14) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1484,(R (R Z5209 u22 22) u32 32),Z1484,Z1484⟩,⟨(R u100 Z2279 100),(R Z5863 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3551,Z6674,Z3551,Z3551⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4853 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1756,(R (R Z5308 u22 22) u117 117),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6124,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3782,Z6914,Z3782,Z3782⟩⟩,⟨⟨Z922,(R (R Z4934 u14 14) u22 22),Z922,Z922⟩,⟨Z1959,(R (R Z5563 u29 29) u109 109),Z1959,Z1959⟩,⟨(R Z2928 u128 128),(R Z6324 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R (R Z4023 u12 12) u76 76),Z7517,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4093 u14 14),(R (R Z7596 u28 28) u55 55),(R u65 Z19 65)⟩,⟨Z982,(R (R Z4980 u14 14) u32 32),Z982,Z982⟩,⟨(R u71 Z2010 71),(R (R Z5613 u32 32) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z6376,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4590 u109 109),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1231 u84 84),(R (R Z5109 u29 29) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2186,Z5776,Z2186,Z2186⟩,⟨Z3380,(R Z6542 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4775 u12 12) u22 22) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u127 127),(R (R Z5238 u22 22) u32 32),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2402,(R Z5992 u28 28),Z2402,Z2402⟩,⟨Z3645,Z6753,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),Z5470,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2644 116),Z6188,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3837,Z7084,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,(R Z4183 u84 84),(R (R Z7696 u28 28) u55 55),Z35⟩,⟨Z1105,(R (R Z5013 u14 14) u109 109),Z1105,Z1105⟩,⟨(R Z2053 u36 36),(R Z5636 u32 32),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3034 57),Z6414,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4653,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5141 u84 84),Z1341,Z1341⟩,⟨Z2223,(R Z5803 u117 117),Z2223,Z2223⟩,⟨Z3430,Z6584,Z3430,Z3430⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4808 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1692 65),(R Z5270 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6030,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3708,(R Z6841 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4895 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1866 100),(R (R Z5510 u29 29) u32 32),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6236 u80 80),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3884,(R Z7252 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4239 u22 22) u117 117),(R (R Z7762 u28 28) u55 55),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5036 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z5715,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3197 126),(R Z6454 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4734 u12 12) u14 14) u22 22) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R (R Z5165 u84 84) u109 109),Z1388,Z1388⟩,⟨Z2245,(R (R Z5832 u109 109) u117 117),Z2245,Z2245⟩,⟨Z3505,Z6636,Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R (R Z4829 u12 12) u32 32) u76 76),Z599,Z599⟩,⟨(R Z1735 u36 36),(R (R Z5289 u22 22) u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6084,Z2507,Z2507⟩,⟨Z3754,Z6888,Z3754,Z3754⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4918 u14 14) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1928,(R (R Z5547 u29 29) u117 117),Z1928,Z1928⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6296 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R (R Z3997 u12 12) u32 32) u76 76),(R Z7475 u80 80),(R (R (R Z3997 u12 12) u32 32) u76 76),(R (R (R Z3997 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4429 u32 32),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1182,(R (R Z5064 u22 22) u84 84),Z1182,Z1182⟩,⟨(R Z2131 u109 109),(R Z5743 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3323,Z6500,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1496 u94 94),(R Z5215 u22 22),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2291 u76 76),Z5960,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3570,(R Z6688 u55 55),Z3570,Z3570⟩⟩,⟨⟨Z685,(R (R Z4857 u12 12) u76 76),Z685,Z685⟩,⟨Z1765,(R (R Z5423 u29 29) u109 109),Z1765,Z1765⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6136,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3787,Z6968,Z3787,Z3787⟩⟩,⟨⟨Z935,(R Z4959 u14 14),Z935,Z935⟩,⟨Z1966,(R Z5570 u29 29),Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R Z6334 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7527 u28 28),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4038 u12 12) u76 76),(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨Z943,(R (R (R Z4966 u14 14) u29 29) u32 32),Z943,Z943⟩,⟨Z1974,(R (R Z5581 u29 29) u117 117),Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4531,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5070 u22 22) u84 84),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5759,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,Z6512,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1572 63),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5970 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3610,(R Z6706 u55 55),Z3610,Z3610⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4863 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1790 u36 36),(R (R Z5435 u32 32) u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2590 116),Z6150,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3806,Z6989,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4121 u22 22) u84 84),Z7627,(R u65 Z24 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z4985 u14 14) u32 32),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u71 Z2019 71),(R Z5620 u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6386,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,Z4616,Z291,Z291⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5117 u32 32) u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2196,(R Z5784 u117 117),Z2196,Z2196⟩,⟨Z3388,(R Z6554 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R (R (R Z4780 u12 12) u22 22) u76 76) u117 117),Z436,Z436⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5243 u22 22) u32 32) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u63 Z2413 63),Z6004,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3670,Z6802,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5481 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2656,Z6202,Z2656,Z2656⟩,⟨Z3860,Z7102,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4213 u22 22),(R Z7731 u55 55),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z5021 u14 14) u109 109),Z1114,Z1114⟩,⟨Z2059,(R (R Z5643 u32 32) u117 117),Z2059,Z2059⟩,⟨(R u121 Z3059 121),Z6426,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4662,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,(R (R Z5149 u84 84) u109 109),Z1369,Z1369⟩,⟨Z2232,(R Z5812 u117 117),Z2232,Z2232⟩,⟨Z3449,Z6604,Z3449,Z3449⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4816 u12 12) u29 29) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5275 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z6050,Z2463,Z2463⟩,⟨Z3719,Z6860,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4906 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R (R Z5515 u29 29) u32 32),Z1888,Z1888⟩,⟨(R (R Z2744 u54 54) u61 61),Z6252,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R (R Z3976 u12 12) u14 14) u76 76),Z7269,(R (R (R Z3976 u12 12) u14 14) u76 76),(R (R (R Z3976 u12 12) u14 14) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4319 u32 32),Z7800,Z88⟩,⟨(R u71 Z1158 71),(R Z5044 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6468,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4742 u12 12) u14 14) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R (R Z5174 u84 84) u117 117),Z1393,Z1393⟩,⟨(R (R Z2267 u12 12) u36 36),Z5840,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3521,(R Z6652 u55 55),Z3521,Z3521⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1749 100),(R Z5295 u22 22),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z6102,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3761,Z6893,Z3761,Z3761⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4927 u14 14) u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5553 u29 29),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6308 u80 80),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7497,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4049 u14 14) u84 84),(R Z7588 u28 28),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4971 u14 14) u29 29) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5604 u32 32) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4561,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R Z5095 u84 84),Z1217,Z1217⟩,⟨Z2166,(R Z5766 u109 109),Z2166,Z2166⟩,⟨Z3357,Z6522,Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R (R Z4765 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨Z1582,(R (R Z5228 u22 22) u29 29),Z1582,Z1582⟩,⟨(R u126 Z2388 126),Z5978,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3632,Z6726,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1797 100),Z5458,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,(R Z6166 u55 55),Z2613,Z2613⟩,⟨Z3827,Z7019,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4137 u32 32) u84 84),Z7675,(R u65 Z28 65)⟩,⟨Z1060,(R (R Z4989 u14 14) u32 32),Z1060,Z1060⟩,⟨Z2024,(R (R Z5627 u32 32) u109 109),Z2024,Z2024⟩,⟨(R u57 Z3021 57),(R Z6400 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R (R Z4635 u109 109) u117 117),Z295,Z295⟩,⟨(R u121 Z1277 121),(R (R Z5121 u32 32) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z5794 u109 109),Z2207,Z2207⟩,⟨Z3415,(R (R Z6568 u28 28) u55 55),Z3415,Z3415⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z4800 u12 12) u32 32) u76 76),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5260 u22 22) u109 109),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2423,Z6012,Z2423,Z2423⟩,⟨Z3677,(R Z6817 u55 55),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R Z4886 u12 12) u76 76),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5489,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2694 116),Z6214,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3866,Z7204,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4223 u22 22) u109 109),(R Z7743 u28 28),(R u1 Z45 1)⟩,⟨(R Z1123 u94 94),(R Z5027 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2067 100),(R (R Z5648 u32 32) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6434,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4668,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R Z5154 u84 84),Z1375,Z1375⟩,⟨Z2237,(R Z5820 u109 109),Z2237,Z2237⟩,⟨Z3472,Z6614,Z3472,Z3472⟩⟩,⟨⟨Z535,(R (R (R Z4820 u12 12) u29 29) u76 76),Z535,Z535⟩,⟨Z1712,(R Z5280 u22 22),Z1712,Z1712⟩,⟨Z2482,Z6060,Z2482,Z2482⟩,⟨Z3729,Z6878,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4911 u14 14) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R (R Z5519 u29 29) u32 32),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2815 126),Z6264,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z3984 u12 12) u22 22) u76 76),(R Z7322 u28 28),(R (R (R Z3984 u12 12) u22 22) u76 76),(R (R (R Z3984 u12 12) u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,Z7823,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5051 u14 14) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6478,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4746 u12 12) u14 14) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5183 u84 84) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2273 100),(R Z5847 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3546,Z6664,Z3546,Z3546⟩⟩,⟨⟨Z637,(R (R Z4850 u12 12) u76 76),Z637,Z637⟩,⟨(R u100 Z1753 100),(R (R Z5303 u22 22) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,Z6897,Z3776,Z3776⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4931 u14 14) u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1953,(R (R Z5559 u29 29) u109 109),Z1953,Z1953⟩,⟨Z2914,(R Z6316 u80 80),Z2914,Z2914⟩,⟨(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7512 u28 28),(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4069 u14 14) u32 32),(R Z7592 u28 28),(R u1 Z16 1)⟩,⟨Z971,(R (R (R Z4975 u14 14) u29 29) u117 117),Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z5610 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4575 u117 117),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1228,(R (R Z5104 u29 29) u84 84),Z1228,Z1228⟩,⟨Z2180,Z5771,Z2180,Z2180⟩,⟨Z3375,(R Z6534 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4771 u12 12) u22 22) u32 32) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1591,(R (R Z5232 u22 22) u29 29),Z1591,Z1591⟩,⟨(R u126 Z2394 126),Z5986,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3641,Z6737,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1846 100),Z5467,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2640 116),Z6178,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3831,(R Z7035 u55 55),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4161 u84 84),(R Z7692 u28 28),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R (R Z5008 u14 14) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2046,(R Z5632 u32 32),Z2046,Z2046⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6408,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4649,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5138 u84 84),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2219,Z5799,Z2219,Z2219⟩,⟨Z3425,Z6576,Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5266 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u109 109),Z6020,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3692,Z6832,Z3692,Z3692⟩⟩,⟨⟨Z811,(R (R Z4891 u12 12) u76 76),Z811,Z811⟩,⟨(R u100 Z1862 100),Z5494,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6224,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3881,Z7241,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4230 u22 22),(R Z7754 u28 28),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5032 u14 14) u109 109) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,Z5712,Z2071,Z2071⟩,⟨(R u116 Z3117 116),(R Z6448 u55 55),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4711 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R Z5159 u84 84),Z1379,Z1379⟩,⟨Z2241,(R Z5826 u109 109),Z2241,Z2241⟩,⟨Z3498,(R Z6628 u55 55),Z3498,Z3498⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4824 u12 12) u29 29) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1732,(R (R Z5286 u22 22) u109 109),Z1732,Z1732⟩,⟨(R (R Z2504 u80 80) u128 128),Z6074,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3737,Z6885,Z3737,Z3737⟩⟩,⟨⟨Z868,(R (R Z4915 u14 14) u84 84),Z868,Z868⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5538 u29 29) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6284,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R (R Z3993 u12 12) u29 29) u76 76),(R Z7418 u80 80),(R (R (R Z3993 u12 12) u29 29) u76 76),(R (R (R Z3993 u12 12) u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4397 u29 29),Z7843,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5736,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z6492 u55 55),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4751 u12 12) u22 22) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1485,(R Z5211 u22 22),Z1485,Z1485⟩,⟨Z2280,Z5954,Z2280,Z2280⟩,⟨Z3563,Z6678,Z3563,Z3563⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4854 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1757,(R Z5310 u22 22),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3783,Z6947,Z3783,Z3783⟩⟩,⟨⟨Z924,(R (R Z4935 u14 14) u22 22),Z924,Z924⟩,⟨Z1960,(R Z5566 u29 29),Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z6328 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4026 u12 12) u76 76),Z7518,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4097 u14 14),Z7607,(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4981 u14 14) u32 32),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z5614 u32 32),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,Z4594,Z287,Z287⟩,⟨(R Z1233 u84 84),(R (R Z5110 u29 29) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2187,Z5777,Z2187,Z2187⟩,⟨Z3382,(R Z6544 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4776 u12 12) u22 22) u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1603 u127 127),(R (R (R Z5239 u22 22) u32 32) u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2404 63),Z5994,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3647,Z6761,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5473 u109 109),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2645 116),Z6190,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3840,Z7096,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4200 u22 22) u29 29),Z7709,(R u1 Z36 1)⟩,⟨Z1106,(R Z5014 u14 14),Z1106,Z1106⟩,⟨Z2054,(R Z5638 u32 32),Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z6416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4654,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1355,(R Z5143 u84 84),Z1355,Z1355⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨Z3441,Z6586,Z3441,Z3441⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5271 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6032,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3710,(R Z6843 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4896 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R (R Z5511 u29 29) u32 32),Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6238,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3885,(R Z7253 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4243 u22 22),(R Z7763 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5037 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z5718,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4736 u12 12) u14 14) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R (R Z5169 u84 84) u109 109),Z1389,Z1389⟩,⟨Z2248,(R (R Z5833 u109 109) u117 117),Z2248,Z2248⟩,⟨Z3506,Z6638,Z3506,Z3506⟩⟩,⟨⟨Z612,(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),Z612,Z612⟩,⟨(R u100 Z1740 100),(R (R Z5290 u22 22) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z6086,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z6889,Z3756,Z3756⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4922 u14 14) u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1931,(R Z5548 u29 29),Z1931,Z1931⟩,⟨(R Z2876 u127 127),(R Z6298 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R (R Z3998 u12 12) u32 32) u76 76),(R Z7476 u80 80),(R (R (R Z3998 u12 12) u32 32) u76 76),(R (R (R Z3998 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4437 u32 32) u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1189,(R (R (R Z5065 u22 22) u84 84) u109 109),Z1189,Z1189⟩,⟨Z2136,(R Z5747 u117 117),Z2136,Z2136⟩,⟨Z3326,Z6502,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1497 u94 94),(R Z5216 u22 22),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2306,Z5962,Z2306,Z2306⟩,⟨Z3572,Z6690,Z3572,Z3572⟩⟩,⟨⟨Z696,(R (R Z4859 u12 12) u76 76),Z696,Z696⟩,⟨Z1779,(R Z5424 u29 29),Z1779,Z1779⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6138,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,Z6976,Z3789,Z3789⟩⟩,⟨⟨Z938,(R Z4960 u14 14),Z938,Z938⟩,⟨Z1969,(R Z5572 u29 29),Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z6338 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7528 u28 28),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4039 u12 12) u76 76),(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨Z954,(R (R Z4968 u14 14) u29 29),Z954,Z954⟩,⟨Z1975,(R (R Z5600 u32 32) u109 109),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4537 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u32 32),(R (R Z5071 u22 22) u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5763 u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,Z6514,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5224 u22 22) u29 29),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5972 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,(R Z6708 u55 55),Z3611,Z3611⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4864 u12 12) u76 76) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1791,(R Z5440 u32 32),Z1791,Z1791⟩,⟨(R u116 Z2599 116),Z6152,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3808,(R Z6993 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4123 u22 22) u84 84),(R Z7631 u55 55),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),(R (R Z4986 u14 14) u32 32),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2021 71),(R (R Z5621 u32 32) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6390,Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4623 u109 109),Z292,Z292⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5118 u32 32) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2197,(R Z5790 u109 109),Z2197,Z2197⟩,⟨Z3390,(R Z6558 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R (R Z4781 u12 12) u22 22) u76 76),Z440,Z440⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5244 u22 22) u32 32),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2415 63),Z6006,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3671,(R Z6808 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4883 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1855 100),(R Z5482 u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2658,Z6206,Z2658,Z2658⟩,⟨Z3861,(R Z7132 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4215 u22 22),(R Z7738 u28 28),(R u1 Z41 1)⟩,⟨Z1115,(R Z5022 u14 14),Z1115,Z1115⟩,⟨(R u100 Z2061 100),(R Z5644 u32 32),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3060 121),Z6428,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4663,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1370,(R Z5150 u84 84),Z1370,Z1370⟩,⟨Z2233,(R Z5817 u109 109),Z2233,Z2233⟩,⟨Z3469,Z6606,Z3469,Z3469⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4817 u12 12) u29 29) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5277 u22 22) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6052,Z2472,Z2472⟩,⟨Z3722,Z6866,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R (R Z5516 u29 29) u32 32),Z1893,Z1893⟩,⟨(R u126 Z2809 126),(R Z6254 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7283,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4325,Z7808,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5045 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5726 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6470,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4743 u12 12) u14 14) u76 76) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1427,(R Z5175 u84 84),Z1427,Z1427⟩,⟨Z2269,Z5841,Z2269,Z2269⟩,⟨Z3522,Z6654,Z3522,Z3522⟩⟩,⟨⟨Z626,(R (R (R Z4835 u12 12) u32 32) u76 76),Z626,Z626⟩,⟨(R u100 Z1750 100),(R Z5296 u22 22),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2521 57),Z6104,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3762,Z6894,Z3762,Z3762⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4928 u14 14) u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5554 u29 29),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6310 u28 28) u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4011 u12 12) u76 76),Z7501,(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4056 u14 14) u22 22),(R Z7589 u28 28),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R (R Z4972 u14 14) u29 29),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5606 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4563,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R Z5096 u84 84),Z1222,Z1222⟩,⟨Z2171,Z5768,Z2171,Z2171⟩,⟨Z3359,Z6524,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,(R (R Z5229 u22 22) u29 29),Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z5980,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3633,Z6728,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4869 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1799 100),(R Z5460 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2633,(R Z6168 u55 55),Z2633,Z2633⟩,⟨Z3828,Z7023,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4145 u84 84),Z7679,(R u65 Z29 65)⟩,⟨Z1070,(R Z5005 u14 14),Z1070,Z1070⟩,⟨Z2030,(R (R (R Z5628 u32 32) u109 109) u117 117),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6402,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R Z4639 u109 109),Z296,Z296⟩,⟨(R u121 Z1279 121),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5796,Z2210,Z2210⟩,⟨Z3417,Z6570,Z3417,Z3417⟩⟩,⟨⟨Z473,(R (R Z4802 u12 12) u76 76),Z473,Z473⟩,⟨Z1659,(R Z5261 u22 22),Z1659,Z1659⟩,⟨Z2432,Z6014,Z2432,Z2432⟩,⟨Z3689,Z6823,Z3689,Z3689⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z4887 u12 12) u76 76),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u100 Z1859 100),(R Z5490 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6216,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3868,(R Z7205 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4224 u22 22) u109 109),(R Z7749 u28 28),(R u65 Z62 65)⟩,⟨(R Z1124 u94 94),(R (R Z5029 u14 14) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2068 100),Z5708,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6438,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4683,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R Z5155 u84 84),Z1376,Z1376⟩,⟨Z2238,(R Z5821 u109 109),Z2238,Z2238⟩,⟨Z3475,Z6618,Z3475,Z3475⟩⟩,⟨⟨Z538,(R (R (R Z4821 u12 12) u29 29) u76 76),Z538,Z538⟩,⟨Z1718,(R (R Z5281 u22 22) u117 117),Z1718,Z1718⟩,⟨Z2485,(R Z6062 u28 28),Z2485,Z2485⟩,⟨Z3732,(R Z6880 u55 55),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4912 u14 14) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R Z5532 u29 29),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),Z6268,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3989 u12 12) u76 76),Z7367,(R (R Z3989 u12 12) u76 76),(R (R Z3989 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4371 u29 29) u32 32),Z7827,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5052 u14 14) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z5733,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z6482,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4747 u12 12) u14 14) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5187 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2274,(R Z5857 u117 117),Z2274,Z2274⟩,⟨Z3547,(R Z6670 u55 55),Z3547,Z3547⟩⟩,⟨⟨Z646,(R (R (R Z4851 u12 12) u76 76) u109 109),Z646,Z646⟩,⟨(R u100 Z1754 100),(R Z5305 u22 22),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z6118,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,Z6898,Z3778,Z3778⟩⟩,⟨⟨Z917,(R (R Z4932 u14 14) u22 22),Z917,Z917⟩,⟨Z1954,(R (R Z5560 u29 29) u109 109),Z1954,Z1954⟩,⟨(R u116 Z2917 116),(R Z6318 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R (R (R Z4019 u12 12) u76 76) u109 109),Z7513,(R (R (R Z4019 u12 12) u76 76) u109 109),(R (R (R Z4019 u12 12) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4078 u14 14),(R Z7593 u28 28),(R u1 Z17 1)⟩,⟨Z973,(R (R Z4976 u14 14) u29 29),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z5611 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z6370,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4579,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1229 u84 84),(R (R Z5105 u29 29) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2183,Z5772,Z2183,Z2183⟩,⟨Z3376,(R Z6536 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4773 u12 12) u22 22) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1600,(R (R Z5233 u22 22) u29 29),Z1600,Z1600⟩,⟨(R Z2396 u109 109),Z5988,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3642,Z6750,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4873 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5468,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2642 116),Z6180,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3833,(R (R Z7072 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4162 u84 84),(R Z7693 u28 28),(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),(R Z5010 u14 14),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2050,(R Z5633 u32 32),Z2050,Z2050⟩,⟨(R u57 Z3032 57),(R Z6410 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4650,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5139 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2220,Z5800,Z2220,Z2220⟩,⟨Z3427,Z6580,Z3427,Z3427⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4806 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1675 1),(R Z5268 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6026 u55 55),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3696,Z6835,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4892 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5499 u117 117),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6230 u55 55),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3882,Z7245,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4231 u22 22),(R Z7759 u28 28),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5033 u14 14) u109 109),Z1129,Z1129⟩,⟨Z2072,(R Z5713 u117 117),Z2072,Z2072⟩,⟨(R Z3120 u128 128),Z6450,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4715 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R Z5160 u84 84),Z1381,Z1381⟩,⟨Z2242,(R (R Z5828 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3501,Z6632,Z3501,Z3501⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4827 u12 12) u32 32) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1733 u36 36),(R (R Z5287 u22 22) u109 109),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6076,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3738,(R Z6886 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4916 u14 14) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1924,(R Z5542 u29 29),Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6292 u55 55),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R (R Z3994 u12 12) u29 29) u76 76),(R Z7431 u80 80),(R (R (R Z3994 u12 12) u29 29) u76 76),(R (R (R Z3994 u12 12) u29 29) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u29 29) u117 117),(R Z7847 u55 55),Z141⟩,⟨(R u71 Z1175 71),(R (R Z5062 u22 22) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5740,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z6494 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,(R Z5212 u22 22),Z1487,Z1487⟩,⟨(R u100 Z2282 100),Z5956,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3564,Z6680,Z3564,Z3564⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1758,(R Z5420 u29 29),Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6128,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3784,Z6953,Z3784,Z3784⟩⟩,⟨⟨Z926,(R (R Z4952 u14 14) u29 29),Z926,Z926⟩,⟨Z1963,(R (R Z5568 u29 29) u117 117),Z1963,Z1963⟩,⟨(R u57 Z2940 57),(R Z6330 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4027 u12 12) u76 76),(R Z7524 u28 28),(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u14 14),Z7609,(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4982 u14 14) u32 32),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z5615 u32 32),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6380,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z288,Z4595,Z288,Z288⟩,⟨(R Z1234 u84 84),(R (R (R Z5111 u29 29) u84 84) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2188,(R Z5779 u117 117),Z2188,Z2188⟩,⟨Z3384,(R Z6546 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4777 u12 12) u22 22) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1604 u127 127),(R (R Z5240 u22 22) u32 32),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2407 63),Z5996,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3649,(R Z6789 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1851 100),Z5475,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2646 116),Z6192,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3854,(R Z7097 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4201 u22 22) u32 32),Z7715,(R u1 Z37 1)⟩,⟨Z1108,(R Z5016 u14 14),Z1108,Z1108⟩,⟨(R Z2055 u36 36),(R (R Z5639 u32 32) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3047 121),Z6418,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4657 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1358,(R (R Z5144 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2226,(R Z5807 u117 117),Z2226,Z2226⟩,⟨Z3443,Z6592,Z3443,Z3443⟩⟩,⟨⟨Z493,(R (R Z4810 u12 12) u76 76),Z493,Z493⟩,⟨(R u65 Z1695 65),(R Z5272 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3712,(R Z6844 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,(R (R Z5512 u29 29) u32 32),Z1873,Z1873⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6240,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨(R Z3903 u84 84),(R Z7254 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4247 u22 22),(R (R Z7765 u28 28) u55 55),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5038 u14 14) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z5719,Z2076,Z2076⟩,⟨(R u126 Z3204 126),Z6462,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4737 u12 12) u14 14) u29 29) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R (R Z5170 u84 84) u109 109),Z1390,Z1390⟩,⟨Z2254,(R Z5835 u109 109),Z2254,Z2254⟩,⟨Z3512,Z6642,Z3512,Z3512⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4831 u12 12) u32 32) u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1741 100),(R Z5292 u22 22),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6092,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,Z6890,Z3758,Z3758⟩⟩,⟨⟨Z897,(R (R (R Z4923 u14 14) u22 22) u29 29),Z897,Z897⟩,⟨Z1937,(R Z5549 u29 29),Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6300 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R (R Z3999 u12 12) u32 32) u76 76),(R (R Z7487 u55 55) u80 80),(R (R (R Z3999 u12 12) u32 32) u76 76),(R (R (R Z3999 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4442 u32 32),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1201,(R (R Z5066 u22 22) u84 84),Z1201,Z1201⟩,⟨Z2140,(R Z5748 u117 117),Z2140,Z2140⟩,⟨Z3328,Z6506,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1498 u94 94),(R (R Z5218 u22 22) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3575,Z6692,Z3575,Z3575⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4860 u12 12) u76 76) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1787 u36 36),(R (R Z5427 u29 29) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6142,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3801,(R Z6982 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z940,(R Z4961 u14 14),Z940,Z940⟩,⟨Z1971,(R (R Z5573 u29 29) u117 117),Z1971,Z1971⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6340 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R Z7530 u28 28) u55 55),(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4040 u12 12) u76 76),Z7581,(R u1 Z7 1)⟩,⟨Z958,(R (R Z4969 u14 14) u29 29),Z958,Z958⟩,⟨Z1976,(R Z5601 u32 32),Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R Z5093 u84 84),Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5764 u109 109) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,Z6516,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1580,(R (R Z5226 u22 22) u29 29),Z1580,Z1580⟩,⟨(R Z2321 u61 61),Z5974,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3613,Z6713,Z3613,Z3613⟩⟩,⟨⟨Z705,(R (R Z4865 u12 12) u76 76),Z705,Z705⟩,⟨(R u100 Z1794 100),Z5455,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2602 116),Z6154,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3823,(R Z6995 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4129 u84 84),Z7637,(R u65 Z26 65)⟩,⟨Z1051,(R (R (R Z4987 u14 14) u32 32) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R (R Z5625 u32 32) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6392,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z293,(R Z4627 u109 109),Z293,Z293⟩,⟨(R u121 Z1274 121),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z5791 u109 109),Z2198,Z2198⟩,⟨Z3412,(R Z6560 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4782 u12 12) u22 22) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5245 u22 22) u32 32),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2417 63),Z6008,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3672,Z6811,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4884 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5485 u109 109),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2665,Z6208,Z2665,Z2665⟩,⟨Z3862,Z7158,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4221 u22 22) u109 109),(R (R Z7740 u28 28) u55 55),(R u1 Z42 1)⟩,⟨Z1118,(R Z5024 u14 14),Z1118,Z1118⟩,⟨(R u100 Z2062 100),(R Z5645 u32 32),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3071,Z6430,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z5151 u84 84),Z1372,Z1372⟩,⟨Z2234,(R Z5818 u109 109),Z2234,Z2234⟩,⟨Z3470,Z6610,Z3470,Z3470⟩⟩,⟨⟨Z519,(R (R (R (R Z4818 u12 12) u29 29) u76 76) u109 109),Z519,Z519⟩,⟨(R u65 Z1704 65),(R Z5278 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6056,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3725,Z6874,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R (R Z5517 u29 29) u32 32) u117 117),Z1894,Z1894⟩,⟨(R u126 Z2812 126),(R Z6256 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),Z7287,(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4328,Z7812,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5047 u14 14) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),(R Z5727 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6472,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4744 u12 12) u14 14) u76 76),Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5176 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2270 100),(R Z5843 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩,⟨⟨Z628,(R (R (R Z4836 u12 12) u32 32) u76 76),Z628,Z628⟩,⟨(R u100 Z1751 100),(R Z5298 u22 22),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2522 57),(R Z6110 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4929 u14 14) u22 22) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R (R Z5555 u29 29) u117 117),Z1951,Z1951⟩,⟨(R u116 Z2910 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R Z4013 u12 12) u76 76),Z7503,(R (R Z4013 u12 12) u76 76),(R (R Z4013 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4066 u14 14) u29 29),(R Z7590 u28 28),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R (R Z4973 u14 14) u29 29),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5608 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4564,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,(R Z5097 u84 84),Z1223,Z1223⟩,⟨Z2175,Z5769,Z2175,Z2175⟩,⟨Z3372,(R Z6530 u55 55),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4769 u12 12) u22 22) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R (R Z5230 u22 22) u29 29),Z1585,Z1585⟩,⟨(R u126 Z2391 126),Z5982,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,Z6734,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4870 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z5461,Z1817,Z1817⟩,⟨(R (R Z2634 u52 52) u55 55),Z6172,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3829,Z7024,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4147 u84 84),(R Z7689 u28 28),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z5006 u14 14),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2033,(R (R Z5629 u32 32) u109 109),Z2033,Z2033⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6404,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z298,(R Z4642 u109 109),Z298,Z298⟩,⟨(R u121 Z1280 121),(R (R Z5124 u32 32) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5797,Z2212,Z2212⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨Z484,(R (R Z4803 u12 12) u76 76),Z484,Z484⟩,⟨(R u1 Z1663 1),(R (R Z5264 u22 22) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z6016,Z2434,Z2434⟩,⟨Z3690,Z6826,Z3690,Z3690⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4889 u12 12) u76 76),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5491,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2697 116),Z6218,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3875,Z7216,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4225 u22 22),(R Z7750 u28 28),(R u65 Z63 65)⟩,⟨(R Z1126 u94 94),(R (R Z5030 u14 14) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2069 100),Z5710,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6440,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4687,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1377,(R (R Z5157 u84 84) u109 109),Z1377,Z1377⟩,⟨Z2239,(R (R Z5824 u109 109) u117 117),Z2239,Z2239⟩,⟨Z3489,Z6620,Z3489,Z3489⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4822 u12 12) u29 29) u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1720,(R Z5283 u22 22),Z1720,Z1720⟩,⟨(R Z2501 u128 128),Z6066,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3733,(R Z6882 u55 55),Z3733,Z3733⟩⟩,⟨⟨Z859,(R (R (R Z4913 u14 14) u84 84) u109 109),Z859,Z859⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5536 u29 29),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6272,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3990 u12 12) u76 76),(R (R Z7401 u28 28) u80 80),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4380 u29 29),Z7837,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5058 u22 22) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z5734 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6484,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4748 u12 12) u14 14) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5208 u22 22) u29 29),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2276 100),(R Z5858 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3550,(R Z6672 u55 55),Z3550,Z3550⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4852 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1755,(R (R Z5307 u22 22) u117 117),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6120,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R Z6900 u55 55),Z3780,Z3780⟩⟩,⟨⟨Z921,(R (R (R Z4933 u14 14) u22 22) u117 117),Z921,Z921⟩,⟨Z1957,(R (R (R Z5562 u29 29) u109 109) u117 117),Z1957,Z1957⟩,⟨(R u116 Z2923 116),(R Z6322 u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4022 u12 12) u76 76),Z7515,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4092 u14 14) u109 109),(R Z7594 u28 28),(R u1 Z18 1)⟩,⟨Z976,(R (R Z4977 u14 14) u29 29),Z976,Z976⟩,⟨(R u71 Z2007 71),(R Z5612 u32 32),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z6374,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4584,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1230 u84 84),(R (R Z5108 u29 29) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2185,(R Z5775 u117 117),Z2185,Z2185⟩,⟨Z3378,(R Z6538 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4774 u12 12) u22 22) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u127 127),(R (R Z5236 u22 22) u32 32),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2401,(R Z5990 u28 28),Z2401,Z2401⟩,⟨Z3644,Z6751,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4874 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),(R Z5469 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2643 116),Z6184,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3835,Z7082,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4163 u84 84),(R Z7694 u28 28),(R u65 Z34 65)⟩,⟨Z1103,(R Z5012 u14 14),Z1103,Z1103⟩,⟨(R Z2052 u36 36),(R (R Z5634 u32 32) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3033 57),(R Z6412 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5140 u84 84) u109 109),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2222,Z5802,Z2222,Z2222⟩,⟨Z3428,Z6582,Z3428,Z3428⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4807 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R (R Z5269 u22 22) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6028 u55 55),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3707,(R Z6840 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5503 u117 117),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6232 u55 55),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3883,(R Z7250 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4237 u22 22) u117 117),(R Z7760 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z5034 u14 14) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),Z5714,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6452,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z5163 u84 84),Z1384,Z1384⟩,⟨Z2243,(R Z5829 u109 109),Z2243,Z2243⟩,⟨Z3503,Z6634,Z3503,Z3503⟩⟩,⟨⟨Z545,(R (R (R Z4828 u12 12) u32 32) u76 76),Z545,Z545⟩,⟨(R Z1734 u36 36),(R (R (R Z5288 u22 22) u109 109) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6082,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3739,Z6887,Z3739,Z3739⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1925,(R Z5544 u29 29),Z1925,Z1925⟩,⟨(R Z2874 u117 117),(R Z6294 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R (R Z3995 u12 12) u29 29) u76 76),(R (R Z7450 u28 28) u80 80),(R (R (R Z3995 u12 12) u29 29) u76 76),(R (R (R Z3995 u12 12) u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4415 u29 29),(R Z7850 u55 55),(R Z162 u12 12)⟩,⟨Z1177,(R (R Z5063 u22 22) u84 84),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z6498,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4754 u12 12) u29 29) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1495 u94 94),(R (R Z5214 u22 22) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2285 100),Z5958,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3568,(R Z6686 u55 55),Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R Z4856 u12 12) u76 76),Z683,Z683⟩,⟨Z1763,(R Z5422 u29 29),Z1763,Z1763⟩,⟨Z2560,(R Z6130 u28 28),Z2560,Z2560⟩,⟨Z3786,(R Z6961 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z932,(R Z4955 u14 14),Z932,Z932⟩,⟨Z1965,(R Z5569 u29 29),Z1965,Z1965⟩,⟨(R u57 Z2945 57),(R Z6332 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4028 u12 12) u76 76),(R Z7526 u28 28),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4099 u14 14),Z7623,(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4983 u14 14) u32 32) u109 109),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5618 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6382,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,Z4596,Z289,Z289⟩,⟨Z1235,(R (R Z5112 u29 29) u84 84),Z1235,Z1235⟩,⟨Z2189,Z5780,Z2189,Z2189⟩,⟨Z3385,(R Z6548 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4778 u12 12) u22 22) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u127 127),(R (R Z5241 u22 22) u32 32),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2409 63),Z5998,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3651,(R Z6796 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5476,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2649 116),(R Z6194 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3858,Z7099,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4209 u22 22),Z7724,(R u1 Z38 1)⟩,⟨Z1109,(R (R Z5017 u14 14) u117 117),Z1109,Z1109⟩,⟨(R u100 Z2057 100),(R Z5640 u32 32),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3048 121),Z6422,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4658 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1363 u28 28),(R Z5145 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,Z5808,Z2228,Z2228⟩,⟨Z3445,(R Z6600 u55 55),Z3445,Z3445⟩⟩,⟨⟨Z506,(R (R (R (R Z4813 u12 12) u29 29) u32 32) u76 76),Z506,Z506⟩,⟨(R u65 Z1698 65),(R (R Z5273 u22 22) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3713,(R Z6845 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4901 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R (R Z5513 u29 29) u32 32) u109 109),Z1879,Z1879⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6244,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨(R (R (R Z3974 u12 12) u14 14) u76 76),(R (R Z7256 u28 28) u55 55),(R (R (R Z3974 u12 12) u14 14) u76 76),(R (R (R Z3974 u12 12) u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4313 u29 29),(R (R Z7767 u28 28) u55 55),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5040 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,Z5720,Z2080,Z2080⟩,⟨(R u126 Z3205 126),Z6464,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4738 u12 12) u14 14) u32 32) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R Z5172 u84 84),Z1391,Z1391⟩,⟨(R (R Z2264 u12 12) u36 36),Z5838,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3517,Z6644,Z3517,Z3517⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4832 u12 12) u32 32) u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1743,(R Z5293 u22 22),Z1743,Z1743⟩,⟨(R u57 Z2515 57),(R Z6098 u55 55),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3759,(R Z6891 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z909,(R (R (R Z4924 u14 14) u22 22) u32 32),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5551 u29 29) u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,(R Z6304 u80 80),Z2878,Z2878⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7491 u28 28),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4445 u32 32),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5067 u22 22) u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2145,Z5755,Z2145,Z2145⟩,⟨Z3335,Z6508,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z5219 u22 22),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z5966,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3606,(R Z6698 u55 55),Z3606,Z3606⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4861 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1788 u36 36),(R Z5428 u29 29),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6144,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3803,Z6986,Z3803,Z3803⟩⟩,⟨⟨Z941,(R (R Z4962 u14 14) u117 117),Z941,Z941⟩,⟨Z1972,(R Z5574 u29 29),Z1972,Z1972⟩,⟨(R u121 Z2949 121),(R (R Z6346 u55 55) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),Z7561,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40599 ok40599)
