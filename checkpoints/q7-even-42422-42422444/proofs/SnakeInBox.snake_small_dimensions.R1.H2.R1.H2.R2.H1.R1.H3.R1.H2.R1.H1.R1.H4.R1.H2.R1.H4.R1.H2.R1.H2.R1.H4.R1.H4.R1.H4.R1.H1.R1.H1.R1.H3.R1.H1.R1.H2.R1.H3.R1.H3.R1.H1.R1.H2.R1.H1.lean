import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 7231889363602151653384) (lf 90117)) (node (lf 14966579351) (lf 126451891093515) (lf 999906875724562464) (lf 14966579351)) (node (lf 13624729795) (lf 1026940573888315444) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 122055723565076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205143287027277830) (lf 819740903416971292) (lf 891789696731185164) (lf 9740205143287027277830)) (node (lf 8486322024707295297670) (lf 1008889885857841176) (lf 936853188446388286) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 139652608032832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 141303419363505) (lf 107763145932836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436219409) (lf 1008905279020367883) (lf 118759605043220) (lf 5436219409)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 126458467762260) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 16443441336) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 1026932874287022156) (lf 8191237156723686408214) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1008900880974118956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 82472499068936) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309873) (lf 7010429355525432049672) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3424633) (lf 999900281473581064) (lf 1138823)) (node (lf 87046201075363972919787536) (lf 702645112806801432) (lf 118759605174308) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 1144046258827952180) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040681643) (lf 1103490770423824406) (lf 16040681643) (lf 16040681643))) (node (node (lf 42334217805837) (lf 1080949679992307723) (lf 882806691430170636) (lf 42334217805837)) (node (lf 1515697) (lf 1080947481506611224) (lf 999913478834339920) (lf 1515697)) (node (lf 44535388921869) (lf 1144026468960534600) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 1103489671985922086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 900819985864507399) (lf 828747003898052630) (lf 12013723795)) (node (lf 16174686383) (lf 119857237393436) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 14630715478) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293455) (lf 1103490773510832196) (lf 3293455) (lf 3293455))) (node (node (lf 972861642219094152) (lf 131950455947348) (lf 936833390257373210) (lf 972861642219094152)) (node (lf 12819259547) (lf 1008900882584829996) (lf 12819259547) (lf 12819259547)) (node (lf 1144037465621381278) (lf 108860778528776) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473729) (lf 7305586267904576503816) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 8191264170624869285896) (lf 1409392645)) (node (lf 55528357404677) (lf 810731501582188568) (lf 118759605190694) (lf 55528357404677)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 1103490770692259866) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 119858310512647) (lf 6493929535256949604372) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 1144008873821437980) (lf 8191291225207982391364) (lf 26941055131685)) (node (lf 130305886822541) (lf 1008916275747618888) (lf 130305886822541) (lf 130305886822541)) (node (lf 141304358953151) (lf 114360618450986) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 46732801187861) (lf 1026926277217255488) (lf 6125057705276382412822) (lf 46732801187861)) (node (lf 12148170899) (lf 810742496564248620) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 17047437432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244315) (lf 1103512763877933126) (lf 3244315) (lf 3244315))) (node (node (lf 14698111123) (lf 125358956404836) (lf 792724797103849504) (lf 14698111123)) (node (lf 17114341567) (lf 864790090139303988) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668560) (lf 91268860657676) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391821) (lf 738665108095631368) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 83571944095768) (lf 6124994649384040972300) (lf 1105927)) (node (lf 125906229502117) (lf 864774699392434200) (lf 7674737340853250474026) (lf 125906229502117)) (node (lf 44535120437257) (lf 1144026468423663680) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 134703328296992) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 864790093561856052) (lf 6125057704176870785044) (lf 1695883)) (node (lf 3288719399) (lf 7379562406379015110684) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1026940575498928204) (lf 7449862223) (lf 7449862223)) (node (lf 17248952545) (lf 114361021104176) (lf 17248952545) (lf 17248952545))) (node (node (lf 810733705035423876) (lf 1008916276754251848) (lf 7674638250666331865110) (lf 810733705035423876)) (node (lf 9002839869819446395028) (lf 8855301941074556616748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034163400) (lf 2007072) (lf 15034163400) (lf 15034163400)) (node (lf 3211559) (lf 5682227753418909384712) (lf 3211559) (lf 3211559))) (node (node (lf 10537304204) (lf 1080987064931844192) (lf 104465953177632) (lf 10537304204)) (node (lf 175926222913568) (lf 981896881033019444) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789637) (lf 9932374036) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 7231862342004387381256) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 7010555456314998652936) (lf 155659)) (node (lf 35736342749209) (lf 131949449314315) (lf 936859778536783904) (lf 35736342749209)) (node (lf 15235375299) (lf 139652607934516) (lf 15235375299) (lf 15235375299)) (node (lf 1974503) (lf 1103472078725873686) (lf 1974503) (lf 1974503))) (node (node (lf 7379382255801213173892) (lf 918820094950866972) (lf 999876089398689804) (lf 7379382255801213173892)) (node (lf 1368229) (lf 139648177963032) (lf 936856486981271620) (lf 1368229)) (node (lf 1486230763019452426) (lf 1144037463540105280) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16174948529) (lf 1103496268921569316) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940553) (lf 1035926879402246196) (lf 972885281584218132) (lf 14026940553)) (node (lf 62125695688749) (lf 1144026466007744540) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1026943867054456916) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 134706147819630) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 112159246712908) (lf 8191246163922941165590) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 94566053740588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1576312102153994270) (lf 1103472077786349576) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3473717) (lf 7674512142180183867400) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3539321) (lf 7453340364479616499720) (lf 1204363)) (node (lf 2885984291) (lf 7527046284777389129752) (lf 7674737337554715590692) (lf 2885984291)) (node (lf 125907840311429) (lf 981890284097372214) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857723052202) (lf 134704671146006) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 95117487743109) (lf 810742499986800684) (lf 118759604977676) (lf 95117487743109)) (node (lf 1400875) (lf 6715389547731715719196) (lf 7305793463174249873470) (lf 1400875)) (node (lf 12248998395249496195084) (lf 1026930672914825288) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114783927) (lf 114360350015526) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 738672804677025814) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1008892086491807772) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 131949449314390) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227925) (lf 114362363281476) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 17046339591) (lf 891813891624452122) (lf 1269787)) (node (lf 12752142490) (lf 1035922480349102124) (lf 12752142490) (lf 12752142490)) (node (lf 193520556818512) (lf 114358336749576) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178821) (lf 8191029983444245594120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 8781587002582412951560) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 8486313005409049673752) (lf 7305793449980110340134) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 900825484228100160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143398363182) (lf 134704671178778) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 385035) (lf 1008900880973791243) (lf 7674521155976508391444) (lf 385035)) (node (lf 1351106279510458404) (lf 810733700471226396) (lf 8191264204709729747014) (lf 1351106279510458404)) (node (lf 1062962225558880396) (lf 1080973869785677896) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204310388959) (lf 1103512761998884906) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86321931657363) (lf 1080969472745799744) (lf 7674584207470803320854) (lf 86321931657363)) (node (lf 1466531) (lf 8855247897879028072492) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 1035951067651424352) (lf 14698569875) (lf 14698569875)) (node (lf 3473693) (lf 122059347443786) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 131956026171504) (lf 891803990382395424) (lf 18143888236557)) (node (lf 12819292335) (lf 8855301945472603127860) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 1103486371706159116) (lf 15369789635) (lf 15369789635)) (node (lf 3539277) (lf 101164196823048) (lf 3539277) (lf 3539277)))) (node (node (node (lf 581639) (lf 1026904286984699928) (lf 7305586270103599759372) (lf 581639)) (node (lf 1368103) (lf 8265042148516679974936) (lf 999900284157935664) (lf 1368103)) (node (lf 119310502125765) (lf 1026926274868314176) (lf 119310502125765) (lf 119310502125765)) (node (lf 9372026984762097385646) (lf 134703730999328) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695903) (lf 918833289090400308) (lf 8191093040436098662420) (lf 1695903)) (node (lf 4228243499) (lf 8412580074508629049372) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 8412724216084984234060) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 122057602613296) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 1035937872303685643) (lf 891813891356016662) (lf 47832447000599)) (node (lf 34638307581975) (lf 900814489111822380) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866572952) (lf 16443113520) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162411) (lf 828739306377019400) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 1035953267681312868) (lf 114361557975072) (lf 4228128799)) (node (lf 1153027620231119024) (lf 918833288083767348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 96766955749396) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 6272640657369000624136) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 7674638242969750470664) (lf 548883)) (node (lf 53330676293661) (lf 6346382606463792283672) (lf 1071971067906097184) (lf 53330676293661)) (node (lf 55530505150531) (lf 1008905280631341108) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974473) (lf 1103478675795738646) (lf 1974473) (lf 1974473))) (node (node (lf 352267) (lf 119857236639755) (lf 7305658327697637818380) (lf 352267)) (node (lf 1515687) (lf 8412724187497681911832) (lf 909835988728627270) (lf 1515687)) (node (lf 13758980291) (lf 1035933475465379904) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 1103512761596231716) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1080962875944468532) (lf 972886381095862292) (lf 1543675923)) (node (lf 62126769446929) (lf 1080949679992766492) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553310987325458780586000) (lf 1080989262411497556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195149) (lf 1103492972131467326) (lf 3195149) (lf 3195149))) (node (node (lf 1261025489527668744) (lf 14630420491) (lf 999917874599149590) (lf 1261025489527668744)) (node (lf 12953526455) (lf 1008926174841929772) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 93467615510536) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424567) (lf 675614713043927048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3383707) (lf 7305793433487435923464) (lf 1597587)) (node (lf 12013838499) (lf 8412490000317058220056) (lf 8191291207615796346916) (lf 12013838499)) (node (lf 1026930679425286276) (lf 981894682143948854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 130851950936086) (lf 1941733) (lf 1941733))) (node (node (lf 112711552868493) (lf 900814492534374444) (lf 7674737324360576057356) (lf 112711552868493)) (node (lf 11745468587) (lf 774704903452196892) (lf 7674737351848366751806) (lf 11745468587)) (node (lf 114912724082885) (lf 119860189904968) (lf 114912724082885) (lf 114912724082885)) (node (lf 3080313) (lf 1103512761730449446) (lf 3080313) (lf 3080313))) (node (node (lf 46731190509587) (lf 900825487650652224) (lf 855766396733489174) (lf 46731190509587)) (node (lf 12953460881) (lf 1026906485001322524) (lf 12953460881) (lf 12953460881)) (node (lf 132505178579089) (lf 123159933026400) (lf 132505178579089) (lf 132505178579089)) (node (lf 3277079) (lf 1103512763743715396) (lf 3277079) (lf 3277079))) (node (node (lf 1270031589404983306) (lf 123154362794070) (lf 972886381498515482) (lf 1270031589404983306)) (node (lf 1564735) (lf 7379517383576880857140) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 122054918258696) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260743) (lf 6125012661583527231496) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 702645113813434392) (lf 666609712812425228) (lf 13221568645)) (node (lf 125905692565667) (lf 7084369463003828371480) (lf 7453376409769309945894) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 900825486644019264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 134701314785312) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370723245044590002182) (lf 1080958477629521964) (lf 747678904554356756) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8855247889082935050268) (lf 1071975471858434118) (lf 97318390292621)) (node (lf 5436465223) (lf 119860458324044) (lf 5436465223) (lf 5436465223)) (node (lf 1153061708850118878) (lf 1103486374122078256) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 99516339658901) (lf 139650862153739) (lf 7231871356900223533078) (lf 99516339658901)) (node (lf 20669964308) (lf 981884785868062764) (lf 20669964308) (lf 20669964308)) (node (lf 186922681532436) (lf 1080989262948466788) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211553) (lf 130855843250256) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635340) (lf 14630871160) (lf 999890383049900064) (lf 1279039888305635340)) (node (lf 17114325151) (lf 900818887158333492) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 1103496267310956556) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 909801896485847048) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 83571944390680) (lf 693631310576697356) (lf 1630343)) (node (lf 10846928735012479320070) (lf 918817892505059352) (lf 972885283463266352) (lf 10846928735012479320070)) (node (lf 14564270279) (lf 139650862317632) (lf 14564270279) (lf 14564270279)) (node (lf 202317723713584) (lf 134705073340448) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1140957193) (lf 98961684070411) (lf 7674593213570546450452) (lf 1140957193)) (node (lf 7449600047) (lf 900805693153017884) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1035940072535146572) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 134703329247300) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 139651399606344) (lf 999900282413105174) (lf 84023517438318590189256710)) (node (lf 170427993604118) (lf 1144024268058198060) (lf 170427993604118) (lf 170427993604118)) (node (lf 120410684874907) (lf 16443375696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 7674476113383164837896) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 125353386246244) (lf 891817184522125344) (lf 6375596059)) (node (lf 1597507) (lf 1026919677798547508) (lf 1597507) (lf 1597507)) (node (lf 196819494158374) (lf 1103489670777962516) (lf 196819494158374) (lf 196819494158374)) (node (lf 3440993) (lf 7231871349203642138632) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 891813890416492552) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 702645110390882328) (lf 7674638258362913259556) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 1026919679140855860) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960171) (lf 1103486372377247766) (lf 16040960171) (lf 16040960171))) (node (node (lf 1400971) (lf 1026906483658555403) (lf 7231916387398939181068) (lf 1400971)) (node (lf 1450149) (lf 8855464059666025971736) (lf 1071965575314260038) (lf 1450149)) (node (lf 14698504387) (lf 981896882375196744) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 96768163708966) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 139650057429044) (lf 972891878654083092) (lf 10403094675)) (node (lf 11879702701) (lf 1080949679992782876) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 126451891093588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3162383) (lf 134704671473726) (lf 3162383) (lf 3162383))) (node (node (lf 119307280490633) (lf 125351037141003) (lf 101165404782618) (lf 119307280490633)) (node (lf 106115288703129) (lf 119858311135276) (lf 106115288703129) (lf 106115288703129)) (node (lf 1144037465621479630) (lf 1103486371437723656) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309887) (lf 6493929528659879837704) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 8191237149027105013768) (lf 872488965)) (node (lf 29140078338083) (lf 7084360455804573614104) (lf 972874287675736102) (lf 29140078338083)) (node (lf 47833655337027) (lf 1008906378532257846) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177933) (lf 1103478676064174106) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552966797) (lf 94567060373548) (lf 999917873928060940) (lf 112711552966797)) (node (lf 1417387) (lf 8412490002516081475612) (lf 8191291221909447508030) (lf 1417387)) (node (lf 112713566560397) (lf 1080983770759037000) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 1103486373719425066) (lf 2105581) (lf 2105581))) (node (node (lf 29138736029701) (lf 105562445086784) (lf 936831191234117654) (lf 29138736029701)) (node (lf 8855301943827497320592) (lf 1144046257217339420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 126458467909734) (lf 132506252353681) (lf 132506252353681)) (node (lf 3490073) (lf 114362497499206) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 9060679766) (lf 101166075904032) (lf 120407060603027)) (node (lf 1432179319744348190) (lf 8855256909476329340980) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 141302345441489) (lf 134699569905676) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162443) (lf 7305604282303086018568) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 819738704125280280) (lf 7305577262904345001996) (lf 11074183301)) (node (lf 15369347237) (lf 981890282084106264) (lf 8191291208715307974694) (lf 15369347237)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 140203907735783) (lf 11811553312) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433745) (lf 139649520558124) (lf 891794094777696276) (lf 1433745)) (node (lf 1062946280693907596) (lf 819740899725983772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 1080976068271833164) (lf 6375989323) (lf 6375989323)) (node (lf 1148553160883421374) (lf 108863462883376) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 702645114753925252) (lf 119860189790215) (lf 8191102048734865047574) (lf 702645114753925252)) (node (lf 99517816152213) (lf 7527136367765052981292) (lf 99517816152213) (lf 99517816152213)) (node (lf 188022797295686) (lf 139653412749414) (lf 188022797295686) (lf 188022797295686)) (node (lf 3178789) (lf 15973679214) (lf 3178789) (lf 3178789))) (node (node (lf 86321998758028) (lf 1026943869403299936) (lf 891809487940616224) (lf 86321998758028)) (node (lf 1581121) (lf 8412616116499787612212) (lf 1581121) (lf 1581121)) (node (lf 23891583044) (lf 1103503963892465676) (lf 23891583044) (lf 23891583044)) (node (lf 3391829) (lf 6125057697579801018376) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9739988966106397196292) (lf 774704900767711243) (lf 792710503452639244) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 8855355973274968883224) (lf 972891880533131312) (lf 11745419427)) (node (lf 13490495625) (lf 1026940574693621824) (lf 13490495625) (lf 13490495625)) (node (lf 17248952559) (lf 96768029491236) (lf 17248952559) (lf 17248952559))) (node (node (lf 3288473609) (lf 119858848129076) (lf 7453277320681902964756) (lf 3288473609)) (node (lf 11745452199) (lf 8855337961075482624028) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 131948912230484) (lf 62127843434573) (lf 62127843434573)) (node (lf 3350935) (lf 134703731900490) (lf 3350935) (lf 3350935))) (node (node (lf 711652314142883974) (lf 112159514853452) (lf 8191210135125922136086) (lf 711652314142883974)) (node (lf 105015642841239) (lf 918828890037256236) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 1103458883646619656) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178801) (lf 666607513789169672) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 139653278367755) (lf 1071961172301299744) (lf 10671579287)) (node (lf 13356277955) (lf 119858847727668) (lf 13356277955) (lf 13356277955)) (node (lf 16040911047) (lf 1103496267847827476) (lf 16040911047) (lf 16040911047)) (node (lf 3391845) (lf 972868788104249352) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 7453250292487068925960) (lf 155653)) (node (lf 14966841503) (lf 139653412872294) (lf 936857579513495584) (lf 14966841503)) (node (lf 14161600707) (lf 1035947773143072820) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1103512760522489876) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268844169) (lf 864776899422322716) (lf 909804095509102604) (lf 10268844169)) (node (lf 11879637157) (lf 1026904284635758616) (lf 118760007991358) (lf 11879637157)) (node (lf 1663051) (lf 8412724209487914467392) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 1103490771363348516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940489) (lf 1008905281906409524) (lf 7674701299961603538964) (lf 9731940489)) (node (lf 16040583343) (lf 8412634117704157593628) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 131956025983060) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 1769656) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 1026932871938015243) (lf 7453376400973216923670) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 1026915279752036396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393488019486) (lf 84671522357256) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375413) (lf 7231790284410349322248) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3449251) (lf 1071957875511640072) (lf 1204359)) (node (lf 87046201075363972785569808) (lf 1144000077459849240) (lf 7305793448880598712356) (lf 87046201075363972785569808)) (node (lf 125907840311491) (lf 139650057306164) (lf 125907840311491) (lf 125907840311491)) (node (lf 15235375275) (lf 108861718052886) (lf 15235375275) (lf 15235375275))) (node (node (lf 80999653353768227677749252) (lf 85770967646236) (lf 891813890684928012) (lf 80999653353768227677749252)) (node (lf 1450121) (lf 1144046256948903960) (lf 1071971072872398928) (lf 1450121)) (node (lf 42336231399437) (lf 109956934828104) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1103490771497566246) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 100064618512438) (lf 7010456384819777716246) (lf 14161207443)) (node (lf 132504104607919) (lf 139652607737884) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 1080987063388209238) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326223) (lf 108864805060676) (lf 3326223) (lf 3326223))) (node (node (lf 7969822186296669536392) (lf 131948912214027) (lf 999883785980084250) (lf 7969822186296669536392)) (node (lf 12819194011) (lf 1144037462197927980) (lf 12819194011) (lf 12819194011)) (node (lf 1144036915530023070) (lf 1103492968507588616) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506497) (lf 7453160220494521352200) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 14630838283) (lf 8781559980984648679432) (lf 2483134469)) (node (lf 55528894275589) (lf 981883685014241304) (lf 999900283486847014) (lf 55528894275589)) (node (lf 56630687883331) (lf 8855464076158700388406) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 1103492969715548186) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 119858311258156) (lf 828744804740546580) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 6715425576528734748700) (lf 999917877686157380) (lf 26941055131661)) (node (lf 1062963875027697860) (lf 1144037464076976200) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141304358887647) (lf 134704671309866) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 46732801122309) (lf 1026926274868150283) (lf 828752501456273430) (lf 46732801122309)) (node (lf 1499315) (lf 981883686356418604) (lf 1499315) (lf 1499315)) (node (lf 8855446076609906933904) (lf 8855464099248444571744) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3277083) (lf 1103496271471706186) (lf 3277083) (lf 3277083))) (node (node (lf 8043492070650799079562) (lf 125358956118027) (lf 101166210138144) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 981890283963154484) (lf 140200686117047) (lf 140200686117047)) (node (lf 140752589619408) (lf 96766418878476) (lf 140752589619408) (lf 140752589619408)) (node (lf 3440973) (lf 747672307484590088) (lf 3440973) (lf 3440973)))) (node (node (node (lf 73735) (lf 83571944112152) (lf 828744804203675660) (lf 73735)) (node (lf 125905692565637) (lf 1144019868669444120) (lf 882806693846089776) (lf 125905692565637)) (node (lf 1477224663142154308) (lf 105558888316992) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040911023) (lf 13153894432) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 864790088797028363) (lf 6493992585651732906004) (lf 1302663)) (node (lf 4228259887) (lf 7527136358968959959068) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1080983771027472460) (lf 14027448523) (lf 14027448523)) (node (lf 17248952513) (lf 134704671359024) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 1026930675263766600) (lf 972874286601994262) (lf 1237015)) (node (lf 1098977826827436180) (lf 864785694508711980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034163352) (lf 16443015204) (lf 15034163352) (lf 15034163352)) (node (lf 3227943) (lf 630578716770140168) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 123154362990688) (lf 107764488110112) (lf 1302559)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 1103472078591655956) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 7305649318299359805448) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 7231916385199915925512) (lf 286731)) (node (lf 53330676293663) (lf 139654083960944) (lf 1071967769371164704) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 8412724202890844700724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892553) (lf 1103473178237517846) (lf 1892553) (lf 1892553))) (node (node (lf 1138699) (lf 918820090991050763) (lf 1071933684510359564) (lf 1138699)) (node (lf 12416589991) (lf 1026940572009267224) (lf 118760410644548) (lf 12416589991)) (node (lf 120410416455883) (lf 8855464081656258527296) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445818464107209818288) (lf 114360215797796) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027202705) (lf 1035926877187244043) (lf 8191237155624174780436) (lf 14027202705)) (node (lf 62126769446959) (lf 119857237098524) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 1080987063388209236) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293449) (lf 15973417070) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527685140) (lf 112158239719435) (lf 7674755344256643710998) (lf 1261025489527685140)) (node (lf 106115288719541) (lf 139649520140332) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025195727) (lf 90169080578056) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 972858892499451912) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7674701293364533772296) (lf 1335435)) (node (lf 2886000675) (lf 774702704428941336) (lf 972886382169604132) (lf 2886000675)) (node (lf 1026932878649893058) (lf 864791192066850870) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 129757540335786) (lf 14496743446) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112709673787525) (lf 810742494416699403) (lf 7305793435686459179020) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 7084324429206577840156) (lf 7674728344649111994430) (lf 10994466657705893576714)) (node (lf 1495239061920104460) (lf 1080973869248577608) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781943) (lf 134704671277094) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 747680004065984534) (lf 1220629)) (node (lf 106114751766673) (lf 1144037461124186140) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 17046634582) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162391) (lf 134704671522884) (lf 3162391) (lf 3162391))) (node (node (lf 10404098780955983101962) (lf 17046757460) (lf 7305793443383040573466) (lf 10404098780955983101962)) (node (lf 12752076954) (lf 1080958476622889004) (lf 12752076954) (lf 12752076954)) (node (lf 193520556818464) (lf 134704671031304) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162439) (lf 8781325793804024987656) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 131950455947275) (lf 999917873659625480) (lf 4630814725)) (node (lf 11611185315) (lf 8855247886883911794712) (lf 7674728331454972461094) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 900825484362317888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1648379043718479918) (lf 14496776218) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 385055) (lf 1026915282100977708) (lf 972859992816402452) (lf 385055)) (node (lf 1351106279510458380) (lf 981883685282676764) (lf 8781560015069509140550) (lf 1351106279510458380)) (node (lf 1062963875027648652) (lf 1144046260170129480) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140204310388927) (lf 130853293113386) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516071190675) (lf 105562176946240) (lf 972867689532129302) (lf 99516071190675)) (node (lf 1466515) (lf 810742498980167724) (lf 1466515) (lf 1466515)) (node (lf 119860928987282) (lf 1080987063925211232) (lf 119860928987282) (lf 119860928987282)) (node (lf 3490077) (lf 1103512764146368586) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 131956025982987) (lf 909818389160312864) (lf 15944730714125)) (node (lf 12819292319) (lf 864790092555223092) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 1103490769752735756) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 855758700152094728) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 1026904284635267083) (lf 7674521151578461880332) (lf 1122439)) (node (lf 30239724199971) (lf 8412616101106624823320) (lf 7305766433879904206896) (lf 30239724199971)) (node (lf 13490512069) (lf 1035933474257272896) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 134704133701664) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 918833285130780683) (lf 6494001592850987663380) (lf 1695919)) (node (lf 7449468971) (lf 8855301932278463594524) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1008918474770874444) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1103512762401538096) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 1080973870792310856) (lf 909828289865531414) (lf 47832446984211)) (node (lf 1396149973036613654) (lf 981894681472860204) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 122610245066955) (lf 2007224) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 7231754255613330292744) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1035953265466703883) (lf 14497021984) (lf 6375612447)) (node (lf 140750441922744) (lf 1144026467618357300) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029808136231) (lf 12349243412) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 6494001586253917896712) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 972874285662470152) (lf 548899)) (node (lf 35736342700049) (lf 6641530511643681980440) (lf 122060286967840) (lf 35736342700049)) (node (lf 55531042021443) (lf 1144037462734798900) (lf 55531042021443) (lf 55531042021443)) (node (lf 131956832239816) (lf 96767089967126) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 614411) (lf 1008892087498440732) (lf 7674593209172499939340) (lf 614411)) (node (lf 1368201) (lf 8855446045267516456984) (lf 936857586492899398) (lf 1368201)) (node (lf 14698520779) (lf 1080969471739166784) (lf 14698520779) (lf 14698520779)) (node (lf 2007219) (lf 130852890460196) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 98965107179572) (lf 8191246162823429537812) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 85769960718364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901283135817486237712) (lf 125352379449428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244301) (lf 111063425695806) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 123154362794068) (lf 1071975468637208598) (lf 101715094462613)) (node (lf 106115288719513) (lf 1026940573351444524) (lf 106115288719513) (lf 106115288719513)) (node (lf 140202833862815) (lf 1103478674856214536) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522871) (lf 6051207670890045292552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 83571943604235) (lf 7453367386077380771848) (lf 1597603)) (node (lf 11476983971) (lf 8855211858086892765208) (lf 999917875538673700) (lf 11476983971)) (node (lf 1026932878448541828) (lf 918834385179476022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941709) (lf 1103473178505953306) (lf 1941709) (lf 1941709))) (node (node (lf 95118293049477) (lf 918828891043889196) (lf 972886380558991372) (lf 95118293049477)) (node (lf 11745468587) (lf 774704903586414620) (lf 972886383914434622) (lf 11745468587)) (node (lf 130306155323595) (lf 109959216545864) (lf 130306155323595) (lf 130306155323595)) (node (lf 3080313) (lf 130853024677926) (lf 3080313) (lf 3080313))) (node (node (lf 46732801122323) (lf 918839886160166976) (lf 882787994900365334) (lf 46732801122323)) (node (lf 16174817457) (lf 1144039660147474460) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 1080989269525135460) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293463) (lf 1103492972668338246) (lf 3293463) (lf 3293463))) (node (node (lf 10671595675) (lf 125353386082390) (lf 747687700647411744) (lf 10671595675)) (node (lf 35738356211759) (lf 981884786404933684) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179345) (lf 1103512759717183496) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 828747002958528520) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 774702707851493400) (lf 6124985642184786214924) (lf 10000375941)) (node (lf 125906229436579) (lf 7379562404179991855128) (lf 7674737338654227218470) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 1144024269400375360) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114734831) (lf 11140382752) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187979) (lf 1080958476085461003) (lf 792714901499150356) (lf 1187979)) (node (lf 95119232770189) (lf 810733702887145500) (lf 999917878088810570) (lf 95119232770189)) (node (lf 6376005711) (lf 1008918473160163404) (lf 6376005711) (lf 6376005711)) (node (lf 1153061708850118846) (lf 104465416306736) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 99516071190661) (lf 918844284206678088) (lf 7305658333195195957270) (lf 99516071190661)) (node (lf 169328347742228) (lf 8412535047308448284716) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681532436) (lf 1144046262049177700) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244321) (lf 134705074339934) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 17047437319) (lf 1071947978161569824) (lf 1279038238836817932)) (node (lf 140200551833775) (lf 900818887292551220) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779)) (node (lf 3293521) (lf 936823494652723208) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 83572212826136) (lf 7305604284502109274124) (lf 1122313)) (node (lf 10847144907794593103878) (lf 981896879153971224) (lf 8191237171017337569328) (lf 10847144907794593103878)) (node (lf 119311039013061) (lf 119859653034048) (lf 119311039013061) (lf 119311039013061)) (node (lf 1657386792661942320) (lf 134706147213344) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 98965375320116) (lf 8781397857995132813332) (lf 2214731789)) (node (lf 11879702699) (lf 981894680399118364) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 1080976068808933452) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 13154844740) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 139651399639112) (lf 1071957876451164182) (lf 84023517546408279848181766)) (node (lf 1396149973036613654) (lf 918828887621337132) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 122060489244874) (lf 2007256) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457325) (lf 972854494452875272) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 125352379449355) (lf 909831583300042784) (lf 4228112407)) (node (lf 4765294659) (lf 1080962874132299828) (lf 4765294659) (lf 4765294659)) (node (lf 16040911075) (lf 1103490770289606676) (lf 16040911075) (lf 16040911075)) (node (lf 3490145) (lf 7305658325498614562824) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 909828288926007304) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 981870490874511384) (lf 855785095276511268) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 1144039661758087220) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906463915) (lf 104463671476246) (lf 15906463915) (lf 15906463915))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 7305703363693911605260) (lf 1663115)) (node (lf 12416491657) (lf 1026904285978066968) (lf 936859785516154954) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 8265060189303468556360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 12349390886) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 139650056749067) (lf 8191291198819703324692) (lf 12013707411)) (node (lf 106114751783085) (lf 85769960734748) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 131949449314388) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211535) (lf 14497071166) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007061) (lf 125353654517844) (lf 855768595756744730) (lf 119309428007061)) (node (lf 12416622745) (lf 139652607868972) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708908190) (lf 104462731952136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 828744803935240200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 105562176487435) (lf 7674737322161552801800) (lf 1409359877)) (node (lf 55528357404707) (lf 7379508360984463310872) (lf 882806693175001126) (lf 55528357404707)) (node (lf 56629748359235) (lf 1026920777310175286) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177901) (lf 96767358402586) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 94563637493771) (lf 675621310113693716) (lf 6346382602072256233604)) (node (lf 1433771) (lf 8486276978811053899804) (lf 972886384317087812) (lf 1433771)) (node (lf 130306155323589) (lf 119860190183496) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007277) (lf 104465013653546) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 105562176667712) (lf 118757322391574) (lf 46732801155093)) (node (lf 12282405043) (lf 139648446693404) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 139653413552230) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3522841) (lf 134704671539270) (lf 3522841) (lf 3522841))) (node (node (lf 14698127515) (lf 17046757462) (lf 855774093314916384) (lf 14698127515)) (node (lf 12953575607) (lf 819754096281436212) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564909264) (lf 9395503116) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195211) (lf 7453178234893030866952) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 864774700399067160) (lf 7453151215494289850380) (lf 13221666949)) (node (lf 12148056197) (lf 8265006119719660945432) (lf 999917875672891430) (lf 12148056197)) (node (lf 44535120453701) (lf 8412634137495366893632) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735759) (lf 16443179040) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695889) (lf 139649519812619) (lf 936830091722489876) (lf 1695889)) (node (lf 1062944631225090188) (lf 981884784794320924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 112158239785036) (lf 7449731147) (lf 7449731147)) (node (lf 17249067249) (lf 1103492971191943216) (lf 17249067249) (lf 17249067249))) (node (node (lf 810733705035423890) (lf 119860190306376) (lf 972870988067061782) (lf 810733705035423890)) (node (lf 101716973625493) (lf 864785692092792876) (lf 101716973625493) (lf 101716973625493)) (node (lf 188022797295638) (lf 139654083838064) (lf 188022797295638) (lf 188022797295638)) (node (lf 3195173) (lf 1103512765488545886) (lf 3195173) (lf 3195173))) (node (node (lf 10537353364) (lf 1026943867054456843) (lf 936845484885409824) (lf 10537353364)) (node (lf 35738356162593) (lf 900818889574252596) (lf 35738356162593) (lf 35738356162593)) (node (lf 23891583012) (lf 122055186694156) (lf 23891583012) (lf 23891583012)) (node (lf 3424597) (lf 6493992579054663139336) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 810733703893778460) (lf 101164465258508) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 918817894920978456) (lf 8191291214212866113584) (lf 12282290339)) (node (lf 14564335817) (lf 1035947773948379200) (lf 14564335817) (lf 14564335817)) (node (lf 16175194321) (lf 134702523777060) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957257) (lf 119858847449099) (lf 7674638249566820237332) (lf 5435957257)) (node (lf 12819226795) (lf 900805695434719260) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 8053768276) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 13557497930) (lf 3449251) (lf 3449251))) (node (node (lf 819738705199775878) (lf 112159246434380) (lf 7305793441184017317910) (lf 819738705199775878)) (node (lf 105015642742935) (lf 1144026467081486380) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 1103463281693196296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211569) (lf 6124985639985762959368) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 1080990363466727526) (lf 891820483057057824) (lf 12819095707)) (node (lf 13624713411) (lf 1026919677798563892) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 114359142055956) (lf 16040911015) (lf 16040911015)) (node (lf 3424613) (lf 8191102041038283653128) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 7674611221371986198536) (lf 286725)) (node (lf 18144022470681) (lf 139653412601867) (lf 118760543928352) (lf 18144022470681)) (node (lf 15235342531) (lf 1080983769416859700) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 134700240994326) (lf 15504023753) (lf 15504023753))) (node (node (lf 13490069641) (lf 864776894657298443) (lf 936825693675978764) (lf 13490069641)) (node (lf 12416508069) (lf 1080947480969510936) (lf 891820490707484740) (lf 12416508069)) (node (lf 12175202411205714526218) (lf 8855446067257749012544) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177937) (lf 108862657576996) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456909) (lf 1026919680147488820) (lf 7305793440084505690132) (lf 11879456909)) (node (lf 1450033) (lf 8855355975473992138780) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 14630715476) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 134705074077790) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1035940071326973963) (lf 7674737329858134196246) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 1035922479140995116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312652513787934) (lf 134699301470216) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391797) (lf 7305577260705321746440) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3473785) (lf 7231979435594699227144) (lf 1335431)) (node (lf 1335331) (lf 6641602569237720039448) (lf 7674728330355460833316) (lf 1335331)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857723248842) (lf 1103496267982045206) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 81000833945388945089052676) (lf 85769960259595) (lf 909828289194442764) (lf 81000833945388945089052676)) (node (lf 1515657) (lf 139648178257944) (lf 122060287705182) (lf 1515657)) (node (lf 44535388872717) (lf 119860189888584) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 1103492970520854566) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 100064618528822) (lf 7305604289999667413014) (lf 12013756563)) (node (lf 12953460909) (lf 8412724189696705167388) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353743) (lf 123153356161110) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178773) (lf 1103492972534120516) (lf 3178773) (lf 3178773))) (node (node (lf 972878684850667656) (lf 9060679764) (lf 7305658335394219212826) (lf 972878684850667656)) (node (lf 12013887643) (lf 1026915281094344748) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 111059801817096) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 7674521149379438624776) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 972891877848776712) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 8264952076524132401176) (lf 7305766428382346068006) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 8855473083357955145782) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897103) (lf 111061009776666) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253969) (lf 119858310512651) (lf 7231799298206673846292) (lf 253969)) (node (lf 24741897609229) (lf 7084360458003596869660) (lf 1071975471724216388) (lf 24741897609229)) (node (lf 936861435992506508) (lf 1026930674257133640) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141304358887615) (lf 14496907306) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 83417800140907063963435012) (lf 1035933476472012864) (lf 7231862349700968775702) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 1026943868396666976) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3391773) (lf 134704671572042) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 126458468032614) (lf 855775192826560544) (lf 1286173)) (node (lf 140200686117039) (lf 8265006135112823734324) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 134702523580428) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 765686706262507528) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 119856969080856) (lf 7010438364923710062604) (lf 188423)) (node (lf 125906229436549) (lf 7527172385566955733016) (lf 891813893100847152) (lf 125906229436549)) (node (lf 1477224663142154248) (lf 119859653017664) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17114718415) (lf 134703462531104) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 900818890580885556) (lf 7305649324896429572116) (lf 1433735)) (node (lf 7449485359) (lf 864776895999770652) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 119860458618956) (lf 14027448519) (lf 14027448519)) (node (lf 17248821441) (lf 14496956464) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830433718291) (lf 1026930672914726923) (lf 855785094336987158) (lf 47830433718291)) (node (lf 1098979476296204436) (lf 1144019870011621420) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564262040) (lf 16443031590) (lf 14564262040) (lf 14564262040)) (node (lf 3260711) (lf 6124949611188743929864) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 123153356161035) (lf 108863999754272) (lf 2214846491)) (node (lf 141300197744817) (lf 8412634130898297126964) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 1103473178103300116) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 7674584199774221926408) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 7305703361494888349704) (lf 548875)) (node (lf 35736342732825) (lf 17046757496) (lf 118761215098912) (lf 35736342732825)) (node (lf 1613893) (lf 8486511179185817124916) (lf 1613893) (lf 1613893)) (node (lf 1974501) (lf 91269531746326) (lf 1974501) (lf 1974501))) (node (node (lf 106507) (lf 85770967351324) (lf 7305649320498383061004) (lf 106507)) (node (lf 11879637129) (lf 119856968957976) (lf 999906881764573252) (lf 11879637129)) (node (lf 13893214411) (lf 1026926276210622528) (lf 13893214411) (lf 13893214411)) (node (lf 2023669) (lf 134704671260708) (lf 2023669) (lf 2023669))) (node (node (lf 936845489248239752) (lf 1080962875676033076) (lf 7453376399873705295892) (lf 936845489248239752)) (node (lf 62126769446957) (lf 1008892084881096732) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 123153356161108) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326217) (lf 1103489673596534846) (lf 3326217) (lf 3326217))) (node (node (lf 1261021641035644936) (lf 9060401236) (lf 972891878788300822) (lf 1261021641035644936)) (node (lf 12416639157) (lf 1026915279752052780) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 1103473177297993736) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522869) (lf 8191020976244990836744) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3219847) (lf 972881982243979272) (lf 1597579)) (node (lf 11208532131) (lf 981879286967664664) (lf 8191246171619522560036) (lf 11208532131)) (node (lf 918844288368394372) (lf 900819986669961270) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130857051963562) (lf 1103503964563554326) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 95118293082253) (lf 864785695515344940) (lf 972885281047347212) (lf 95118293082253)) (node (lf 1342096881098178570) (lf 7379472334386467536924) (lf 972885284402790462) (lf 1342096881098178570)) (node (lf 1495237412451287052) (lf 109959216529480) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139654554501302) (lf 14496874534) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 15944596496403) (lf 100064618807350) (lf 792716001010778134) (lf 15944596496403)) (node (lf 132504104607917) (lf 8486529180390187106332) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 1026943874973335648) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211543) (lf 14497120324) (lf 3211543) (lf 3211543))) (node (node (lf 10404098780955983101962) (lf 17046339595) (lf 7453376403172240179226) (lf 10404098780955983101962)) (node (lf 11946770586) (lf 139649520435244) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457250336) (lf 14496628744) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 693629111553441800) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 9060679691) (lf 1071975467697684488) (lf 9463472261)) (node (lf 12148056227) (lf 810731503863889944) (lf 972885282792177702) (lf 12148056227)) (node (lf 113812943986883) (lf 981894682815037504) (lf 113812943986883) (lf 113812943986883)) (node (lf 13503521126143398363182) (lf 130852219371546) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647199) (lf 1026915279751708683) (lf 8191029990041315360788) (lf 647199)) (node (lf 1351104630041640972) (lf 8264952078723155656732) (lf 972891882009526342) (lf 1351104630041640972)) (node (lf 1695823) (lf 139651399483464) (lf 1695823) (lf 1695823)) (node (lf 140204310257855) (lf 134702523875376) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99516339626131) (lf 105561169854475) (lf 6494001593950499291158) (lf 99516339626131)) (node (lf 1482805) (lf 1144013272941756460) (lf 1482805) (lf 1482805)) (node (lf 22817710148) (lf 139653010096224) (lf 22817710148) (lf 22817710148)) (node (lf 3522845) (lf 134704671621200) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 14630838392) (lf 936839987327189024) (lf 18143888187405)) (node (lf 17114325175) (lf 1144019870548492340) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 108861046964236) (lf 1892579) (lf 1892579)) (node (lf 3211601) (lf 882780298318970888) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 972859992279531532) (lf 1237127)) (node (lf 56628540137507) (lf 900803496411463704) (lf 7305793455477668479024) (lf 56628540137507)) (node (lf 119311039013063) (lf 1080969471202066496) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856716849) (lf 16443441184) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 918833289358835764) (lf 7231871355800711905300) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 864776898415689756) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1026932873280389196) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 130853695766576) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 109960223457352) (lf 936849887629803542) (lf 47832447049751)) (node (lf 170428463505446) (lf 8855337969871575646252) (lf 170428463505446) (lf 170428463505446)) (node (lf 122610245066907) (lf 16443228222) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7305541231908302716936) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1080989263955099748) (lf 122058139484192) (lf 2080595991)) (node (lf 140750441922736) (lf 119858847711284) (lf 140750441922736) (lf 140750441922736)) (node (lf 196819964190790) (lf 1103486372243030036) (lf 196819964190790) (lf 196819964190790)) (node (lf 3342687) (lf 828753600028393480) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 855785093397463048) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 7084252369413516525592) (lf 130856380121120) (lf 53330676293657)) (node (lf 46734412161093) (lf 8486529193584326639668) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960227) (lf 134702523662358) (lf 16040960227) (lf 16040960227))) (node (node (lf 1155211) (lf 1026906483658555399) (lf 828755799320117260) (lf 1155211)) (node (lf 12416589989) (lf 1008889887468552216) (lf 118760544862278) (lf 12416589989)) (node (lf 13893198019) (lf 139650862612544) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 1103475378334548006) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 98964099989515) (lf 8781541973183208931348) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 139648446398492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 139653278367828) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 1103496270666399806) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 123151745449995) (lf 738675003700281370) (lf 119307280507029)) (node (lf 12416639129) (lf 1035947772606201900) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612367) (lf 134702523547656) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162431) (lf 6124994647185017716744) (lf 3162431) (lf 3162431)))) (node (node (node (lf 7158066364012550996100) (lf 85770966892555) (lf 7674728314962298044424) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 774702706844860440) (lf 7305703377987562766374) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 8412634131997808754742) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941677) (lf 1103475377529241626) (lf 1941677) (lf 1941677))) (node (node (lf 112710479093893) (lf 918828887084204043) (lf 972888579582279692) (lf 112710479093893)) (node (lf 11611234467) (lf 981879287236100124) (lf 8191246185913173721150) (lf 11611234467)) (node (lf 114912724082829) (lf 1008926176720977992) (lf 114912724082829) (lf 114912724082829)) (node (lf 3080313) (lf 96768432144426) (lf 3080313) (lf 3080313))) (node (node (lf 29139004497941) (lf 105562176651328) (lf 891795194289324054) (lf 29139004497941)) (node (lf 16174686353) (lf 1035913684256079900) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 125358956281956) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326231) (lf 111063962566726) (lf 3326231) (lf 3326231))) (node (node (lf 120407194837147) (lf 126452897726550) (lf 765702099425329184) (lf 120407194837147)) (node (lf 35738356211743) (lf 8264961099116549947444) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345490649) (lf 81373255860236) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408201) (lf 7010456377123196321800) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 810731504870522904) (lf 6493920523659648335884) (lf 11074117765)) (node (lf 12148121765) (lf 7527136356769936703512) (lf 972886382303821862) (lf 12148121765)) (node (lf 1035941177416278150) (lf 918839882737614912) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194319) (lf 134701583253536) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187975) (lf 94567060668460) (lf 101165002129428) (lf 1187975)) (node (lf 97318390243469) (lf 1144013271868014620) (lf 999917878491463760) (lf 97318390243469)) (node (lf 7449747535) (lf 1026932871938080844) (lf 7449747535) (lf 7449747535)) (node (lf 1153061708849987774) (lf 1103489672657010736) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99516339626117) (lf 109960223162440) (lf 7674593214670058078230) (lf 99516339626117)) (node (lf 169328347742228) (lf 819749698234925100) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681532436) (lf 139653278531684) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277089) (lf 14899937374) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 17047437447) (lf 101166881308704) (lf 1279039888305586188)) (node (lf 140200551833759) (lf 981894682009731124) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859747) (lf 134704671064076) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 118756382867464) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852209157) (lf 139648178380824) (lf 738667307118886924) (lf 40133852209157)) (node (lf 10847144912192639614982) (lf 8265060162915189489688) (lf 7674737344151785357360) (lf 10847144912192639614982)) (node (lf 14027399365) (lf 105561170034752) (lf 14027399365) (lf 14027399365)) (node (lf 202317723467824) (lf 1103473179177041956) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473613) (lf 98965106901044) (lf 7231916391796985692180) (lf 3288473613)) (node (lf 12819243183) (lf 8265042150715703230492) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 139651667918924) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 134703463465030) (lf 3318163) (lf 3318163))) (node (node (lf 100615985504407) (lf 112159246417996) (lf 7453340372176197894166) (lf 100615985504407)) (node (lf 105015777091735) (lf 981896880496148524) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244826) (lf 16443490398) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506477) (lf 8190984947447971807240) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 125353654681700) (lf 936853181466918944) (lf 6375596055)) (node (lf 5033730115) (lf 98964100251700) (lf 5033730115) (lf 5033730115)) (node (lf 15504007367) (lf 108861583835156) (lf 15504007367) (lf 15504007367)) (node (lf 3514795) (lf 7453232278088559411208) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 936849886690279432) (lf 1335429)) (node (lf 87046201075363972919820312) (lf 8412417942723020161048) (lf 891813892295540772) (lf 87046201075363972919820312)) (node (lf 55530505150469) (lf 1035926878395613236) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040878283) (lf 1103489670912180246) (lf 16040878283) (lf 16040878283))) (node (node (lf 1155085) (lf 1035913683047514123) (lf 7674638245168773726220) (lf 1155085)) (node (lf 1515685) (lf 1144039659879039000) (lf 118760813297738) (lf 1515685)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 1103486373450989606) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 139650057461812) (lf 8781587009179482718228) (lf 14161191059)) (node (lf 132503030849709) (lf 1026940572277702684) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 139654083772500) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244303) (lf 1103512763341062206) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007049) (lf 126452897726548) (lf 891797393312579610) (lf 119309428007049)) (node (lf 12953526425) (lf 8412724198492798189612) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479582) (lf 1103489669972656136) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408193) (lf 7010438362724686807048) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 112159246352395) (lf 972886380290555912) (lf 2483101701)) (node (lf 55528894275619) (lf 7527082313574408159256) (lf 891813892429758502) (lf 55528894275619)) (node (lf 47834058006599) (lf 1026940574022533174) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 134702523695130) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 94567328809004) (lf 6051207677487115059220) (lf 7526974222789667537028)) (node (lf 1400995) (lf 8855211860285916020764) (lf 8191246189211708604484) (lf 1400995)) (node (lf 114912724033677) (lf 139652608098376) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181868268) (lf 108863060230186) (lf 17181868268) (lf 17181868268))) (node (node (lf 29139004465157) (lf 119859653435456) (lf 999881586956828694) (lf 29139004465157)) (node (lf 1482931) (lf 6715425585324827770924) (lf 1482931) (lf 1482931)) (node (lf 8265082710607389065360) (lf 131956026048624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162395) (lf 14497136710) (lf 3162395) (lf 3162395))) (node (node (lf 10671579283) (lf 123159933149280) (lf 882795691481792544) (lf 10671579283)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 1103472078054785036) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244363) (lf 7674539163777948139528) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 900803497418096664) (lf 7674512144379207122956) (lf 13221798021)) (node (lf 15369412773) (lf 8412580072309605793816) (lf 7305703380186586021930) (lf 15369412773)) (node (lf 40136939708425) (lf 8855355995265201438784) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 1507360) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302667) (lf 819754097288069172) (lf 118757188173844) (lf 1302667)) (node (lf 1062946280693858444) (lf 8412535038512355262492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 139651667624012) (lf 6375989319) (lf 6375989319)) (node (lf 17249067233) (lf 111062486171696) (lf 17249067233) (lf 17249067233))) (node (node (lf 810731505810817156) (lf 119860189790219) (lf 7231916392896497319958) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 981890283426283564) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 188022327394326) (lf 16442785800) (lf 188022327394326) (lf 188022327394326)) (node (lf 3227941) (lf 5460866824533992112136) (lf 3227941) (lf 3227941))) (node (node (lf 10537353356) (lf 1035951068658057312) (lf 118759067353120) (lf 10537353356)) (node (lf 175926223028272) (lf 1144024268595068980) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848296484) (lf 1103464382010146836) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473749) (lf 828752500516749320) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205138888510980100) (lf 810733704162213916) (lf 855760899175350284) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 1144026465739309080) (lf 999917876343980080) (lf 15503515811)) (node (lf 14027399305) (lf 1080983770222166080) (lf 14027399305) (lf 14027399305)) (node (lf 16175194289) (lf 1103486373316771876) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288604689) (lf 1008905279020367879) (lf 891813891221798932) (lf 3288604689)) (node (lf 16040452267) (lf 1144024266984456220) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 123159932829780) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 134704134553680) (lf 3482023) (lf 3482023))) (node (node (lf 819742003801809030) (lf 119860458258443) (lf 7674728322658879438870) (lf 819742003801809030)) (node (lf 135802505322663) (lf 94563772039212) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 81372987424776) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 6493920521460625080328) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 1080990361923141643) (lf 936856480001851424) (lf 14966579355)) (node (lf 14161584323) (lf 98964100268084) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 14496727060) (lf 16577781959) (lf 16577781959)) (node (lf 3457381) (lf 8781397851398063046664) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 828759097586614280) (lf 548869)) (node (lf 35736342749213) (lf 131950456012912) (lf 999907975236206624) (lf 35736342749213)) (node (lf 14161633475) (lf 119858848006196) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 10066591766) (lf 1892581) (lf 1892581))) (node (node (lf 13490135177) (lf 900805696441352220) (lf 118756651302924) (lf 13490135177)) (node (lf 11208532105) (lf 83570937462808) (lf 909834889216999492) (lf 11208532105)) (node (lf 1486229663507824650) (lf 1008911877701107776) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 17248952529) (lf 1103492970386636836) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026940557) (lf 1026919677798285323) (lf 7674728321559367811092) (lf 14026940557)) (node (lf 35737416622125) (lf 918820093944234012) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418129) (lf 17047437396) (lf 62127843418129) (lf 62127843418129)) (node (lf 3227913) (lf 14899675230) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 1080976069815566412) (lf 972886381230080022) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 1080958476085788716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393488019486) (lf 9127067656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424565) (lf 7453151213295266594824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3506553) (lf 7305766411889671651336) (lf 1597575)) (node (lf 2617548835) (lf 7084324427007554584600) (lf 972885282657959972) (lf 2617548835)) (node (lf 112713432342661) (lf 864791189650931766) (lf 112713432342661) (lf 112713432342661)) (node (lf 130857723248810) (lf 114359276273686) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81000834017446539126980612) (lf 139648446816284) (lf 936849886958714892) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 6641602571436743295004) (lf 130856380727406) (lf 828759099600830600)) (node (lf 1495239061920104516) (lf 1008916274136907848) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114783975) (lf 1103496269055787046) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 119858982346806) (lf 7453178242589612261398) (lf 14161240211)) (node (lf 11879686289) (lf 8855446047466539712540) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 125352379449430) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195157) (lf 1103496271069052996) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850651272) (lf 8053751819) (lf 7305703371390492999706) (lf 972878684850651272)) (node (lf 12752142506) (lf 1144039661221216300) (lf 12752142506) (lf 12752142506)) (node (lf 53332689952801) (lf 1103496267042521096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 972859992011096072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 125353386082315) (lf 8191291192222633558024) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 8412526029114077249560) (lf 8191210143922015158310) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 1080963974181027894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856897071) (lf 114359544709146) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647185) (lf 1008900883591462956) (lf 7305586274501646270484) (lf 647185)) (node (lf 26941055082509) (lf 7527082315773431414812) (lf 972888583474593862) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 1144039663100264520) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141304358756543) (lf 1103503965905731626) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 83418980732527781374738436) (lf 1035933474257109003) (lf 7305649325995941199894) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 8412526040109193527340) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 3440925) (lf 1103503968053215306) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 126458467762187) (lf 882796790993436704) (lf 18143888236565)) (node (lf 140200686117023) (lf 8412580087702768582708) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876195) (lf 12349177868) (lf 1876195) (lf 1876195)) (node (lf 3490125) (lf 792708304429383688) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 7231799293808627335180) (lf 319495)) (node (lf 8412526040113556504708) (lf 900803493995544600) (lf 118759605272624) (lf 8412526040113556504708)) (node (lf 1477224663142137864) (lf 1008911876090396736) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 17114718383) (lf 13288128544) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 900818886352863243) (lf 7674584206371291693076) (lf 1695879)) (node (lf 3154468903) (lf 981890282352541724) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 139652608131148) (lf 14966989007) (lf 14966989007)) (node (lf 1157564758318907584) (lf 1103503966308384816) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 47830836387863) (lf 1035937874518523976) (lf 882806692101259286) (lf 47830836387863)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 123159866572952) (lf 16443064362) (lf 123159866572952) (lf 123159866572952)) (node (lf 3309863) (lf 6493884492663606050824) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 139653010219104) (lf 111063023042592) (lf 2214846487)) (node (lf 106115624272048) (lf 8855355988668131672116) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 1103478675661520916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 972867688592605192) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 7453277314084833198088) (lf 286739)) (node (lf 53328528777241) (lf 17046634507) (lf 999913472794427424) (lf 53328528777241)) (node (lf 46734412128323) (lf 8855446060660679245876) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876169) (lf 93468555034646) (lf 1876169) (lf 1876169))) (node (node (lf 221195) (lf 85770967367708) (lf 7231871351402665394188) (lf 221195)) (node (lf 1450151) (lf 139652607705112) (lf 1071964475802632260) (lf 1450151)) (node (lf 120410282221763) (lf 1144039662563393600) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 1103503965503078436) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1080962874132037643) (lf 7674737328758622568468) (lf 1204243)) (node (lf 62125695672337) (lf 1026906483659014172) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 139653009899604) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178765) (lf 1103490773108179006) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685128) (lf 14630838356) (lf 8191291199919214952470) (lf 1261025489527685128)) (node (lf 101717107974297) (lf 139649520156716) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025195679) (lf 1103475376321282056) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359031) (lf 8781316786604770230280) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3416479) (lf 8191210127429340741640) (lf 1335443)) (node (lf 11476967587) (lf 8264916047727113371672) (lf 972891879727824932) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 900819986804178998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974509) (lf 1103512760656707606) (lf 1974509) (lf 1974509))) (node (node (lf 112710479126669) (lf 864785690750451723) (lf 7453376395475658784780) (lf 112710479126669)) (node (lf 1342097980609806346) (lf 7527046286976412385308) (lf 7453376422963449479230) (lf 1342097980609806346)) (node (lf 1495239061920055308) (lf 139651399188552) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3080313) (lf 1103503965637296166) (lf 3080313) (lf 3080313))) (node (node (lf 29139004465171) (lf 100063611633675) (lf 101165136347158) (lf 29139004465171)) (node (lf 132503030833297) (lf 8855464061865049227292) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 1080987070501879904) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 1103503967650562116) (lf 3227927) (lf 3227927))) (node (node (lf 1270030489893355530) (lf 14630838358) (lf 7674737332057157451802) (lf 1270030489893355530)) (node (lf 104465551409306) (lf 7084369478396991160372) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457250336) (lf 1103503963624030216) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 6051225685288554807304) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 17046757387) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 15369281699) (lf 1144013271599579160) (lf 8191237165519779430438) (lf 15369281699)) (node (lf 927851487757353094) (lf 8855337980866691924032) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1648378493358686254) (lf 134701180551200) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647215) (lf 1035922479140667403) (lf 738671705165398036) (lf 647215)) (node (lf 1351106279510409228) (lf 8412526031313100505116) (lf 999917877820375110) (lf 1351106279510409228)) (node (lf 5436465227) (lf 112155958083660) (lf 5436465227) (lf 5436465227)) (node (lf 140203773386943) (lf 12349472816) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86321931657349) (lf 139650862735424) (lf 828753600967917590) (lf 86321931657349)) (node (lf 20669964324) (lf 819749695819005996) (lf 20669964324) (lf 20669964324)) (node (lf 22817710100) (lf 1035953266674679908) (lf 22817710100) (lf 22817710100)) (node (lf 3178785) (lf 14497218640) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635348) (lf 14630715403) (lf 118758396182560) (lf 1279039888305635348)) (node (lf 17114325167) (lf 7527172400960118521908) (lf 17114325167) (lf 17114325167)) (node (lf 15504007363) (lf 111060070252556) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 891787497707929608) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 1080947482513244184) (lf 8781325796003048243212) (lf 1368199)) (node (lf 56628540203047) (lf 1144024266716020760) (lf 7674728336952530599984) (lf 56628540203047)) (node (lf 14027399367) (lf 105561170018368) (lf 14027399367) (lf 14027399367)) (node (lf 202317723713616) (lf 1769504) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187857) (lf 98965106884660) (lf 7305658332095684329492) (lf 1187857)) (node (lf 7449468967) (lf 1144019868937879580) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1144039663368699980) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 12752191550) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 109959216431115) (lf 118759605059606) (lf 84022336846697872777953286)) (node (lf 170428463505430) (lf 900814491527741484) (lf 170428463505430) (lf 170428463505430)) (node (lf 122610245001371) (lf 16443326538) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 7453115184498247565320) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 1080989262411497483) (lf 130854232637472) (lf 4228112411)) (node (lf 140750441873584) (lf 1008905279020630068) (lf 140750441873584) (lf 140750441873584)) (node (lf 196819964190758) (lf 104463537258516) (lf 196819964190758) (lf 196819964190758)) (node (lf 3408225) (lf 7010510420318724866056) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 882806691161735176) (lf 1106053)) (node (lf 53330676293649) (lf 7526974227183351070744) (lf 7305658340891777351716) (lf 53330676293649)) (node (lf 55530505183301) (lf 8855464075059188760628) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040960203) (lf 12349259798) (lf 16040960203) (lf 16040960203))) (node (node (lf 1269899) (lf 1026906486007955484) (lf 7453250294686092181516) (lf 1269899)) (node (lf 11879620745) (lf 1144037460855750680) (lf 999907981276201030) (lf 11879620745)) (node (lf 14698537163) (lf 918844280784126024) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 1103478676869480486) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 98965375615028) (lf 8191264177221939052564) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 119857237114908) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298454544) (lf 1080990361923141716) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326221) (lf 114361960628286) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007063) (lf 125353386082388) (lf 747682203089240090) (lf 119309428007063)) (node (lf 12953526453) (lf 1080983768879988780) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 12349145096) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277119) (lf 6272568599774962565128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 98965106622475) (lf 972885280778911752) (lf 1089541)) (node (lf 1351717) (lf 1144008873553002520) (lf 7674638259462424887334) (lf 1351717)) (node (lf 1630279) (lf 918834387595395126) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 93468823470106) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835717) (lf 94563637493767) (lf 972891878117212172) (lf 112711552835717)) (node (lf 11611234467) (lf 8264916049926136627228) (lf 972891881472655422) (lf 11611234467)) (node (lf 130305886871749) (lf 1035947774485250120) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105589) (lf 12349423658) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 105558753935371) (lf 909809593067241494) (lf 46731190542357)) (node (lf 132504104607889) (lf 1080949680529866780) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 139653279334500) (lf 132505178546321) (lf 132505178546321)) (node (lf 3408153) (lf 1103496271203270726) (lf 3408153) (lf 3408153))) (node (node (lf 10537361555) (lf 131950455947350) (lf 792723697592205344) (lf 10537361555)) (node (lf 11732417495893667069982) (lf 8412535051706494795828) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490641) (lf 1103466580496564236) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457353) (lf 7231817306008113594376) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 810731505138958360) (lf 7231790286609372577804) (lf 13221601413)) (node (lf 11611185285) (lf 864774696976515096) (lf 972891879862042662) (lf 11611185285)) (node (lf 1035941177349128326) (lf 981896881838325824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 134701985955872) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302673) (lf 94566053412875) (lf 882786895388737556) (lf 1302673)) (node (lf 1062946280693907620) (lf 7379517370382741323804) (lf 1071975472529522768) (lf 1062946280693907620)) (node (lf 5302214727) (lf 1035940071327039564) (lf 5302214727) (lf 5302214727)) (node (lf 1153061708313116862) (lf 1103490772168654896) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6641530511650192507012) (lf 109960223178824) (lf 972868789043773462) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 1144014372453400620) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1080990362460094566) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326241) (lf 134706148081774) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 17047437451) (lf 882802288551657504) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 8265042163909842763828) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 14496661516) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 999873890375434248) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852274697) (lf 774704906874748956) (lf 747674506507845644) (lf 40133852274697)) (node (lf 10847144912193109417990) (lf 8412634115505134338072) (lf 972886382974910512) (lf 10847144912193109417990)) (node (lf 14564270277) (lf 1008926176184107072) (lf 14564270277) (lf 14564270277)) (node (lf 132507192107185) (lf 1103478676735262756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214731785) (lf 119858847449095) (lf 7305703368091958116372) (lf 2214731785)) (node (lf 16040468655) (lf 8412616103305648078876) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 14630436948) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 13289062470) (lf 3326211) (lf 3326211))) (node (node (lf 6715326495144419672198) (lf 112155823800331) (lf 7674701301061115166742) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 8265060173910305767468) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489179290) (lf 16443621486) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522861) (lf 5534689829625983565832) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 139653278654564) (lf 118760006991904) (lf 6375858207)) (node (lf 5033746499) (lf 139650057011252) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 1103492969312894996) (lf 16577847527) (lf 16577847527)) (node (lf 3539297) (lf 7674593206973476683784) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 118759604944904) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 8855139800492854706200) (lf 936849888569327652) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1080962874669400116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040878251) (lf 107762206408726) (lf 16040878251) (lf 16040878251))) (node (node (lf 42333143965709) (lf 1080949681536499740) (lf 8191147079233580695564) (lf 42333143965709)) (node (lf 1351817) (lf 1035911485232824344) (lf 118761215950928) (lf 1351817)) (node (lf 44535388921925) (lf 918844283200045128) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 104464745218086) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 693636808134836246) (lf 10403111059)) (node (lf 12953460911) (lf 1035947771532460060) (lf 12953460911) (lf 12953460911)) (node (lf 132505178595533) (lf 17046634580) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260687) (lf 130854635290686) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 126450682986507) (lf 909811792090497050) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 8855446056262632734764) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9371954918371161129118) (lf 1103490769484300296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440961) (lf 7231799291609604079624) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 9060384779) (lf 7674755336560062316552) (lf 4630585349)) (node (lf 55528894341157) (lf 810731501447970840) (lf 936849888703545382) (lf 55528894341157)) (node (lf 56630151028807) (lf 119858982223926) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 12349292570) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 94567060389932) (lf 6124994653782087483412) (lf 7527046280383705464964)) (node (lf 1417261) (lf 774704905868115996) (lf 972891881875308612) (lf 1417261)) (node (lf 130306155323533) (lf 8855446071655795523656) (lf 130306155323533) (lf 130306155323533)) (node (lf 141304358953199) (lf 111062083518506) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 46731190509573) (lf 119859652853771) (lf 1071939182068498454) (lf 46731190509573)) (node (lf 12148170915) (lf 7527082324569524437036) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 139654084640880) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195163) (lf 1103503967784779846) (lf 3195163) (lf 3195163))) (node (node (lf 14698143899) (lf 125358956118023) (lf 118758261948448) (lf 14698143899)) (node (lf 12953575583) (lf 7527136372163099492404) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668568) (lf 1103473177566429196) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342667) (lf 972862191034384392) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 918817895927611416) (lf 675616912067182604) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 8855301930079440338968) (lf 7453376411968333201450) (lf 15369281669)) (node (lf 44535120453641) (lf 918839885153534016) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 12751192096) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433739) (lf 819754097556504628) (lf 999880487445200916) (lf 1433739)) (node (lf 3288719403) (lf 8855256896282189807644) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 112158239801420) (lf 7449731143) (lf 7449731143)) (node (lf 17249067201) (lf 1103496269726875696) (lf 17249067201) (lf 17249067201))) (node (node (lf 810733704834072708) (lf 119860190339144) (lf 7305703369191469744150) (lf 810733704834072708)) (node (lf 1098979476296319124) (lf 8265006130714777223212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709622395033) (lf 16442884116) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162407) (lf 5534653800828964536328) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 1035951066443415563) (lf 999895880608120864) (lf 86321998758028)) (node (lf 175926223028256) (lf 918833285667848244) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848296484) (lf 134700106776596) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 7010501413119470108680) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205143286557491204) (lf 819740903148535836) (lf 882782497342226444) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 119856968663064) (lf 891817192172601406) (lf 15503646887)) (node (lf 14564270217) (lf 119859653312576) (lf 14564270217) (lf 14564270217)) (node (lf 141303419363537) (lf 1103489671851704356) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436088337) (lf 1008905281637974068) (lf 936849887495585812) (lf 5436088337)) (node (lf 12819226791) (lf 918820091528314908) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 125358956118100) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 13960151120) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 1008918475777507404) (lf 972885281718435862) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 119858310840364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001999) (lf 1103464381204840456) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260721) (lf 828743704423596040) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 126452897874022) (lf 118760409694240) (lf 12819095703)) (node (lf 15235326147) (lf 1008926175378800692) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 1103503964429336596) (lf 15503777959) (lf 15503777959)) (node (lf 3506533) (lf 828755799051681800) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p35786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1940b8417380ca05ca0b7c06502dd12160498484890f024c24340a5811a0292402c505094d0abe04882ae8913024c24441af811e06ba3f2c8230fc91e4641187908ff7208c3fd47c1905e1f023b7c82f0edd1d1641787448ddf206c377475d90361d72394c81b0e511fd6415939c8dd320ac37447b99056201a3d3c82b0f711e963d387a48f1b1e9c3c647778f4e1dda3a6c7a70e991cee3d3873a8fe71fd43f947df8fea1f7a3e3c7f50f8d1d2e3fa874a9007205c40247c5902e1f123dbc8170f6d1ff640b87fc8fdb20c4401479b8f36203a3f5c79b0fd91f563cd87d48eb71fac406475590161d52376c82d0dd91bde416875a802b1bdc00a46f38de60052378c6f100291bbe37780148ddb1bb400a46e98dd200520d5c0f700c606aa99cc0672671044e0f281128937026c24d40c3812a030a05fc095017d0d86352836086c71a941b1428180de0a02228c07108a105de036817682ff01b40bf408980d6022205ec095017902ee04a80ba81830254060417980da05e22f3c6a30bcd0d7e352835e86cb1a941b2435d8d4a0d7296fc09725bd070e04b81c288a701c4229445580e211529c2c19327094bfe35292fea5f7100497d423380de08ca9e6c6dd0d794f2e31e86bca707064c9e341aba70601e2089c08f0226071c0d553c98ba600d29e3c11702f701b40bd53c58f121dce40b8772a6cb03e49b2417d80da05f29bfc2e301fa0f6c189536383de1c649b182188e3307bc033836926fd034606884d30b4e1c64415874f0f960884186851488af01c422b53c388b2159a9e0c6530db61b5a3ccc7eb0f314efe0f993448f7f1e6c3df473d90561cf29bdc08d01ea0b1c02180a28ecf00549bd8766a77b04440c1816ea77700c421953b9812e07f49da427380ce09ca068c10109a6034238fc71f01a14ede2af85c2a76b042c27380ec8ebf1d7c05353b3863e03b2190c32101d94ec63d58702903320643d387a507c14ebe39f87aca75b0e541c053ab893a14fa99cc2e726714ea63d687bb905a1eea9d3c06301a21c64415870300fa00149cc432f865e03b29a9c0d126a605c29d2c36926894e8e01c80a68ed71c1c3b545138f96144a391c72301a14e86068871910561c0c03e539f80c6061c0b8539d8e3203429cdc33307d94e6699d8272a723018c9c853978e0e1df29cac187272703dc040c06301014e4601e8078a71f061c07b82e126894e36031934ca7170f6c18b535b8b4e145a9a2c06326b61fac3b38271001e00149a2535b80c61c2c399935aa713071410d479790161e5a3a0c72f0e814d2600a80d126921bb23b6c7eb0ed94e1e036820102f14e1608b93708ebf1d7c068471b8e3603429c1d36d04314e063838712a6ff04540b742ab81220aaa9b1c72f0ea50b5604a810505aa4d8a9bec8210f3d1bae37587d4a6f71fac37946ff8dfe1f7a9bcc5450b55208641188208e431c8406847d9905e1f629bbc52d0d154dd615083eca6e713d42cf46f582061bd240ac0d701ba20529b8c06d03fe0dd40bb476990561da29b7c20301d91d8e40d8762a6db1d4c383c81b0e0d4d960339364a6d7061c10c5369869e4cbe99786b0a6cf0a7416b5365807601e2388c82d0e214cde99b8314a6c7015405d475f8e3220ac38746f981ea0b1c18a46f5812a013405d46eb81a21be439140078ebe1d9c37586f50e061ecc003471d8e3a0342003c00700f91ebe40d87aea6c307fc036837502f94d7e3b387eb0f654d761fb855708954d6e03c800302dd4d6605183130ef71c44416877aa6af026c27180eca6ab4d4c0685351a6a20342397c81b0e5d4d4e397881b0e394d4638f930302dd1e0637a8780800f001c224472b90561caa9a7c065007a03dc0c3934d80f24cd606893350e051d0e4058742a6834d043af534b90561d7a39fc82d0e7d1eae41587aaa69320b438d53478e9e086a398c73110161d929a2c16f00f24d0e395934190561c0a393c82d0e4d4cfe37a8766a67b03fc10c533b8ece034437a8720a67308ac138533781a21de499ac82b0e31205602980ba8dfb1bf440a47938a124c3a380c7010f251bfe37f8826a667083c2d55331815e132a997c81f0f0b20bc3c253298d4a4ca237dc8210df61e7c1ee532d860a0f72995c4410ab14ca619d835ea64f1fcc37f87a307bd1e3e418878ea64b08441ef47878f0e0f7c37d879ea64714c434553218e8e1f6e41187da8e731bfc39c531f8fae1f8e41887e2a63b1d1c98dc8230f0d4c6619b832301d94c5e05781dca62b05a42ad47a98d1e1af220fc41f002a1ea441586e8a62718cc988c49309854c3e357930d8b52151641088230fe114ee29d80db0a894c2e00d803108594c2685682c724e108c6118822f07594c1e1e083a8a5d71004975479590561e52982c6df0d79113e038844ea607202c398530180e213ac22885f50bfa1a8297fc33d06b94bf607080e700694bee03884eb089d4be627a80eca5ef04742a552f5899e14523f3c82b0fcd4bce08b8158a5e3139c2a152ef8d4e184a976c2f70cd14bae04d84eb093516762db86bc8b331b9435e42658b3a03a42cc425384ca094c01a52e98d221af2973c6b10bb64b9640f87f9905e1fe2971c6410d794b8608e812703b51486290853501d94b7e09381c285f30c3433a423384660be414052dd861a0b2296dc5030a1233aa96cc44108c5) (ReplayFast.packedGroup 6 0x254c20c8980a98f106c20a8962a98b19c4a61c6fd104943ce17082e521e5530601c94bf89420292a5ec05902b952ee3008280835b07b408a81aca9734e6438954b7a702028a17dc09905f603b2a5ac6330c4d52ce05f863f086552c63768704a6a701949a9474183da1d02a57c22b055552b602e8034a9571b7436854a98b9e529e35586a0a94b0cac32080b105b108a616f822905820aaaa51c66d062d52860fc811f02fd10d62758434a6ab079c9aa8172a93f0aa41d3549da6361e7aa4dc3bb06860e9aa4cc0b903c15256a4a83eea92f13d49765495a82e170aa49c7f90bb552460a8835e82c309541ae415b82c2006c0ad548f881a1532a46c2fb07ad522e31786bca913041c2a0443588021142215c42b003e10d2a43c107017d521602b84b907f610b2a41c78d069d520619e83aca8ff1fe42ec547d883612b2a3dc7d90a9951e60468091133d51de19e8362a8e70e641b250b5817228160dd81de94031b8435e49fd8dc214cc2e149eb85720eb2197c32f1409277e4c2854e938f171c31245458a8a1aba4c2c7df104e1aba4b4c6e306660fba4a3c81f0d5d242e35193ca8f271b8c35e432f865e1e4c4f5432f92161b744ef90b5103e209c3f987c10ff20cbc4e3857d0db627f42d4946d09ee261498988cf881a176244ec5cb0b9200d23c9c90b0dbe251c36e89df216a207c3a29461113a209c3f9876f14020cbc2be86db13fa1ae404680910f2616a44b484f70a0a261421284cb0172233a85ac6af14010cbe19789c69acf153c09581e0865f242c36e89df0dbe251c35c88490116024c046832f0d36359c4c284930aee18ac31282fd0cca51cc3a39461113a06d407680af098e42d42958560a8e751745004d6792161b6c4fe8a010dba277c049808d0a0a51743e184aa865f242c36d89fd0dba277c36f8947012602342b985750926261428284ab0f921d34a308d66863b0c741975471837615d29bec65d01d9425e357937d07bd359e0dd889c919f233c4cfc30d0595242e48589df138e16344cf85770ae61a4434b86d50da207ec181890b13be21240458093011a024433280ed0d7a186484b81070b81267ea388985133e242c4ef858d28e61b4430b86211acd51d60a081d29acf02446b386bca8e7024c046868d14021abc40f87c1095a106c4f586310d7951c648589df0b1a38f4724c4930ae538f634893ce9adf0ae4313490b9216169404789c71ade251c35e8a0128ca518444e81bb1c7a39242b1945f8336076a6b7c90b138e517c04983c10d7a1b5434993070ade35baa37c2b9074d242e485862f13f9242e485946d0c662612a36c093011a51aa485c90b0c6227aa485c7c90eee02340488635119e0b341658237047e0c34485894728d30e5c97f545f9402517ca32d45d0e8d517ea2f8a0101260234a32894707821abc40f876f0f8218bc4fe9469119e19044c2946b8a0a12aaa34c08d01220b2ca33c30507d9519634c8697138e518444e9463837615d436683a8a8c3023c04681d184220742a2fc68d0d79517641086aea8b7019c3d987af267e516638e800b04e5515e04984db0fe9515698b80ed012a0772234c3f908d2113aa29c449276201f21dbc2e307b60edaa28c5cd0c49513e93b944d88ba49c2a25c0970b22163407680230385512632084c8a88f15b496f54458abe16f2a21c3db03d206aaa20c1f306d205baa00c631280150fe381807ca87b00f403e53c98baa4f22202c4e70b41100e20284030d4150ee9a082728e330da438c873104e150e61ff842ca86f11b422a54358546406aa19c65b0da150c61139391268209c2a17c33b06b950b69e282c8a857134c3fa54298c6618aaa13c6650da14d1e3959346a84b18bca11c6530c515086a0d83d6a83f03c401c807885d70bac38e541d8c721af2a0dc343075950661df80eca82f0bd410193b4a5f3080c97c541582b2058408d835ca82719a4a08c5cd0c55503e1f98446a81b1954076540b822e05faa04c21b014a1c443a8540787fe10c29fdc4f527f550162788456a5f30c0c97c540389e21152a00c5c70c551ca63948712a7ff18bc31553fda6da086a9fdc6cf27dd4fce27293f2a7f3139422753f7869e1e143ce83dca7eb1a1c34286bca7e70fe422753f18fea4d1a289c7f50a254fbe1818668a7db00bc13353eb829a093401a53e9838a057a9f3c6c70d794f9639f81ac8e8305c43a081aca7c70afc05f53dd84564f723b5c76b05554f86383807ca7bf13cc1fc8450a7bb1da415753db8d4a0e7a9ecc3f308914f5e31a82d6a7ab07fc08b8176a7a70fe42358430a7a31b3c2d053cf8c661af29dec6cf06060f5a9d1c5e508614e7e3838080a73b00149ccc70700f14e3e1fc8430a71718d416c535fa68601e21ffc3ff07fa1a829aec2bf01754d6e18186c507ad4d66170838781ea010c163883086ff0dfc34c8386a69f09dc980d35f0891034608080d0906302349ac475f811a1d7a417c0672731001e0348006905b079c9a7482b88024c02411c4d326b5206e171938a902f13649ae480f83ce4ef2406c1e7273d202e0f3938e900f02349d1407d80c601f203cc06300f101fe031807e80f7018c03d427180ce09c2053c08d014d0ab604882ac835b023c0d641b1811e06c2224c0690891028e04680a2888f01a4223444b80d2112a13ac06704e909de033827682e3)) (q (ReplayFast.packedGroup 6 0x1e4a18839d072a1c0c96b934b04e5578e036918d030e4832af0d5e10c1227fc22089b8a58b4afca9392c4abc3142c22c80e701aa01c49668f3b2b2557661cd815eab174c3c4ff5119a23201c46fa511d896a416288cc50b2231439e14e90e6a20701bc87882e101f2089c03690c901c6436cac581e710164e449d283670e06440c9a593bd04e617ac88e511988b21174ae595950ac24462ae5c027002e1a8c2188df0ab5f00e49a6529188b201b494881810ad2542e8b7818723d54a46285845901ce0354038806f00da01ac03095cf034a20cc94a916f24824a7c8f5845d03ce150c29e80f7251619ac33d84b1254e4a7417785eb2a15499624e807100de01b4030845d007e48f48b491e524ca0bbc07b81e700f21c0c382870b28ae1c443c09291062e12d410880a5214556b694993a388ba4a2242fc027002e4e8a285c50b00e2572cae792948e530734394450babb2116428595cb10be56b42b095aea33b1ad440e87e30ab141ce839919d03964202839c1cd038e41caad7c18108c2116407380e300e201bc0368027002e3cecad792bb230e495488885a1022210c4ad985e524564e44381872b28824f9c95955ad90be576423095cb08b201c40368567230e44440c2887110c21bfe35a86ff0a99217eae5885f00e2066c79e485fabb2572c284845901ce038c03885671e7656bcad685a110de217caefc6db0d7957760c391faabb7124c312535586d20bb49aa55d9ab96575e03580711b41575632080b90995572e284845b2b96281c35a881f0fb215344d04fe18c260a8414e85e920163f84ae8c2272af94de69bc86b4ab97572cae855d38336159aae8c06b08b6117c81b95cf88b21582ae6c3f70909572601380172b91572e013801708b257263068430aa1301bc0358ff900c24134ad282ef2a11571e150868aab8b2354489823f13e1570e3c2834eab830da49a84d7d80d635f27b0cf611ec6072c7d64f61839a071c7b055bf847e177aadec027002e18e4addc5e3085d1ca60528729028d56e617782e1204619f480355b7a50a4062a29c013000a514aad4c55129eb53d43ee510592aa0504443485f90ce56a4280863910bd3e0e0388f8308be11848824f8380e201ac7c2845b1f055666036806b2b3156d619e835ea50b117c2309284ab67009c00b85e3086156c631f86bcab5f01c4035904b08be4b3aad6c07100da117c8c395ab830e4812ad4c8670a1221baad3d3910e0609bc3fa55a580e201ac82685eb20794e5e9cb8314a5af038c038806d231a4b341b485eb256e4ef496b55a381ce038c2d055a1a2963f9c0c391beab3f01ac825559d81ce03542a192d4ab33430cacc8f7f00da01acacdc1831f35566603690c321ab01ac7e450c3a1aa061c0c490c2a1ab43540c2912eab2f061c8f6552581ce0354a92559581aa039cac9d3f50a8556460c2818721bd3e36036806b1f523f5c0c18f8cab1f06ec0ed558d8f0a0d42ac5c18703124322aaac3c107d9554eaa99554ab1301bc03683cd06860e22ac3c07100da01ac8b49019030e4792ac2c86d10ba1104431558380da01ac8b6901d030e47a2a93c0e701aa549aac0c06f00da0f0c1bf531faafe4c7c98a557f8276153a1dbc1e9076d4d0e9a18172aafb0b844174007800e09caabdc343075155e6113957785de09caabac449019e09ca3e7c51127c21f3aab9c04d02060222ab8c4f308a155be2e6862ca8671b6ca19556d897255ae1fd849aaad31aa436955678122023c802956587463ef2ab1c1f705e20ee2ab0c06503ea1c82204c4090d41557e10a9096aabb1f6c3cf555b8a5e1702aacd5592ab6287409d8b0eaab704d40a08a82aab3291c567813717e1555e036806b03415556428886102822152aa9d55310f604ec4465553826e04d44775551a8fe207aaa7c6a70da155363f0878d06a5552e1c79328a9f31aa41e194f8aa93105c2ec5511aa221e241a95547883251faaa2c1dd03b6014c05f554389261322aa0c5d9094e1f1c3ff553f8c8202e416c53bb80364eeaa9ec0570185504604d809928214a3e947902308ba4a62a9dc7fb1025520e2ed9483100154e63c28352a6374c6c1a75537812a026431f826105b554d612a8364a87750ec03e55338afa16b2a98c1370a9d54be1d886d2aa5b04ac2a7552b8a0619baa94c09b012e15daa93c67b0a8554963428542aa33026c04c9401012a00b400c86332a31548e2be86430dad508e3179422aa43106c2ec551f8c6e1af2a8ec41b0a99546e09d932eaa0b18e4a8255198992131c2938430aa2f1b8c2a1551582824cbe9978350aa2720a435755118ffa176aa87c5db0ffa1e22a86c13506a1542e26d95098c9a1d6c3905507847e4b9aa82c09b012a14b426355038136025c2c68576aa0305a409b855b263e153aa7fc54f29fb0d44a7dc78d0fc153e636f86d48be717cc35054f78c760b62a7ac7fd0bb1508e04d8099284553ce12a82daa9e30dbca77c6af0e0220a2a76c6a50d7953ae2a184c6a9d3025404b81dca9cf194c34554e580ae02faa71c09105be1c829d4d3a9091153860858540a9bf019c11386e8a9bb024c26c87f4a9b70bb40fb871ca9b303d407e8f62a9af089c12254d582a60d92a69c05329a3041416880bea99f4a2c230929ea99b13cc22a54cba8ba1e7a972c5df25ca1ac2a64c2fb01da025c1d654c7a98e) (ReplayFast.packedGroup 6 0x4634405836706d20f5c95b5591a4b616dc92b52b580e24a5486d92b500e20a74915558983e64e9295ad5890dba01c495a920505c2213c416558980e201b48c352b58dba1b94ac49591256a253aac8c07124094ad636e86e501ca038c038806d07b64ad41eb83671016461a95ad2b10b6e4ad2ac4c6dd0dc213f4505518f9afa1964038806b231e40f4960806b208a134414e8fe70b8601bc0358ff9044e01b47d380e501c6018437286dd05423f5480981e701fe0b8499d902d07ae0d9c1388763109e1c7299dc2e103ce01841b483db04e220ec99d52c180d6407a8c7cd7d2582035422c80e7231e14fa99bc2c7266d463e8c793f4a90f005ca43957b8c761af2960c6591afa567c8c786330b3910fe1708227058e1d7c053843f0e261d8c139518f80d636aa7f4c06f00d60b8416f8fe8a1ff197c3694da9804e005c35184309afb196422c90ff1afa16cc2dc806b1b5e039c06a90e900d636bc9e74d7da1fe35f422c806b1b5240847f0c19b0ac936a66be865921fe463c22c806b0b6a36a422d8fe10336365488490169fc301ac01380172af63f849609016aaf701bc0358027002e4b047f84fe180da01acaf495b31f3e3f340f380ff09a201acabd9001012218bc3188fe0aaf701ac31786310c363f840499032a7d3008c00b86a502b936a687f8da8a54306ecabd4975a98e25d420b8996a4471aa4ac4518fabae43fe32c8d7d1fca463c87f520f81ce035434284b30a7d463e22e8461081a116407380d500e201b48c785b30b724a5c8c492071e7e066c0c388610d7a4fd420c853f0c7a21a28c7c07100da008c00b95ad230a066c0ae815924060d6c0e280f7030e079c88d9228a1ff19646be8fe508b201c40138017231e16cc2da90ff0336483c21895b3243b1a8c35e4249804e005c22c84310bae03dc038806f00da008c22f9169247a079c42f921d007a089c9c887050e121bdc3aa824904360d349f450ff8cb23f946be918f0b6a16cc22c8071004e005c87f92c1241f4a1494450ff9afa19647f2918f0b6616d490790ff01ee1164038806d0046005c0ae81590d4a0d6c0e286bd2b66564422f917b2542488aac8c0f700da45f491292a183ce446a907c45900e2009c00b91fb245a10c4216819b241d48b68f4845f23c947ee8fd845f23f9463e22c8071004e005c8c7922d24024a84960c431241e10b2950c19b23d948b62dc9112a41f18f4af4518fa1fe01c40368023002e03dc8c792972312066c0f3815d02b20d6c0e2911b2459463e87f845908be463c2dc920ea4e70a84939520f81ce03549078f2f251b4fd435e92318c6614fa907c027002e10c4485842ca31f03dc0368023002e4b04950918f0336079c42f81592462071488dd3fd272143fe22c807100da009c00b90ff086210b4351863d0d7a16e42da9113030e462422f918ea227483c22f9206a1ff01c403690ff08be57748bd50ffa1fe45f40c391fca1ff16cc8c08187240143ce94485b325191966ae791131fca278c22c80e701c601c4037919d08be43fc88d89dd0d5e207c41287f90dfa43ccac885a10d4e180c32186590cde2782ac8c6092b3946760358daca23711044d850ff88ba117c22c80e701aa01bc95f924d258a43fc2a151139fca116407380d500e201ac88989932b9e40f495d846108324b3488b89d8a2273f94889884508b201c4036806b004e005c21895cf21b640f494a9187053a48ac30682a113c249dc27e82e1105a481288bc60d0a85444e7f289e3081a118c888c7b7104a1aba86dc07100de49526becfe51afa436c4f1919d1361436e6be807121b6443c8888f831be6444c22c910b8b6a4426ad986bca2073e0c22c95eca1b701c46be911321b616cc88850e9a7ea14fa86dcfe508b2039c06a85430c1227744f186af103a1f8c99589b09afb35f422e845f1fca1164874910321b6446a881d5cb2b2943fe2f5860913b9436e22f806d219243fc8818867030e436a881d0e7073a0a8488190faa1d311646be845d08be43a46fd806d00d616cc88490cb21ba06840c39585004e005c3038430a1d301b488d90cd2216437cac880f72bda1274258911709ae0fdc24287bd10be1c1c9c890e8abdb009c00b842cabd701ac0378f7b05c2562e1508f7ca23326142a850f3881a17842ec89d89fcb116403585a522323f942b08f8aa09b01b40358f7703ce039c06a854300de3dec0388f8500c21a24a938f7d1f1e43cc07e84df0bd64134225800d00224d4a826c7b10f5e4c0c38e800902e13f962d2911908b201c40358fe52032574c81e4fe5abd6562c2859119209a116407380d500d657b42a18fe4abdb01acaf68fe5853a3f92af6d5250d0e57a2af5d58b223211640358567203d562e285911908b2039c06a806f00d657ac80e8fed0a86549cac59022abd7066c826911900d60a747f352d78d6a21c2826c45901ce035488c92d70a861a2482695d3046e01bc03582a6abd3008c00b94ed02b9413607380d508b2446496b85432a4e142c037806b209a3fe4ac5c5eb0c12562aaf3c8a30422252a96bc50b1b514a4615090109b5301ac6d4511988b24a4488c95d30a164c3c96b55e5844e00f407b818700f21c141a886f70bb20922af1c2ed274957861509278a5af4a44285845901ce035403795e12b3a150c92b829d245e00f411382a124f203e417095e310e2))) (q (q (ReplayFast.packedGroup 6 0x1b749d2836707ae4ac27c3c1871ebb4ff403c4ef380ee118403a865908b23d74779807100da431c887920f233a443486c809309b20a7482c4f5d80ee1184004845901ce03540388f5d2b593bce7f2819b0cb2116407380d51de63d7634292309de71ae42be85c10acd398e16380a6908f211c20b8633107937ee318861280ef002403a80711e4501d6004806d08ba3bcc03a8f8722cd01d622f845d00123ca4779845d001201b403a90c5030e435a03acfe51eba16e46fd8ef300ee01d40c0845d00121964827845d0012398c779504f893a01bc036806122a244cc0f595e9097e419c14e82a1228a10fc8ae4f5d9de606049e18fe49de711740048ef30cb23f94004845d1eba01bc827819b21da0a84af990f4a09f1964004845d1eba3f862ab88629ebb01b470f4dfb88be1174004865908b2039c06a806d1eba37ec43195850aae45f4304853e9bf7116432c800908ba117c6fd8f5d27d2039c06a806d1fc243a48be4fe188ba0024731c1871cc53e1e0c391e29ebb116432c8fe50012117422f8dfb0302066c7ae4dfb80da43142ab8dfa9ebb117c22e80090cb2116407380d500e201bc03695ad22ce48ec29f95f30d12498a6fdc4dd01ce0354037806d00c2572c88390c521da14fc34381f50d12521c86b90f520ae061c0468002801311640138017001210b2008c2e10bd62124417400980123f9422c8fe100211436036806b03d607d47c8446780de01ac7fb80ff1f85004632c8011001214347c38557081a37ec23387b7104a1ad44dc4dfb80121964008850d1f0e155c0fa84dd05423d7482784bd1bf5413e037806120ba414c82a84b120b64144049818700053d7626e849d1f0e07d4150855700de018404680f11eba12c414e90bd21d6434c871904f030e4e44ad39342a17b03c401c808d00de018485e8187000601e48708705058e1c4405350bd80de0184868843f219d413e03090d321f2438c0c3881727624e427aecf5d21f53e1e24e806d219212f482790bb03d63e1c15090c09f0f01b40358f7701e200e403790bf00c210fc14e90bc9ebb03c401c806f21e2018421f90e68a1b196400884dd001201b4035845f1eee155c28685a71ef114360358f5d2bd601b47bb81f5093a018428686eb0202562a375c6eb0a29143628690e49ebb02340498f5d09723e1a872c06b2bd601b47bb81f500c2161c39140d18e76544a008c0090cb201c40089117221e01c422c90d901a2440a82cc82d21c90346038806d218e01ac7c28187233a07d407d8061093a034482c84b9221a5374381885f27224392068c07100da431c0358f85030e46740fa84d301f6018404680390ebe034487b529f844e09c28cec06f00e243bc17090f7854243da88bc00921fb3f9422c8fe080130024008c459004e005c21884bb1b523f9400882498b721af2008c0e701aa445a004c06b0cb21164037806d00c2092426e90fd203a45b491f81f50aae217c90f958323d200f407b80790e061eac3958173101a002400895a7089543f6124806b08be365a2c3c7eb0b0d092632c807121fa4a4c8f285a700d601c480c95870492479286dc2110b613f9632c857d00de01b4035950b233a4a7c86d934509ba404c8228fa71ff20404170855710820a74ab08fe7267e089c138836706d240b47f295f70b754d16038806b2079436e94f92c100e2436c2be806d259a49dc8c384d305c20a7491585bd240a169c422882ca583117c7a7519daa16196422c80e701aa01b4030919d258257d49a2845d2b7a56acaf8916322fe03e414e93f5229614fc89d803d093a12f40f5843f20d957c632c934508b2542c8ce95f508ba56ac2ab845908ba57c4a2695f3030e47faad5c06f00da455c92685572be14d16038806f24aa01c403691872a1601c493b919d00e256ac170919d01f219640fa95f50afa4d149d2836700e24acc2df95f781ca038c37286dd07ad57d622c80e701aa01c42a195f51e764fd2afac45901ce03542a1845d2b7a4fd2af9c4dd00c207d42ab8841000703e417087f526a61c0c0018078a583467403892c10cb157c66d484bb2bdf1af436e89baaa17196403582a1203e01c4960d29500da01ac8b78557034a542c431529f80e24b0494a919188be4a7a8c7cf3708c23c827f2c06d00d63f548228fa70b4e155c4d84d7d85424a2a32cd18f1fca19646be9190abcb08ac41755e1847e54428c8c45908ba56f48c892d10b8556f66d48f2aa5a31164946c0e701aa4a3295ad3f524613f9632c8d7d231e46442e1918f1afa01b403891870cb24ad4902818701ee4a547f295bd257600fc03c806d00e2461c90281e7030e03dc037925501ce039407180d500c2009c38187090eaa086c11081c507b20a8493b82e110160f6c1b392b307ae4ef42c6944b25a246c4a2b81c9258e42cc25a849aab7b35f40368071230e463c902806f24aa4a5427b840d053a118c91587b50ff21e14af244bb81ce035425d95bd0a7d577649a830d13415676503830d1295564607c807100de485c848803d29730b1ca5c8806a56b01c4967519180e2464493e929500e20a8493b527d88be484c2db95e1253d484e95282a124f94646370845901ce0354037806d00c203e495a845f08ba564495b92a525864b548c8829d0a7e48cc909849d097a00f40f3843f21714ade36e86e501ca038c03685b7241a) (ReplayFast.packedGroup 6 0x1d543ea822300da01c40379153004e005c42f842d0862451c24e85d7044e14541868246908b575c00480f700761164038806d108a46147c385a50ac24b32422d5d70012062407b803b0a163d7227dc2072bae03dc004803b00e201b427d850b05423f3c8b4450b8b4a142a3b5c1e7035513ee1fa807105424a4a103c3f52bae00240c480f701aa01c4037806d002e07140e681c7040e494c8c290b1235e079c05d82bf09f60b54168922924c24e4411382e70ed513ee0368071230a01bc9299275209a4d949d2870325621da41d194af24c1081e00481cd038a575c0c480f700e20354037806d00c2005c2308fe509f645a48a9906922f602f405d84b9057e0a848c1915f209a024c26793650e061c2c3fa8781040e0c4a27dc1c50012575c2308fe5039a01c406a806f002e13ec91e9091249202f405d82a10972130491a92510126133c4228f770746485c92282e310592116150936689f700240e295d708c23f940e680711b9a0fd4aeb806b001204ac03684fb05aa0a841b2819f2aa513ee27d904d01aa005c05e80bb0c82038c01181c303ce11840c480f700e212e42b7918f24da4af435e880b0b4e134c9d2836720624aa4afb884489f7413406a8017017a02ec32081e7031203dc0388459098636a435e904f2062134c27d84d5099e13f496492cb258e16d433c89e0a09f0244049925f07464e94957504d80e20b8417682e724d60e8c92e503183ce062407b803b00c24d327f2c1c7038a062407b807101aa01bc0368061002e41cc8d291a9224a46ac05e81e7097246b41508093099e469c7f1d36505c24cd27e7c1e71f0d3ee639e81ac9c83071c0d6484783ce03dc7c343f5908e079c036807103d6462471095d700120624035812b08b239042ce85b307ea068482e8f8983c22142720c06d00e2388422c9594908f211c7204f83a7024d92720c0e701aa11642a1807127ea158479d4847abae00240c480f70076211c9cc8752908f1694aeb8009031203dc10d83f580e20024aeb8e41039a01b4834811100de4244851818901ee00ec22c8f83097642ac85985b3209e483c14e8607215e01e4846884707ea537c3814f8380e2372c35e85b9216539060e381c5031201c422c80e301aa008c00b80bd097a39040e18f831e4242f495d4f8381aa005c05e84b500e23e0c3488f3b0b6615ca7c1c0d5002e02f425f84b5017604ac22c806d00d6167485e857303421a7caa9886106c6106413088689c8301c422c8e41217a46c2285c5a70a151c5e0e687169eef035400b82d301753dae048822b0dd91ca6020871781e6029232cc4590ac901d60e69408808b0104079872880131164038806b0cb23f9403a804500121c5c7b595d31f093dae22c806d00d6574c7bb8f790aae41340c085668e2f039c02280d508b200242a1807500d636549fa400980ea0024038806b0e2e406480b845b20391c5e00480750e2d1d86038806b1f9a3f4c22d8fce8e2f43f47c1458788b63fda0e4cf7108b63daa03bd00b08b64042022c07500123f9432c807100d601dc02281c91f9e01ac7e6806b0b0e0a847e345878b0e16e482984590d7a0b84035806d1f22143426e857d00c24174827920f29b217a47e8945b102d161e22d806b1fa50726022807521a9011603b85a500ea00247f2865908b201c403581eb0ec2365480c901709ba116c80e8587008a42f47b440458e2e039c06a806b00c2023407980450e4656e417682e70a7e40547ff849d014a07247b6c3a31f65161e0358071203201b47cd855709ba161a3b0c07700ea00247f2865908b201c403590531f123e143b0857d1eda16e49464f6d80d601c47b690310b8240ec35c86e50dc2129414e84cb0542261c49982dd201a0c34459476180d601c40368fa10afa42f42e0903b0dca134c07f829d05423f8c806822705c24cec81395f706ce0e3413890570ec2071439f81d7035a3ee285ec5b90d7a417635c80e701aa12fca43853e9f133f9432c857d00ea3e2435c85c120a6116407380d52569416e22c80e701aa14fc31b89749f1319647f2800900ea414c35e85b920b2155c7c4505980da01ac7cf905588b63e924bac45912e93e2603a8fe520a657ba7c1c06b1f063e22829c06b0046005c3528d7b03360572827c0e701aa1ae435d85c127ea14fc31e86129de7116407380d500da01ac0308d7f1f3e3d7c22d804501e63e949fa853f053a0a8424e8f93087e3e6203bc07500123f9422c807100de01ac7f98ff108b63fdc2dc806b00de363494640759fca116407380d500e201bc036807500ee1184779923d21de454c9298ea30336159c2dc91c9030e1af49fa853f053a0a8424e84bf2b2248d2779c0751fca01c4779904f20a616e482a8ef50d79415e011801702bd41562dc807120aa37cc35e5055833657a2829d04f00ea3f9422c905320aa01c4ae990d8a0ab01d422c80711dea5652829c0e7209e035422c85430cd614f403b803f00ea3f9432c807100c203dc0f590532b0e549c34480792532499438184e105de21143fa505383d603dc07380d50a7a01c403680612ba6431c0c3919d2a4e445427080790e0653743fa910d011a4472827c07708c201d47f286590afa1164038806d2526443c8c2819b03ea0a8493a904f0acd41461b4880aa09f0b8407c806d00e2461407280e3240617040c3880b0dca)) (q (ReplayFast.packedGroup 6 0x72c8e39077053a57b407891b3093a0a84a5c91c083971924150880d0d1219343248207001237040e580f101f241e20e5c4592bda12c424e81810222039c06a8d7d26ca1c0c395904f03963f8c844866b0b66150a0e5d3650e0a1c4401d81cb014d35f601d811100c241e46be829d236d3f8e01d811126ca0b84381870b0f020c540e59083053a024c1fb94df20e9072e08893650e061caca2087050e2200ec0308d7d014a0b0c0e5829d237646d41d191949b832034103845d001200ec32481810222018483f80f11afa0a748de480d8d12081c22e800903021934324845900c2370440695cf03ce03dc01d81810222009c00b85a50b6640c4803842d093a01d47f1904f0542427a803c1e70222401c3978753043607341509098a06303dc7ff935f200f413c9394fff9b5240c26e0c0f70d12081c22e800900760604326811108b201bc2b085b31b823f8c8278eaf2062493a7f1c0f726bd370632685b30b4a079c0048111040e01bc6e0908f249e07349a3904e9b8316940f3800908b201bc0138017085a127403a8dc08d13081c004864d0c921a24ae7480d83ce03dc088936505c21c0c383872b26962034220843d28b135f604682271afa4e4421c94b09afb089c04680f127221c0c395934b29be05c421d80cb04e51a262d2845908ba117c0c08689054235f27f0c98d088226727c3c8f5088224226bec03b01aa01bc013801723b649bc91b80f703ce10c442f85d724324e441138f870e0a07140e686f7213a4d74123468983020a7407c803b00f21c0c9a5872b022211640378d7d1b521a226bec45f08ba492c8fe922505c235f2344c11101f200ec03c87030e56413c22f845900de56cc3448fb324b11a26827845f28821a247d9c5b50d7935f64068227088209ca3dcc54b0d411a2603885c122264ae440583672bed1936004812b2aae19341038fb308be1a240379257001206147f092d50b86081c22f92b724f91a260048fb3030a04ac036806b0342218c0048fb3030a081c035812b00da0684419845d00de018421e8689249a35f48ff944d01ee079c7f14689840e193400481111f660614035812b00da06847f0868908b21174ade84bb0b391a2622c820708ba56f49618fe52062081c004803b0c9201bc92d90b925a6484c04683f726ca1c0ca6f829d246519363268fb300120614095806d00d60684438464d81ce035422c8fff0a8619ac0048fb3030a081c22f845d00de1a24803944d249a4b149b282e109be17ac38187b90c99401e22c80e701aa3ffcae485429fff081c7d9845f08ba4afc22c8027002e3ffc22085570d5e209c3f984310b52181c4ee4fff80123ecc0c2812b00da01ac0d088629f7f1fcc2d84fb38012081c095806d00d63ecc0d08fbf087a218a7dfcfb300d60024095806d034220cc7ea806f1ff2192410384591ffe0d9c1b4902d1f7e01ac004812b00da06847ea90450a16219cafb85c29f7f079c037806b1ff2044407380d500c20a8480982e101fa1c7c9a987550aae567c7df85432a4e19aca844fbf81ca038c06a806b0b4a088410d83d9038a071c1eb944b1f7d3ffe41981e700d60444030900726a203f47ff504d85421922803c06f00d63fe41708fff8542404a7eec7f30f453ece035800903063f527b6c6970d3e0e22324c00902565664324806b209a407410384d1001201b47cd811100de3fb409580e501c60354030819f1f9220cc0f380ff0a16219c7b6872f2882203c0b8901506ce10e42ab90211fba1c7c3aa822104360f640e281c707ae512c7d94fdd906601ac0368f9b022201bc7f6806105c209ac80386ef008e0a647ee4f6d80d601b47cd81e700de3fb403087530e3a086c17682e7038e40547b68ffea09b01ac3248d9508b2039c06a904d2b25415e3dd848482df0104046811103ce1c5c07987130e1e1cbc37787f504d605ba826c06b00da19247cd8207001204ac0cf8863203e155c2d99020a06312ec07380d5097a14f4500853e8c93192407b80f923aa192407b80f1040e117422c80e701aa40c4344853f20f612f48f1503180e2192407b922c8c93002401d80790c921c0c3958705001200ec103812b08b201bc036806b00c2067c4199057209a47ac8b792411fca203c0f38111253a135c1fb9030a0af01ac004812b00da067c41987030e561c14103845f007601bc03091e922da48fc40781e7022205c421c843d206340c4376504d80d60024095806d033e11646d487050e22081c22f803b01ce035425d82490a7a219c24e84bd20ae41342be930d25ad415e897871720c541360358009025601b40cf88330e061cac1038111209a47b4827c1f50aae05c2826c00902221c0c39587050076081c0378061101a203c0f384390aae10f43769243206309ac3fa46498e061cac103845f08ba0024036928b22ce044432490f323c6155c4064649840e1174037923b08be4a2438187b908b2039c06a807100d6150ca93866b0d124a3c93184df0bd60b943244fe5804e005c258842c9f9f0b1c11382e1070e3ddc1ec87130eba1d8ca6b8271069a0d9c1cf4f77858e028a7aec1f502dd399e17080f92b11211618683e089f707c40d843f583e6578a103c20700e2399a103c0092bae00ec22c807100de01b407b818907ea081c27d8845019a079c8a9918522be1184285936522f61c14384870d0dee) (q (ReplayFast.packedGroup 6 0x3240b893530e5e0b8c7f487531fde086c0e383a31f61032622c806b00de3f0c6d4818101ce038c2ab8ffb01920b8c1728fef1ffa1b3c88585a08193079c22c8da90222039407180d500de01ac0308017101a4d44110821b06ce0f641ed81c51fde02f41eb84c127cd005600482070c9219340e58077018e05bc3df845900ee009c00b864d097e10b424e8009040e19240e580c702de56cc2688da90302044403588490872155c00a80c901263ecc82040c981fe079c268811100d601840e487bb090a369200ac2070012044432681810c92072c03b80c702de134425f8459004e005c2168849087203fc0f385a5081a018406482e105de370439a8757101e086c1358015027e04f41cd88ee9b83081c07f849d0b4a13443ea85151afa2694338947b102135f6a6286ae909303fc0f385a500c221044dc81710e5e4d549a9875305c2088437dc6fb0d691efe22c8027002e10b424e84d1022201ac0308fd101260fdc42f8fc1008e089c00a87bf090912feae7864c887b0da41ee416f83021164037806b00c2009c00b843d097e3fdc7e9816f093a10b225fc43d08b20604af6849d05420104037806b097e3f0c7fa871709ae0fdc3b0c70f0e671e9c24244bf813a1164035806102de3f1c7e894d905c2135c1fb84bf03ea3f5c394c5b30ac112fe030816f00820274046811100d64d440e483690e223dac7e580a51f8a0e8c7b0416f8082023408881e701e605bc38b443d8302044422c806f00d6018421e8fff2bda3dbc7b18f65093a024c26b83f703ce0a847b380fd05c2415c0e4443d80d63f4c948845903ce01ac81f84d7012601bc7fb8da90302044403080fd05c24d441b3836920561584afb9108818f01dc22c8027002e10b482680c682df1c4c388872f039205c4067843902dd031e03b8459040e009c00b80c70862210422086071091031e03b84b9093a11647f281cb0c92081c004812b01c601ac01180c71fa63f1c7b184d1020210f40fa81ed1fae3eb42b781e1038510f6020806b00de3f0c17080610ebe0b1c6be40c780ee12e424e84591fca072c0c080090222081c071806f00d6018401181e7018e3dc47b28f6709a203fc28582e10b0e20342ab821b1eea07147b083b78ade070a063c1e7039606040048111040e01bc035806100820734079872900ea1c4428581c91fee0b848084077839619340048207209a01dc25f95cf03020edc39981110b4a16cc3b083f30092031c4ba86a320b60922063c1e700d6127425a843d018e137403a8f74887b01bc0358061087a3fac0b78f66887b079c088806f00d603f403a8f65087a3dd23b0c1e700de01ac7f8900b20720b8407e855709ba4d4a399c45900d6361490780e701aa0924ac944bf840e19340e58077076e4134324818100120444037806b00c212fc39984d707ee1d847f88fcd2016409417081e701fa57023b0c11100de01ac03080490ec23f0c7e594410e5a1bb41138d7d853a3f023b0c049022201bc03580610ec240247f594410e5a1bb4113829d1fb51d860f3804902221164037806b00c203f43b08fef07b60b8c406903104411d8607e81e7022201ac03082e10e3a4d443778369044e0a747ef473388b201bc03580611fa23fd4807902903ce03f417083db06d2203411093510b4a137ca939042897f081c32681cb00ee0edc826818100120444037806b00c212fc7e88ff52066403c0f383f3009203f417081c90e7e3dac80183a31c823eea2c3c1e701fa4d4a25fc2070c9a072c03b83b7209a0604004845901ce035425f85870a7a549426445878b724b4403586bb0d4636742648974897f135c088845900de01acae785b3217a36bc6c28d8d1b2610f60fa855701fa0b849a943b7876e024c22c80e701aa01ac21e84b5097e368c35e90bd0d0e150a21ec45901ce0354035853d107a42f441f84151b390ede049808d08b2039c06a806b1af23dbc9fa920f0492150a155c3a307d90726396843d0e3501de10381cb0b0e01ac826807705c219243b080fd03ce0604004811100c20724155850b044220341ce883a8557161c170876101fa060408882ab28820da43998799076d0aae035903500920fcc3b08587030240ac1ce81e7022201ac030883b101a088410c85a5200e35f48028f6b0e35072603581cb209a081c03b864d0ec20f6c0e484df09a2137426b90491b4e40ac823903f1afa16d430b86bc839301ac0e5904d040e01dc326876107b637040e4858705c203f40f381810012035403080171fc6116c2859025209e086c0e281c701763edc15f83a3200208ac155876d29c5413e0f3811100d601844068091011e40041d18fb69fc71d841ed858705c203f40f38181022211640358061206a40ac1f980491fc6203438d8f6b200a401c10d90318b4a1582803c06b038e55927f1c06b2acd370610381cb0b0e01ac826807705c21d8407e81e7030200240888061011a01040e6880d043608642d2850b07b640d481583f31afa1fd40b78725082a051a6bec06b01ce038c26f84dd20924f44823480d8ea61d3c39787f5087b10f40b8458780de01ac2c38ff08d13039406a839d0671072e32686490302081c004845908ba1a2440681cb1ffe35f415091d69afb01bc7ff91c71cc2044407380d526ca1c0c395904f240216ccac941cb901a081c22e8009007619240c0845900de) (ReplayFast.packedGroup 6 0x4faa418c0f51061032607980c89f0f105caa04f838202528a7bbc06729b53dd60fe944a8e330bb438c4f6b8c6a091a731c0431cc53d8e01e94d68e8304543a0482381fe208a40dc0fd1035205e0348816876f07f41db416f820a05ba38bc0410e2d3d8607c94d89ebf0c04a5d4ef384064ef2407c065101d201e0788806901b1b7c4064ca9867a0e9a4e3c631138d234e0a8954a909307f4a2342ab8c5e0aac31889ef109232a40468093012218d4469823f059a1dd43e384ad0836268a75fc05504cd1146304861108a1001e2f580069c8306ec2bb4dcf8376276e2ba869f075921ae27a82fd01d91f2627884688f874c741a8474d8a0a16a2155c8491952024c04680910c6a18c415588c51386264411f841b059a1f2425642ab90921f0c77986350e9a32a424e86b901260234048856f03763afc6e780c1020a0aaa3e4c7770f911d36654886b1ec218d43a689db0c62024c0468f5f095a39044fc841b135939062c68e41083626427afc7c90eee3d8ca3c8f5e8e9b51b43e4874d0eee5184a3c88789ec318d44358f6128f23bcc0dd88c49ec318c43b887fb1de606ec46289c3047e176a779c08f01260244722861b1c6d21ae65486350c623bcc3ba87c728da24fc4ed858d12a11f0e424886b19521ae4049808d0f863dac7b04ef3811a0244457896512851f0e31886351952023404889db28da1f0c3e488210eee3bca7b8c61b07593dae3e187c910421ddc04680910c6a18c4779cef305960b34186823f128521ae4248ca910d6276ca3687c90eee1ae431a86311ec60f0436b86d50c323d9e34c83a69ec7023404888db12ca27e2435c8490d7221ac2df4965847e0b32435cca91ec63dac3188093011a21ac4b28503082a3d9c255486b8abe27cca8d886a9edf18d431888cc9ed732a4049808d083612b47b3c7c30fb615327b1cca90d72024c04680910c6a18c445d8999047e0b343ba87c71ec312ac27b85c093b732a4049808d012218d431888c913b608fc16687750f8e12b420d89949ebf16344624ef38d62235a720ce4113b532a63188ca90c66260a720c58d138532a66e0863519513706048808d047e0b346d4d31b0ee132a631988b495ef0d0c1c0484995ee2124473862f121e18c448384170126023428184ab0f861fec2ec4af78c6623aa424c60f120e024c046863311d62bdc3e2884895ef20943578914909312b420d88f0901b0f0cab447cb8cea530c35a47bf81f2001a3acc1890076510a3abc33d07511cd60be940b034d1cce08380c08e1f0b049bf4007a8a6001a374c6dd0da9196602c815e8c9b2a6453c841b150919265ec8ca902822bda2efcd19083633c225dc039097516e62ef953b0ce105ce39881728a2b089c17682708a1b174401a450b8dc61a2a25fc5f92ae112ee07894b700f112de08f937088cf18cc2e984910c4910ee370957a84d707fc1eb422d845a0a02123c2b905ad081e36f83ea82df0b44063c057017501de047811503da4d2203ac0e701aa01c40358027002e183c30884330a82120200ad5510d6100462f595768013004400a820700121164036807508ba45fc035845f231a3ffc836812b034244ec0e681891f1101d6036806b1f4d0046036806b002a081c00880751f22116422e80c701ce0354ac9845f00da44e203ac01100da005432482070012116403780770076117422f8189018e01d424e816f2b2a455483582a10e2e3e0c8b0416f80ea116422e80c701ce0354ac9849d0312117c036806f02de455425c82a12316458426b83f726ca0726399870280eb11640c480f708be00ec03680e701aa01bc01380170a7a05bc8aa842f0bae1794150914922c2089c9c887050e221bdc03a824727c641aa03bc06b002a01b46c04075839a3dda008c015040e002422c801100ee1174063803b0b6616e42d2806d01ce035435e90bd097644cc8c0906701ee06240f58685275601d2063c06d1b52387203bc01100da01ac00a8649040e35fc12485b300da01ac7d4850d1f2201bc7ca8d7f08b212ec82e8ef2802301b403580150c92081c004845900de009c00b816f03923e947ca84d1018e0a847cc8101002201dc2f18fa3085e024c2608641053a3d7c7c982c7044e09aa008c06d002a01ac0e48fa508b21924103816f1b520a847cc806f1f2a0a747c9822700221af2135c8d510a609ac45f44398e261d74123401182021344035806d00de3e5437086dd0b6a3ea428680110bd2213cabe401180d601b40378f9501ce039433480111f5509ae220957d0d5e207441387e30e72063c0f5855a818f11642d2806d00d6009c00b8f91086210b442f85d7093a3e4c06382a11f31031e035806d00de3e5411380470302134417084392696031c135443980d601b40378f95044e011c07f80d5002e1c3c3a787590f961c5c12385151ebe0afc18680bb038a088a135c061269609cc2f484411fc22104374839b02663e1a0e5c4d72b99072600a806d040e117c713416f80da416422e845f22f904fe3ec87ef0b6104f67df88268193010403a40c7887609ca03bc027002e12dcadd40158c9a196400482070c9a19240e580c700ee05bc00a809d09ee11640138017085a56cc2634015840e0024324864d039601dc063816f09a213dc037806b002a119c7e18ff51eca142c04980c905423faa064c06b00de3f0c0f381810222))))) (q (q (q (ReplayFast.packedGroup 6 0x538e05c84c6a9c34a0c93383db23d5446e07f911aa9b7046c08e86a0a9b31404a6c5371815a07727edc5490ae9276e2e386350572189c9b88fdb0376276c1d583030d9e080ca104fdba99e3f6a64cc50924523262a6cc415257d533e31a82b90172096416d54c58d961a829b8c5c70c6a0ae4313862b01361a8ca2994c51fb61a8ca2982b90b8e18d4315862709de45f405c953f26e20b6c98292ed0c0a17942a184ca9fb70ae42e386350c56189c2778fdb093550661de9418a98b45f40dd89db07564c14ad192f8a98706cc1d554538c6a16628bec0ad06560b628bdc017004e01ac038843309013e7e0149452989745f47cf845f22f5294e6258c2502d2294aa5dc39f1e0552e6a5081daa96f002445854af837615e2a53c0d901ae0f5aa51cba9047e3072a4ec4c3017d523611b82a6a90f0fe42294969872e25a2a3fc2f507ad51e69d2835ca8b3103400a53eb88364faa4fec55f13f9514e00c815d24b151365d5823f183d16e620c85b8a6134c24913544b8ede0b32a23c7d92a594cee99d82cea81315f42e053fd8bd60daa9f6c3d103660ea29f5c419193d4fa61e7865d0da54f8e29393b6a4770f3c91d83a6a7a314bc28e80eca78705a470b53bf8ff255229dec0bf03b914362e7850c8ba3174401a53b183760ea28a2c3910dc645129d5c21502d244ba9d2c24d04b600d29ccc39d12d14dc6371941ca6cf15f432186d8a6cb08dc2ed535f8db650729aec4170029326e20d841919354d563ec854ea6a702d40f0535182760d429a3c05927d94d163ce8844a6870c349fb533b8eee200299ad4931021206640c86748e6f1e1439b41938326076a996c595091615da839c4ed0b35248628d907286e7019c1b98920971b05a45c653218a06129a98ec1db03ba4c6e029815ca61b1bf417c453d81d214f296bd4e1021603ac19c52d58c0e31aa969c0e90a81204ea2e88130cdd4b461cd9490a44b141491252cb861a2dfa964c05703bd4b1e1d6948d0751444e09d91128b9700cc2e552c581b61682961c4150a994af627b857d0b514ae619883eca56f0e740d352b5842a0f82957c4150a02153425387c50fb94a7600e80330859171635185c5294d4a4618686faa51f108c2f3528d812a026c06980e129d549f6004885c8043025c01092608b9700bc2a585caa4e749741d3526fa2de490480f926722024a0c1768369030a03e49df526d88f60692935c17906fd49969fa84c2a4c713b42d0526187520eac04c925ca4bf025c04c83aaa4bb0d241a58034a4b3025c04a81dea1ab4354919525787820faa928d59d11a9493e28482f8a48b0c341ee523b85fa1b4a91bc6b90da548d61d3861f0d4148ce36f83c10da948c635186372bbd172e35183490b961a82914c5050a0232e2912c50116d944263559108a4330504a8847878f0e0d3a90bc141207d484e1d886d6a41f0d0c1e683a8a4030d0c1e683a6a3fb05041a851db8a0a1f2a8ebc6430ce1475618691aca38f141405084aaa37b0c3433851818a124b627dfcfbf0dbe46028ddc053017546de10885aaa36b083c0e751b182d2417a2e8c6ab0ba21a828d7c21526f146b61089010a3571a741d351a9826a1f0c0e951a7814207428d2c34307920e9a8cec0fd2ba1465618286faa31f0f5c1d3518b86860eba8c4c05d086143ce20d947e971f09fc8794b5796ae2e3c0b48a36a30704dc527518187823d9a8aec44122b9457e0df83d10aea1a5c36a515da2ba1aba3f6c7ed1039457641288030bd945461d8932ca28b0ccc1f4512584220f8288ec6ab0709445e2b886a0a1ef06ec87b51158c222f72889d4fd2afd443e199850aa21b14b42e04321866a0c82885c211041a2912884c27f2759441e11f9482a207015406150fd847e0d3a204c407081143ee11f841b20820d5287cc0a1095943de9748574a1eb0d0c1dd83a8a1e71aac57b50f18256277a876c6970ae943ae02a80bca1d30ca416b50e7820e02f2872c237069d438e27184ef0d1543862a481c10ae93e1e2808f86a1af106c7d950d58d324c1a820d0410f15433e20d8014a1930f3435486d4a18b106cad450bd84b20b5a7edc3fb1fb53d9e7b386d4a1730d0c1e583a6a15f0e9c0fd81c2a15702dc16c509f8282074c84ed3210a9d426623d95d4a123180c309508f84220834548508da06a1aba7e6cfcd15d1422607483d6a0ff0e441bf443f81ea10fa83dc00912d924c600489309fbb3f741f050798062007c0ae507582560d42839c52b01d9359e35a881f0fb2359a833c4f70cdd418e3538602a0bb0e0c82dc1f9023e070a82cd4fb0a9d413e11b840d0bcd413611b93689f7f0f047df50498a4e16ea823c141208708440ea50418fbe154a81fd54d0a9d40e60a0813b144540d6a9c881ea06305048185033828204ec50a503184220d44a4e83e0a0531f0c0ea5011a9960f82807d4cf203d1cd639a81a4a0170cac16e4fbf8dbe3efa804c4190a99401e19282dc827f0504108813f0a9d401621285e6a007109c2655001828253fa7ffd55d0a9d3fa610890969fcb10a413185e69fc727b4004860f12d53f8659b81411a353f6e12c85e69fa700244724fd188324b927e6c20f14b93f1e00489549f8b08440e74a13842a284a7dfc6210dad3eee0a0821121b93ede1088c929f6705047d4d4fd0aa93e8e19382dc8f9f03ec3e74f8984b6) (ReplayFast.packedGroup 6 0x1f04030826f04da4d2404680931086212ca3593131079408643385871fae213c35788270fe646dc997881f0f0a0d3c023881d0f1e209437e81810d32018441f888d0b56082c10b902106da0dbc137816b028e1c9430887f51342191427f866ea0430ec41d481bb131d3f5e2c3884f10ce1f8449a883b11c224c435788270fe620743f1881f0fb21fe40c080610a9e4de42a681330b5205040a1855b0ab2079c1f980ff0432183c3a989410dde26f611e85da8b0f219c42787e1137a1abc41487a5104e1fcc40e878f0012060434c884111ea24ec4ab8925236e223c99789bb0d4e26d44c685ab026616a47eb94f106da0f74137858709fe18444db4fd787620ea40dd89ae9b0345c4acb9020909f1f8442789bd073e3604acc88629b03213c095932f11e926f635489ba909f1f84071886701ce01c4037806d00d626f435586a91406253c2d08919109e21d410a8009227a47449038fd720220594221818501f250fc84649bd937a1f84071886701ce0e7c6c0894f0b4221d410a91ec9b03219c3f086af104e1fcc6c0885510b646dc9b6c85126034cbc8d7c12b2b1d36061cf86990046005cacc81571e0e1b349d849e789be089c98049bd8fc2038c43380e70b3626f4354839f1e0d26f64a791af10e91f866c089d501ce038c6c085a1137a279c3f04d818d1a1b7c35e86df26da1b343f089bd0d5e038c073859b27c2207c1f683eb0f0a18d431786891b014f8634c8697295e15bc983536d8dbe1a341e08f670dae4c7e30c86bca4871a5c7df8572906b51c441a50efa8e221fa865c39d24ad3606aa9835093cf1a5ca3888a7265e05044d549e3a8e2229a4f0c60f136526f647a8867137a24643f08fd30d5e207c412881d0dfa1e3c4f089e30d520dc446e49e38fc615743c787f908b215fc35488dd0d4e242441b85eb0c1e1844482890d0bb2176c338866f009604049f049e18d522374038855702d221541ce8ef6937b1f8447a89190d522374357881d0fc6207c3ec806d00d64c5442a89bd11dd1f864898a0d0d5224b44f389e10fc21b341ce820693c32834354892d13ce06044dc89a507b201c4037806d13c649548a9856102da11644f0923c93cf26e44d2806d0046005c438815d0ac605a409d90ca93c701c41ce89e30a9e1f5c3f1855d06d20f0493f49e380da01ac095819e93c301c4035806f1fe6066c87791c90282050c4eec0f7043227669b6807a8fc326e43f089cd141a1a9c4ff86970aae11044b689b10ac62764037806d1c19276635389ff00da17ac1ce82070d9638c24d8ce4900e91f864dc8a0d0d5224b44d2931f13b21f843c6835110e201b403589b093b34c7c438806d00d626f62a789b182560e740cf4993881a13dc240497f87821b5a4b0c60b0d5924a600a890491ff0e740d248679362219cae489dc918f01c4037923d0aae490a449c69d0d2a0e12433c8671252488c4f348679b02278c0b4886713c20e6c00486b111fe258440f860f0f0a27641a8801521fa231c20689930282106c449897f0172550c4de49e1a9de01bc03582a7060a278c038806f00d600243588961103e2094308860f0ff21bf44f089d90bb619c400a86750c8a012c4c9841b0f9e3fb42f59018a9df278c11b80090d62258440f860f0ff2176c4ec4d81801253bc4f186af103e209440e87f90dfa1f8c4c9855d0ab613746c089610c22182c30789e113ba27642f585db0bb219bc01e95bc9b0301b40358d80a87f00f4a6f943ea7c30dbc3f1806d00d6156c7bb93e11b015726004860b12c1570601e881d00fa1f8c38187e70ab613742c254ef80de01b4a77914eab7b106c3e754efab7a278c1ca892929de0dc2adec06d00de158c8ab55bba96201f2adcc07100d6155c0c38f84ab671b6cab44d6f8ece0ae48d547678c6a35ba28ac2270ece14527c1c2e51f051d960c18764a4af1b7c92b53e98db64fa2ad6c6e50b813f963208fe49cc703d473155438c66550a7e7c0f11f9d569e03395a6887f01a421f53dd85ce4f72980c5eb260200423b2c1e702e100163b2870900f20014139431b86560c6c07655938dba564aad5c05b26160562ad4c5651e0102260278088ab471c8c3cd864eab3f1b742df559b80b610b2acac34106bd4df62c985c08e7f1cfc0d6465b826a4cba1e3c65b26f90f161e383c501d9564e2c685c0ab23440480f818522dd402e056900aa6b3499c91090a926b24902ac5c09501361322ac4c097013615e2142c383050a0e22a10c3770d41008604b809901ba037ca1080208207040c05f55878312060c7cc55858e7e1c12ac1c57d0b7d55de0f081dd023252f2ab3c05b02b9559601a81b724c1558619d94a8aa83195caa0868aa187195c3134f7fa1863f24acd8f7e9a57110469552d989ee4b62aabc09701320eb286ec09b21b9553610183a89fb706e47ed554b8b4215daaa0c2f305ee189a29ec0d70a7954e60fc8178aa4f07e40bbc11f02ed43761fd80349f1744ec86e8f8b030e432a0b8c11102e144eea938fa7031244eaa93c183030a3f52203c407093549ae469926aaa4b12644e3522da45a3f22a85c1b50ae9542635583450d41446e0f585a72235456e8a5915b0582458aa7ec1230d4153ee0a68034868f0cfc1a08034868b0d141a38034a01b40342ab8f988007019c0015269a48640849349171101647b2a75c5010b61)) (q (ReplayFast.packedGroup 6 0x40be809818722c527760f3818713b940860f491229efb0bb43fa4c8987ee135c2244b2b81ae03a429f4aef890615ca54bc20102f9213642695871ef9298e02180a4905f047ca9c44eb89d6100422b400da8b611240068013105d288e5118c8914c6083c5774a2394462cac1068a96944708541088a22907318c441c437180ca019c1b8500d892615e27ebc58d0ae93e3609d958c9ca703e49cb807c93c7017413349d5a9b605724e6c347006a052c1af49bd89da126a4d8c6a52ac124ae28184170cde54ec2ec4909a1c6195431248f98a624dba470c3251ed5229e24c857291370e4c1f3438b87164ca2443c38b285d0cb619686e307d9220e25a94888f7f0b843df486f80c64e82223c4d707ee111a428c4b50e6602f402a8f6a909b06240c390c09097477c8ec85572259210e1508f6a9073171c31348358ca6189a3dac60f13e1029e3ec87b48093012447a89b9265e012447a886302762632024c8350ac60d9c004832f009201b4053907b10ba1acc0b4881d22de53c43f1839f07621b7c42140a790962134433883502d221c441c856306ce039c071839f10b647ac05392a504224db42cd484d906a212c0b488390ac60cbc03783c1109a213e920836925052136438829d0c1e0a844348f6b2a0e214a425c563106a0d9c004832f00e201bc036806b1c52461c7d3915722de0e7c1ec86df053a0a848a59163007a089c17080f900fa1c0c385934b0f0200441899193263e456a41cc563106a0d9c197804900da21540b4916f12260e7c359881d0fc620e2421c6d50afa156a41cc839246520f607c807c907315f498a4835865e219c41c8563106a488c1cf891f042a47aa41cc32f1072237442c892d0d66207c3ec957f124520e61c89580906f488c48f4835a4462162197c32f12311fde308886e865f0cbc50687f7106a21d40cd89ab0d5e207c3ec854f0282229cac789d4906b06042b147f780da01ac997812b2b32067c43a47e18b9a1d9a2c3c06d1f1a161c86f81872199161e0c2818922790cbe197806d00d624640d08875141a1abc40f87d92afe26aa197c12b1356153c3ef88270d5e2832137c1bb04db1a7c1d440498fc20124136826f065e219c4a586a9125a01bc2c387f72bcd202e34c869728c51fde34c869728c62732396c1bb28bd161e2d587f10fee1f943d2855b07be0da4729432f80922832137c049137109b602489b90fc201244a5886700da2834354892d04da21c41cf93aa84db012450686a912261f8483d86a713fe27342be869704de0cbc2ab844313620604433806f00da066c4d28e0d20f61164496884d00da01ac030826d0b0e3e4485d8133028652c403f4587a8e2579a197c7e10092244c34b88670046005c4d2947102be01c4af388a302824362137c867139a15f4038826f28e2579c8f2426f80da155c70b40a780e201b494a855722dd01263f080a711c201242be8697127a4cbc49a814128e2220a053c26f0092219c05380090b0e21944ea86a7065e1abc41487a5104e1fcc40e878f103e1e14038806d00d601844d78927138a256c42185810afe0d3c997812b0e4a068440585a7042e20dc1ed83b30fea1c0c040872c9017210c004806b00c20f7c1f085b1076604043fa87030102361a392c06d00d6067a2c3c26f065e219c05386af10521e943f0806f00d6060410a83e1060a0e7cacc812b291a4232197c6a913a909be43380490afa1a5c19782110b0e012434b857d065e219c10a821104de51c4428426f90ce01242bf80a70d2e15f419781eb042a085c1088725265e04ac357881f0f0a0d3c02385a70e8a09bc40e878f001201c4036806b00c2067c0d08835114e221c353889b101620de038806b06da53c4ad3855708f640ea41ac6970afa51c2405c3db07661fd4381807d0e5b0a8480647258d2e15f487786970d52278a197c049065e029a2c3d471111d0cbe43386af10521e941ef83e105c607dc34b857d103e1d1413788270fe6002403580610b62134c08087f50e064da4997804700fa361a137d4611069029e024857d10ce1a5c030883704de3f4c46e84590d66207c41388290e8a1fcc3d2891911ea16042bf88f9065e0ec41d9947110f608442d8901102021c6c38890ed035207447e280410b0e12742898845014d161e474850527822432197d471264a21ea137c6a91231012642787e101ce038c02486a90b42253c1b386af10521e94037806d00d609bc1ef83dd060a49a41bb9247205e202c8bc426f80de01b41d8839506fd012602486a70012182c4b84049909e01b403580491fa64cbc0958561034105ae08083e08093219c35788270fe63f5c2c3881d0fc62094401881f0fb2213c197890911de237441b91b7030201842a785ab0a9a156c2ac820b042e01240b58445028a1844392890d0fea191c13785ee865f161c43386af104e1fcc40e87e3103e1f643c2800900c24cbc396832f133a0d3c2a68133028616a42ac83f309a2112430787ad13d208f4376472d90ce161c35788270fe64cbc40e87e3103e1f643fc8061107a20e449185ab0a9a04cc0a1855b0ab20fcc407872d0c1e1bb44de892a907b219c2c38fd7109e1abc41387f3265e04ac40e87e30f1e207c3ec878500de01b4035834f008e40842d5854d026616a42ac820b042e10341f984f7088a067c1508611107a0db41ed8e98907b) (q (ReplayFast.packedGroup 6 0x58bab45c6a9241e0d0c1e6905cad13190c6be568783025992824c55f209156c635195b0ad0b26149615683883653d4a8e562d826e277a886c6e12219087e07e821ea59b58b496650bd8c7e0c9485e5671ace208cc1d355bd80ba56f41335681885610c402b84c6a2cb459480a55af811a018c07895aea69f137c2f5934eacff0e3c4e68153265159f624986b90c5618a434d86c30ae5456e2cb85770ae607ec34b86d8870b15dc2b986970d361b641d1862c87031aa41c0915b070959ee2b185330ac959e6029954285fb18ac31282fd0cd159de37294ecaceb016c218473782d21cdab39c2bd046959c617f8280ac1b18c4b06514b8dbe452ab37c6430cda54cc36c55c3847e570ab36d6230d364032b35c06500c6063a9ffd3c927fd4d66a709358843f087c40d566986620fbab33c2030d9e077427a81bb0b451dae0c38f728d03061c3b546778d0219dc35e5621826a04ec57242d38b8e588c31e960d2a8601541699620accb016c83c843097b3100c227401d803a00bc0ac4bcf97b22f3c20d8bd08a1b05540a6850cacc7016ca0354bd86b652f2b30c6a70da9597e17684f2acbb077402981daacb7016402a81de9363018c170934c8ba30cec4d885d0acb304640e150e780a6439a39bc13503161cdc1a856578806114ab2ac5490a8e094ab29c6e12915326664c922919c555b631582db09de55b2b28c62f0c6a0ce2b27c1bb2b1e534c0ee550b8b1e542aaedc6332bb559362ea9622a6774cec2ed564b8c6a0ae416d56498a0a19bab23c639140159160aa9476ac8719443f0540d8cae5032b20c34706c558fe443805907150d8619d838f02a60d82b1ec20d212d58ee35a818b0e72209ab1cc25521bd58deb1b813702762b42b1bcb11026a2fcab1ad633161604d45f65633826e04ec56556318a4e132a839c1fd20e558be37283eaac5b57e4230903ca44b17342e3861296cf48945b342e78c76190429f401385ce004ab15d03b23d558a631f85e6ac4f190c41c54b9a972067a931d471295e438c93156258c6a0ae43155623892650a2b10c0bb020e4c4ab0fc6b909861324b07c1070175538e32094e2a19b1a7434a83808e6303f4b07468386d2203c39890cc85ef0bdc3418338a85703fca15561d8cd213bc315561b812a02d4ab25619891a585e3199450a9cb12e4a725615807e1184af256138bf253329ecc7af27b108a601e807d0e061da4114561188be57929a0c275007a4d02b07c2e50e394f66268845b27b158362e385e6abff0fe4aff543b83d65372110c3db04414e9ea1d93a684e30da4138560b8da21a54312560989aa0bc438e560789be17ac22446018bd219a2279c0fb10dd115e30084f308ad58160ff817ea9fb0484a7e5341a68201f2b01c1e905c61fd2b00c09105d21c72a56c3ff2959003e0078270abcb03ec03e401381225792008c5eb09be1ebc3b1844900260042a1dc001001650ea10fc3db03d2087a2f9c5f70be557fe23584beabfb1aa436d83cd2bf7194c36955f9abf240dc22f92beabf3116c22e90448fdb0d74994805902b117c635887ed0be157de7448e7f094a36f29b5c0f726d557d66378aed02822f2aaf8d039151157beaf795f1156204ec55355f1826a04dc5a055ef945628440a08a24abd7065c6ca55e98b2250ca9cdd39b1e99578e02e8432abbf014c0af52a580ae1a8c95255d780b6057a952c3fb2549561eac382daaba7089c38c55cf8336365291ac0572469572e0df8756a3070eb40fd83a6a07340e48c18ad4ab9308dc7b541098b3e552c076408982120222adec0330861569e04d809927fd565e28285b0ab1b026c04c8097075e1a7c2bc54f3812a0264a795587803200ac1948266aa97038406e809b012e552a014c0950052006404b81dd02bd560631a9410aaff00b4227556f81360264ab744af814212baa7bc095013253daa40d4130c5145968f0818722c9506e31e928d084a562a9d7c099012e506a8c5c099012e0f348c548178132025ca4044fb902e4ebc27d556185a20bd41d681fb01d9553601a81c124c154ee245858b0ae554e62e3803105720d2c3b39401075a13bc0e0849aaa5f026404d9400a9df0ae4a46cf6b05b6041405e548984aa0b5aa31c12f06a1516e351868f0d1a184c1478602a85f13bc9f75381a702201a9f0c45f1d054eae2468624a7431a8c13f8612a737117c79d539781f603e476f538f844e0d3a13ac22704e94dbe0dd90f4896b12d408384e30a7d4db615c949aa6930bbc1708eea994f089c170827295eb329c0a08af4a62b0a746ca52a5897210ca861c68f0d76430a941c14115f549a63499556a48f2ca40a08d0ca46b1a8c9c752078d6e4e6a8f6ca4d047e2a6a8efcb1302762b4a8ecc10503c1464e355838890930e944249234a2f3197c3135171879a0d0c907882f0711456e1ea8178a2970f041f4513d879a2e3a896c30d0ce20f74321952e856b0ad41d6512381f24e4288bc053018543be11b92e6a1db124c72050e383fa55320f8c1ed03ca07c489e4387875a0d5c1a5815c82070f6c1718386809b013408143b7a22e0eb2092c63505720eac1d3869d024a0edc31550df871a50ba866c2ed04ed001e26f8006a18307a407f87229337139422a48bd8dbe0f1436a477f91e622f411f899a8873010c16384391cc5087e10f87550efd40ee80f818722dd) (ReplayFast.packedGroup 6 0x24ec42d806d00d601ec438806110b3157c0d2406180f60184489893b10e2216443380bd00f60184489893b10e22194036806b2bce067c1ef812b1ffd219635283b1141a56d43ab8ca9025605440d488a310ca219c84e8fc490cb039406a86dd279a3dd430cc6190dad218e43a858d10c921660a895b4906724ec05e807100de01b4035912f23ca470c7e495f32021050e0a8819e80f7018449d806d00d61abc40f87d90a9e04ac0cf95b510a9018649d885b017a01b403594ff025601840cf807a819b0b4419c407b869a0122030c143028204ac22c806f00da16944a0855f10e2218c35788290f4a01842be8859129601ec463914e80f701ec3848755106601c40368949019a137410d9169128a0f7a4a5c0f701f240424a4c07b0e121c1c3aa8f7707be07ac10d485980e201b40358f9b0aae4062030c6af10521e9440e87e30b4a01ac2ac855b00c20f7c1ee81e701fa086c3a9870700f6365a030c8330b4a01bc036806b00c20ec40f9894506fe3fb446388590b660ecc8e1923f01ee13449f849418b4a1164b69894110e12516037806d07620da41bf8858928301b403586af22de407c41487a51282079c07b89d904352506037806d00d640441ef8305076249ba49dc93b127b0604036806b0046005c0ae8f7e909f213c8b7493b90b624ec4d589410afa0604036806b2c5624f42b1494180da01acb1581811b02158c2c6898e927724ec357881f0fb254b4acc493d8dba11ec2e0493bab3226e40c0802325fe0d64037893b125a0e04506493b80da4f0a49ac369212d216e83d885b126743c47e349318aca58aa42dc06d00d6067c7bf927c906f531c4ba895486d713dc3e540bd9292253c1b580bd127a1634499436b929620dc05e893100e201ac358881f103a1f643c7860b0c1e25144a08015081a120427b8813261e0dac4334837929624ec05e894f12621abc40e87e3126a219c2af885b0ab605a441b4935817a169449e893390ce252c35888270fe61d34499881f0fb224d42a6930f2093103448fc4f7262502f64a58931017a5b6a456c07100de16062e6865f20c502f62be894f12621ac440f881d0fb21e3c3f190670c8602f443386dd0da21b5c49d86a90762247c1b5855f10b605a49fe855c86d7253c32186dd0da21aa448f86d7076224ec038806d0b02216c0b4836b0bd6461a2c0c94f0dba1b4436b86971262039c0139049126624d4a8e89411072271c1d18fd7093502f6833864709c2190c358881f0fb215f489d81811276160449e80bd1077576c34d8e48817b1ac441387f3103e1f044a7883b01aa018400b89332b2e14143e580fd060a1fd43a78219038a02f41c296c50906471c456513b8b4a216c036806b126a158c89d854ea0cf1ac441286fd103e1f642be906710ce24d44a786dd2dba24cca8e89412dbf1a8c31893ccadbb24c429385c0a0cf5924499893d126a1534206906726255b6e3058944929325243088930adb31a7c8d196d7857a0eb2964c05b25915b5631a82b913d60eac349869d0686080c35e935b0ecd5b4e035806d034542461449090ada3084c80880f903215b3e018802308c63e2486f56cd8d6e0fba2d1c5a30b355b2e35091a38a92151c01a41f18c8258c20b1c16303ce07c40fa91a28b47168c36e86d2ad930e641f356c789aa19b428b53d38b8e4f4c17e55858cb2575c2f3527bac4a13bc3b352758b8e58a2627c5390d152be66278af9042232fa089c1132b0a01e28cdc0810e061cf40d85131a4f6155c93a511f8c6a175415b8626a04340840f681e703e6466a810d02103ca07bc8985021a042447ab62c2b927155b0e0c295ae825307042a4812882e707cc1b4817304e121ae04c886aa69b03e403182e509be4d32b60c0f1000d5afe06b80e90a854af698992bd1c915af61e083a6ad77021c30956b9ac6e287c0a08a4aad6f49749635421868a5082b5ac0e1092e15dc2bc92f90d3618b203cc03b01ee062403c56b381220b7c38e56b18216150aaaac6df2aa95abe15c883888c70e3499440c7898e031c26140a78a9a029c231562984b258a2b56c4f72b255aae354858d0dd15aa628286748ef7398c3bd86f8ad4f1b543f9857d236d5a9632f9450ad471534206960cabe31094b065039a07257c458a813517ed4f4e331945080bb01742f293d28497092c12b8034ad434c2caeb5635ac6a29fc0a08a42a3bf5a848ef8137026a2fd2b50ca8714420504526569f81ee0fd2b4ecb092a2a3372b4dcc0b159e08445e356999526297c1088a1e9f6f352c7db8b36860308cc1408301107157ee5978c171a2254546a855f99a2a5454599555b99323bfa090c1212c0909c61768270aa830f0492f536b83ce4daa428c10710a124263178908a8831b942df45358a6a5112441c64129d920d636d95fa85ef042c17b44e389c6220a1b9c62f10690086016802080cb01941b9407780ca01da010c01900414fce3179540a2bf165c8af53378dca556a839d2fb27e6131a3b1c56f20e5003e3978763001e5102217c05707f612e421740f581ea4cdaadbc3e50d794d3e177934ea59b57e496692baa52756dc94956978616191c3385695826e3782b49c69f0d2e48cc2b69306ad230e44103563b82d258ea855c641074a42ac92e551f8d46547aa19c59528655a3eaa38946a9eb53d42a6568da9ea4022a4ac6e5292a)))) (q (q (ReplayFast.packedGroup 6 0x44d485d894b088604b4a1f829d2251059605e86b3104e1ce4173899d107e01ec011801702b20184004807100de01ac0b4816512460e344779553211a5b447bc90d121b2110ca1f47f7817a083403d8023002e0564b4a45b782d2381a2d7c12b28ed10f603a807b0ac90b9e305884a80eb01ec0308009017a039c06a80750fee0a8443285af24fa259c14e8859087a13dc2a1853f12ae1acc3e58825061a0c2c18886fd116219bc1738553118e20dc43d85b729d916be05e8061001201d43fb886500f60a74305886d13fe10f427b89b50d661f2c412882706160c4437e87f30cde231c43d85af1405231e038806d00d6231c81e85571f4d231e038806f00da231c92a9187245605a49a048c780de01b4003855722ad21ee038806f00d6412c92d8007259d16be27b807b10da02f42be85af10ce16344e245af842a16ba432c96b0c1627ea42cc60b12d910f60048075087a181c3078966887b01c4035843d09021034358881f0ff201d4305887a887b1fdc004843c8fef01d400486090c22259a03ac7f700ea01ec03080bd00e201b4035885910e227c430882a1140e231c46a925110c9231e03088ad853a210a432c865205e20643ce84f70ff222a6467848090b301d483d483780f649f4036806b0046005c45447f780ea183c83d40758fee20dc7f180750012258c03080090d6220a43d2807b24fa0a8443288b1053a01b40358023002e22b42a98858915b009c00b842d24e901d63fb807b00ea183c43440758c1e1fdc41b8fe300c21ac441487a5054221944fb80751195219605e806d00d60c34817884480eb018414e80750dba27042c685be80eb01ec036806b0046005c03a885982b23e2a41bc7f70012184430689628fef0184358881f0ff221943fb8859106e0a7445686b90d4a2684a9093cf130d22b6358881f10b2282c3fc9477067a01ec011801713420564a908987139253b49d886c721d9222615c9488906f175c004861112e21b6c00a88370c7253b242cc6b1103e1fe42eb8859093a54842ec89a10c2220da42cd45900f60024036806b0046005c42c896b12a63f4ca8388b111125754454c1571f15222603d852d00912166038806b090218444c3852710b11fde03d87f724f9219605e80610d62207c3fc85d70bd201ec038806b0cd6176c2ec804b081a22241cf834d10ca0c441868613090213dc4098643001201bc454807d0e0a1bdc7b18eac915301bc03595a51ff1219633585d70bd2219430948898cd6175c2f48613017a1ac440f87f90bb608dc4328305061a488c7b588d890b3012403dc061072a002403d896d00c201ec444885900f6183400489632a0e22c444fc329111f57249b44859801201ec42c8fd3111e258ca8386b1265e22c440f812b220a1fe4a4c8963106e1762447c061001201ec42c8fd3017a25ac150829d0d624cbc41291050dfa256c912960d2bda154caed94b70c8646f2444c39b1fa510f621e86129097002421ec8ad12e1068697289e880f7018414e8611087a01ec03080bd00da01ac0118017073622340af81a11096157c108886690f717644f4484b934a02f435888290f4a0f841828f6b109510f621e807b10b223bc358881f0f0a0d44095958f131d212eaee88b8887b01ec4d24173860a3daa03dc0bd087a01ec18281731096184442c860f0d62207c43d8889111e27b4a8390f311a2154c4c3488f817a0c141868f6b2b1e230a444c305121a241418690f31152154c474487b8f0a0c143078061017a04ac0cd8351121a241418690f31152246447480750dba4f8a425c29d00c101d62a9807482e701ec3088859060a10f4030806d00d6567448988d50c1e0a744f88173034204ac1a887890ffa54843dac9890aa702e432082dc82e7066ca4c9683131101ee3088061073610f4030887b033601ec0b989892d061ed20b9d4990c1e244c4f895c5290501ee030807b02e6154c43d88670d5e20743f1847b0542212c2ad80bd00de1bec1b48e9890f70184344c2a11dc9154e2af806b00da068409580710aa6149c9f184810dba103488c8a0c8aa7154c4ef89128aa70d443c587df13be154c4c4841b0f6905ce4dc843d0302018405e806f00da21ec2af819b0d66219c4db881f10521fe43d287cb0a0a25ec307949913661a2445f85db04760f7474c81731c2521ee4db89e110cb01c4035801513261f2a21ec86510f610f444780bd00c201b40358023002e404410888670abe57640d0443d90f602f443286110d6620a43d2843d10ce4494035806d0d66207c3ec88670a9e04ac0d0854d081a209c3f980e701c6227c463847b10963ba42cd874d26262222425c07100da15f442585a722624582463c2a100c110f6432807b0d6620a43d2887b00c2157c15080bd00de01b491c843d22c521ee030839b10ca184443d89de90ff4d5440f487b860a02f443f887b113e0c349b495c910ed21fe18280bd00c20504486830d11520a747b54865914601841cd9001122521661cd806090670ec49e0407b80c201ec0cd892d1246249c419958f10fd20ce03095150736237203dc06d00d6068409589230a9e1f7c41386af1259018649d806110c2018405e807b10b2219c35788270fe621944468211106646da432c6af103e1e14036806b033e04ac0a8835111dd216e036806b03492166035806d10b2216a03dc9a500c3) (ReplayFast.packedGroup 6 0x49f4a8d88e4825b01b4035812d027215840d14139825a01c4037806d00d615a4ac8885d054e217c966412d8016039637283ee81c715f427b930e81a30e6492b40cd8c6a189a062c137218902f611180c5043901ee7d38369205901d62af885a80c31174901402780da01ac0a1401388325a32006c0a1059d002e03d8061001600341cf922310e90036009812b0019004e005807b0b0e277c430400d80f6002c0b28586801704b403a807b00c2039407180170016009c0068183030e414c00989af017a0e3419e958f276206ec1eb83870b1a4f3430d8576817b01ec011801702ba563a009c00b02d2004c49192231355004e2c386af103e1f64005800d0306153a006c0610b0e1abc4138739103e1e14005801302d20344491838d11de003409c8191007a0d52006c00d017a01842c386af10521e94068800b002605a4491838d11de0f7c40f8785271e09c49a5870307c2002441e80cc81a3002c2c386af103e1f642a78185019b01ac6c340138b0e1abc40f8785131a004c9a888f481474d2c381883c804f01ec2b1807480270034005858700c202f41c689351249003603a807b0ac610f403a847b00ea002c00685a50b0e002405e807100de01ac00981830412061c7f980270aae26344c280a2804f01ac037800b0026061c030807503063fdc82980bd0426003409685a501ce03540138ffb0b6a1af40668ff501a2127424d86350ade5512068c06f00d601d47fd85b50d7a3fd430b8ffd0b4a002428887d30eb601bc035806105423fac172866d0c950336037807100d63fcc00480cd0a221f343dd81ca819b0354037806b004e005c24e849f09423fc4a598f64802701d4005800d0b4a161c03d8061001202f40378023002603340688185239a43448e88e5101f652f42da86bd236600f4af287030e1a1eac3ea8517031e472c22381670319063e07280d500de185c8e996510cda47020c6c093191221bc18586471af90346037806b1f85033603a800b001a16942c3800903ea155c4c686af103e1f64051812b027623d4a3b823704ba4b9c4d940a38b061fa43d7940f0aa1004e038806f23910036038806f00d6003400984d11fe6061c8e4401380de01ac7fb818723990036038806f0b6600340c391c909ba4742006c07100de01ac7fd84dd1fe5002e03a80bd00e201bc036800d22a6028c10a88670016137426891590b664552005c06f00da01ac0068f9500c2002405e80a3042601ec0118075087a08540c490bf297a450401e807d0e1a1f5438286f7002e05741a682090b0e004c35788250dfa11ec8aa85172d2e0a84437914d00160c3412240a380de01b4006912a802701bc036800d22560b9c037806d00d600347ca807122a602f42c3807b00c200240118215042608240c490bf297a26d48a095c10d5d00362c382e7014600344da86af103a1f8c2ae84dd0ab50036051800d00260b9c05e8587001226d4357881d0fc615743df9010802702f42c38009042608243eb93a6801b028c2c382e700e201b40358fa1002626d43578829103a1cec3f1818d0ab604ac26e800c8027161c068818e801b01b40358d7f00e23e84051812d001202f407280d504260824006801305c20bbc7cb8f991f5619dc06681e0814702f42c3843d05ce01d403080e701ca01c4036806b0d5e209c39c85b7042a219c0518fa1031a17ac0958fab08f60a84308884d0cd20f6c36e8f9d27f61702051c075087a02f42db821510ce082410980610b0e1abc41286fd103e1fe403d807100da008c0c487f7014600f401f8445218e52f48a3444580da134422288410bba1f3c45f82591365028e03a843d10ce161c05e86af104a1bf409681c5001201f4382870d0e221bdc3ea80a3107e14644258445137626bc42cc47b2b25212e03d806100e201b40118017218e52f40ae9147069a535a28cc43d10ce161c05e86af104a1bf400480d500e201b400b82bf017e12742938841230a13548de85188147028c038806d1c4621062f58445237a26ec4d789b70a66564a41fc07100da41a4268847b20d51fde2c386af103e1f643fc87f7007a00fc2ee843d0c1e15444cb47f78b0e1abc40e87e3001201f438187e70fee21bc42085850ab51fde2c380bd0faf1abc41487a505da0b841ee47cf88f645222dbc07100da44d42c386af104e1ce40c7818b007617ac2db47b58126023c89345b7887a0b9c03a807b0012039c072806d004e44fc23d8477227244cc07d84d12bca1c343ea85630b4a1f3c28b849d093e19ac89b86692b26126a2c3c06105ce27fc03d8871134a161c09d8913025620da2c3c5b7087a0b9c03d8061017a01c4037806d00d6008c00b887113721ed40c38169125a0e340ae95b91ef63e142c385eb1f1e0a84308884d27f60f6c7c047b5887a01d423d89a5017a16dc03d8871042a219c4dc854f0fae1f8c2ad857d0b821b7450645b7934a26e403d887100c2008c00b85b7125a0e340ae87b48b6f01b42db47b5825a10f403082a10c1e184414e90d313e2494486287b4825b04b4451807b0046005c0ac80610fee554c41bc29d28ed1fde09686b3103e1f642a7888c825b01ec011801702b204b443888610d5e207c3ec854f2aa60596a3b823704ba4b9c434412d80f6008c00b8159017a0b9c030800900e201bc036806b041a1fdc4ce883f134a26340b2912b1f22)) (q (ReplayFast.packedGroup 6 0xf346128817067a0ec403786b1103a1e3c1b7821d0d961b34529838507361264111c35f0296064210ec3b102ca0f341098c250d6220743c7836f043a4bfc1cd8a528427088c109825d25dd088e10e8213867a0d8c09582130762544c35787a5103e0f743ec83050a9e3dac655830d16d108760048817067a1a94037824d04b64894b6542139992084c182830d16de18d44444213999207641d883dd0f3a1e843fc86fd23ae332403781a11982084c2e38cc50bb219d420684f70a0a4c4c64f421399823324aed8c9f0a7604e6282813883b30ec403786970d2a202c36586cd1c922bec3b38385193e2dbc241830d01420f743ce87c1238e12acb568cc08397197c3f041a18b1a52aa0c8c00928f105e6004824d274a174cb65406f82f232e431786db0342064465a8165189a07643cf87f103960c1434584f700de0ec41ed9533278101be0ec879f032232d40b28c4d07be0844579806f0ac23c6a037c00902f232e431786db194a06840ec879f03960c1434584f7032232d41e783d11976277c987812b0afa1b44b05869526ae189c083806e83b320843588cba839705e465c862f034206440b28c4d07ba0ec40d1c83527821a6434a83a90ec618920bcc66b0342064465a8165189a25744ac8cbb02f21ac440f882510521dbc37e87a5244a1d9c5b5830d05f221141ee9229193213fc28781e904220bc4319871b0c4e1c4415492dd14c60b2a0d0c1a11975064665d81910343190c3298179197106460c8869903420f3c15d83a6834300240c886950ece2dac0b28c4d19761aa461886a7196e32c436e85a512ba25644af81a103461b5c2c980ed01de072c335830d252205e435887cb05e20ed4322881f10521c8c3fa876f0f4a1f543a783e10a2237ec24e86250c4e55ac24d82a900620b2c0bf80a1094a387c0b4821a839700240d0895f0dba068c36b859301da32e43178335189d068e00481a103221a543b38b6b02ca313465d86dd12be0ec41e8929101da32e429c862f232a1a2a0d0c1910d2a1d9c5b58165189a32ec34686dd0b221b5c1d892912ca632e20c8c6dd034206442c8942683430f3c33386d2832332ec00486dd02ca31344af81911972194c317883507620f440769195189d064636e800902ca31344af86b110521e940bc86430da21b4c10183b101da0f74182830d16d618d415c96c50ece18a4058818f8ba626f20bcc6b1104a1bf40b28c4d1afa46f41828b6b0c6a0ae47b59489046e4da45ea41658dbe0f040b281790b1a32ec0c7800902ca05e42c885930782497c36f86992d7a0aec95c80ec82f305e465d8cb502ca15f40c886990d2a1b2498387630c4a4c3c319862f193106460bc8cbb07821b7c0c7c6d3106a190c65c94671af905e692b83c124be05942ca859702f21b7c1ce8567031e18c430992ef21fd063e6b99304831b0aa4b13417980121b7c98c83ec82cb059427b95ad0dbe43241e096611ece08cc86a94a10dae53340b3c5611eaa3c6c7568f3d1c56155c1b48c2e82cb0f0436f86d70c86057c65d93c1102632e20afd2432465050e32f954e827315847a740e78b1a567a06ac41b1e51034631a86bc80eb4c9c2d8406f87460762036c5cd0cbe189c35c954e80d729a42c68a6e809300240aa94fa804b53f40bc401788ba492a004c02505420024012800b85324bfa004c009004a002c19280170c1e24f4429886910aa08fc00b887126d22152004c01724fa41ec004801700da01ac498402785de5b02011c3f313cd005e012806d00d60a8414c8027033e008c00b92ff02bd009e01282a10092002c0139257065d012602480d10d5e1c94095807510fe3f1a024ca0d004a0a8492b800a804b0094005804908f601bc06a80e50ad10356012804908f6002483d406f804a012423d806f01a30e74005406f8016039c06a80e52a2e0fba024c00b00da01ac47f806f0092002ca20806d00d6008c00b815d1f16218a037c00b072e0394012813910ce01ac005839709ee01b4037847b0a8a16c481d88ff07de1b7c43a406f8016039c06a89690a85009603780d1004904b613082dc81a3002c1cb80e480e318ccb3b406f804a050c096800b00e201bc03580d1090210341cb82a7046e183c37f92e5132d034601281430ac61abc40f87d900160e6406895b50256153c4d54025828604b4005802502ca0e4446e86b1103a1f8c0c6839d10aa059c2b1418d80e201ac240840d0c1e24a20b3c00b0dca23d40b494090ab50596037806b054e183c11b92e7120900960a1812d02ca183c0b3917b00d601c43058481081a1ac440f87850ff2002c0378017004a063413382a7073a17640d18996831b01c4037855329c654fc11b829d0c42068494a92410bd64a9a0b2c12d02860594358881f0f0a1fe423b818d132e43f42ed95c911710636358881f02ce1e143fc800b00de01ac00b8025031a063caea8267054e0e740c881a3a6a221a20c8d0fd2626230a0c7c9810bb643f411b8f6b1165063600590f3031a0a74072914b065d0636005806f00d60a9c1ce951b10d1059e358881f0f0a059c30786b1103e1e1444b90fd10ee57249734167869e54348fe8237001601bc0358861073a0a9a0a1c13902ca27c40a182371ed657120b2c60f0259050e09c9483122504e6005839722962832096d07b001224cc0964009801600247e3839d072e) (q (ReplayFast.packedGroup 6 0x284129856f0eae54545ee42538022332c186940105520b2ca2e8770848b00240dd94af093259749304213802232bc663821302cf004465e8ccd02ce4b9c4ef8bdd0256050411f8afd216a2dc2109c0110426331a0cec009002232f44b982450d46171c0ce84931c9243b4a1486970d3e0b4c15e84292d9506761228011195e32f44b98ccd04a606745ee86b526d2207c11b838f8fb25a8a129c011199a32f48708caf28e215cc57e849904a6277a173c39b25fd094e004801112e604ac0a08bdd04a651da122c009002232f44b98cc7048a124c3198e490aee1a6c2a381bf28520aec9e88281ad024c4a122c011042732bc0088ca1219e33320ecc1d9074640320ecc6330926588c31485cd27f5071e724869b00a101960088cc7195e330c6658ca10a7610ac032406b802232bc008806b17ba0764666406b802201ac66581c7195e080c2be80111986333465e945d02ce1fc4663874d0b8e3284aed81ef89ea1682035c011199a07bc0088caf00121a940088cbd0426080c2d28ccd199625cca2e81670ee2331c318859918a6091457e962d00d60a0441c9525057a0aecb3f83d68503002419e8ef327f60e3c2e2965525fd091619e8011197a06ec4ed81dd075a2dc4116c09d0552267a109c011199a071c0f7cbdd195e00440ecccbd13be04ac0a0958f15f9071e00881c7195e00444b98cbd199a059c66385c7107201441d1819d0ae9071e0088caf002225cc65e833d0d4a33340b38cc70b8e01440ce85730d42125c2fb93ee833b00242a3965528ee566cb064167a5ce277c11b85ae825300240dd958f28e20554b6c40d5847e4862037d3352379019628280d480a3124cb1183a30aed00a61fb8c8909ae4ea2008c2450c1a0044303824480230194004819d00de091401480511e36500c79e80690b2e1654094952f0b8e271c41c8f592bb615bc15e82bb05e2137c29d8e4b01da3d3c04781ef01de582438f80110f2e3ab41dc83670501019601482450c621a8c36186bc80a318c435193e6805306740148f1b1eaa09142e3806f00ca3d64aed84e100a10196004806f048a43840b3819d00523c6c7aa81292a5e171c35194cd1e7a137403286bf00a23924b1184290d3e0af4b65405180de09148708167033a3d540fb81292a5e14ec94e8f4f065e00dc02b80511bae36b404680f110de597c1718ead051e3b920b3d52f0b8e18c42f3824f04be0cba032c667299a01bc870824522be432436a817f0d2e059c724822d05024a74b0640298426071c0148064833b1584094c009048a54bc2e3863100de163436e819d046a43dc8af90c921c2039cac281ed02fe019437486d70d2e190c33386651c9215cc07684830932564c04184f7020e067c094829d00be103417386af195a2bec5ed81d902824102173c81f104a1f0437e84a70cde3272032c06519662bc4651951517a50916173806f0ac235cc122812b088e17a435385cd0cbe576c2158f2d0a32111403795db08563cb47ac853b1e9e13542a286d31e361ae4178843d0c491516109932f179d146665693eb1989111e17385611ae61114309424585ce15846fe8d73048a111636d948a848b0b9c2b0806f0c2617a435385cd0cbe1d9caed8f59085614ec7968f4f09aa09143698f1b0d720bc4a28843d8c9e4bec40493d91e79091610981c7179e00a457a82450c92541c5b343878db6194c368868d29150cbe00491a3114e00d2173c06f0b1a1b740a182350c250b3e2c6869b0d2a15cc30e81a0846b194c31781a1043b1a349e641ed8dba16342b285be833b01bc36e858d0d4a594c9e682130c3232a20c9ce4121ee186c6e74129801249742e38197025200d415e824f052208d20b2c40d2aa101b600493c8805301bc0b283cd073e06eca2f8193038a06041e883cf1c9638ac0f681150e8201b42ca819d005249620cec009030203b40778083233636b2036ce411eaa4bec2ab8f3c80cb087410983b100ca0f7c3ce879f0f0a208435881d880cb084c0328bdb048a32b482c81d880cb087410983cd07621abc410806d2a261e7ca78806507b901b656b8c2d2a2a2ec2032c30502ca0f3410981c7073e01bc032806d0aae3d540cd819d0ac238046d885a52b2600ec4238851039a376a032c0fd0d5e20743f18165079a084c0e3839f030201947aa8f490ab206741fb84d71b62122404082718e0e1ef2032c1e70aae01920eccbdb048a0d42036d2fb1e7a066c0ce85611bea36842d295930076211c42881cd1b9901961d883cd0e02019407e81650426071c1cf818100de15dc03683a31e7a3cd475e819d09b25acc9cf8da080db01bc2bb85730746151c0368452838f084c1e883cd00de3c0c0e395130d5e1e3440f87d903b209c478385612b2643840bf8e17059e155c77b92fb27f2151c2b942cf97a62bc48fe8ca284e308741d895130f4a0f7c1ee8d6b00de059436386cf0b1a3c2c57c866d1dfe4f3c29d41d9ab1e04ac1a8854f17a1071e781821d00de332413881d9038e373c72085610c4206820e3cf0719660f441e6806f15f6071c70b85571dee4bec1c2865f2999071ea0594a11bd638fc0e38e5c84e333246b5806f0d8e16349e78cc1193e14ec2828efe848b4a0c656421d842605945de821d02564cbc628421d842605945de816518a201bc9978c490282563c570421382ca084c62881650426) (ReplayFast.packedGroup 6 0x5b41b74a6386421a2a529c20f16bd27ee10689fa943b40ccb108a5690cf06dc43388528dd31a5c3744a13ad7258dc5424a0d8ad23c02505c233054d281e3528a00939b442c4e64a0384aa51da4ffc6430b1a484a4fdcaeb042a2c9a4ecc9d9211e3f346414223867a088a4acd58d12b10cde31c8336825354a409449f78dc2313a4a7c1012d8d1b5634c894e86f31b7436a412186f204824f8d56d0c4d1456033851493db018cadd49b180723f3a404c0f91361174635285d08fdb0cec3f6443f812a2022021c043087d27a601e944281fb03f4b0149e783d650aa3f8d58d0fe1278631a94ee800f0bbc00347cfa4be1f3a434d3c710d127665748a1d042a2c924e6ca131599272628182f8938b016ca0a49c1a78e56540bd49bd836e1c924ddd2fb098526e61508552936f19040588fa286d70c141b549b5a306463a4a7c69f129e3f5a219c05b086526ce20c841714e126be1ff959a93571064619405f816a017a07ac08d01e926965118e6e931f263c63849a184b6016c1b2499d90521e9441286fd2259265e19e89938d4a501cb31825b28ed263e58a8875171526361e8871b879e1c6a0c8c39b068e06424c4c54f1621261e2a78a84930b153c63447bf873a52e20c8c7bf005e06424c0c39710a1069e0d281a72c09088e1cd822292f7139c274954e92eb096c0a9947292e70c9445849718a9e2c3a0d3c1a7022e06924b6c2e11ca525ae0fd935a92cf1d5c65481b312c70aec07644fb822a13ea2bdc1bf0af5257e0df895d0aee1a7c871495d837e15e24add0e3258d06f61a583d1037a0eba493c95704b6093449349598e464ec24abc35d06ca05541a3495580920d8a493c049068e0d7a432c33f10c90b5e49382d692a71d8c1f6494f8b1a0e84374494b8d4618f49e64285905e0a124a4c83928022516332849a9283536c0ac493d82460e0a32ec05500b207821e9c3d30cba56ca49dc3bb07cd24d612f824f006924ce2be8aee825b18fc096493181b203ac2a0492d8b1e17020bac17507960dfa494c21129d5249e87582d8924b17141f64923a03e44040c491ea924314c428f80ec8dab1aa41ea85930da924661948f6a922723d4063490d8ac63c0a2bdc85d0af524161dd914491ff1a6c2b948f996662e9c0508cee91eb035c962453780ae0782291c5230a6e03b2477d69d17d50f261e483cb01d923a62d081fd0af1239605780ec91bb131c2b980ab10b923660a7819e91ab0d0c1dd905d21e916fea8d8aa28a331b742af85190b7e1482468c3cd2541232e4179192918f0eec1c88b8e91871aa40bc968a86c3096c1b048bf8232056245ec4992c4922e61079596916708dc47048b1873a0392453ca9722dd228e24c8624913b02e40ee48978dca0fb2428d4e910a25102446c6610cc603b2423c03d108d129e2539450911320bc3ab487f842221ee0508dba90930f0435494f9109220320d1c6530c5e068a19bc33726452126424949a8b7f164c2df418f8db6063a43bc3b12abd1cde107873690eb0834422487186320c9c076486d8d4e197c36c44a383660c6a24fc4a310da128424f90a090db4a1c25290a48947429c94d84a3251121ae81791dc84df124c1374869aa4e076a433c1fb03b5219600e83628faf0cc43eb4863872e495a060c1050181002600496d890c30024435485f80125b2a42ec0092345092e004824a90b70024b5a485580125082429c0092d6d21460049494909b0024855432180120c82425c00927fd210600496408a1b002428645d18012174241fc00928192086004961a90270024a564809801255823fbc0092a111fc6004954c8fd3002444e4109801204223ebc00927651f4e00488bc8f9f0024939431b80120c6a1e2c00907891efe00489cc878f00241e347a1801255923cbc00921b91d8e0049418868f00241a3475b80124f421a2c00906891d0600489208e4b00249d247238012497217dc00905f51c6e00494c8863b002418e47018012515237bc0091f111b3600492f88c970024a0b464980124ee230bc00927691716004931881db002407645218012148201ac0090069063e32982b9031d16de32986db0ece0ae434e8695284a0eb43b186d08b5f1a94b23458785321a2a0c7c18f0da1160e1088844832716340c9456f902e1634094456d883629922adc33d073605822acc06d0ecd1546b5682f88a8b163472445198dba170a253d2fb0c05113e352948a888f002436d92e3065253dca9f868f0d1a18e4329883512120acc34588f90da110f6319917884df18ccb52425387865a42122c10503b9063ea12818f06e5084e353865f246e5a920b3d6a50c250046008860d042504e6004900d03823924249862f07464ffc31492f90a6201ae05584c680cb0ae48d596248053188c1d64011801201ac0088cbd12e601942e38029092650a412282bd05a610a421191a3006a070480640c3818654f402a960c805300a429d801119960044661813919410196008802900ca32bc0b38cc6848b09bca57419d85ee3962014c0090022332c65e8973033a163c2c582130d4618c42e3859918a6091424994292bb64f4cb1282fd10d64f445b885e9098e4c4c18680af02de108c76e844f00523b62122c011199a004465e819d00d6091434f856d075109160088cbd033a32bc65082130c621a8c2cc8c5300d609140928afd16e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5449fa8c2c82a30544259440ba5fe0a7c64f82e7197e205c111833d0016184c2e7842b006200cc3ab840b09662cac24c8c588eaf217462c8b2b096514f63ab8611102e327c111833d0eae182417392ff0d4a0a7c29e86ad080514f6008842b0ac24b3429e87348eaf1d5c64f8cbf25fe205c1118031067a1a9466286ad02f13316ada812b1a0e153c3ef88270d5e35023abc60b102e327c11182e7197e00c401992ff067a1a94215853b0ac2004414f8bd32599069e0d38756996f106488c4cb3996632dc6894cc38c16004265fc25b29a932de20a841919d932ce20b841919b5327696d8c9c993f002c19e92ff04b6327c87192ff04b656d40ac90e11966350265acca508ee16f2659d2ff04b656d40ac90e104ba32c611b92e71a6d32a6ada8a79825608dc53c4ca58a4e18cc2654ca38a9e2a22542c64d0aaa2a12650c20f041a321a64fc33d2b6a22fc963408981122be264cc6090d592c9e5938fc8909f53844278a5098b3070c9634c33aa4e4f541d44c2fa05a117495949758c9a2a14a7a8a9890c72a1c54d968314f5002e431800a92c34b9c1dfc9df19fd0e5e34e8969068d002e1cb92ff00160eec1df400b80e2205c00582230ba600cc4ba8c2f12c22bf2617c3972b6a04ac97f8237001623961738c2e8eaf0cf41d494a103490e2e2a68b8680170e5cada800b28d20e5c1c5814d07761d5c1f3828324d51136210874114ea13ac22688e5098930be6a08a798d5e207c3ec87f90a9e176c68a4a75853e12024d0c5d3189a4bf4334438b8716002a4b4c49128510efe14c83e6877b13b4314400b80e21844a348255102e09341df80490eae25a41ac83970016096c03886a507ce0ef42e986ad07fe10244d086330e82130a4d0c3ef0d7218ac17e83a301b64ef247cc5d30c590efe4b4946906b2002c12d815902321ab412e811d102e09541cb86a5075a25043118a7502b204641ac83ad05520f9c1de83bf025608dc47c840d134123e603888f92c3e1d0453c84c494eb29d45b7d00d1a8129d659d8aa51aaa347c0628cf4938333cc6a890c51a3523e611b86af103e1fe43b785db11f20b345d3475783660efe1df875693431abc40f87f90fb217742aa8d1492d3182c03849579a1210546744887882e10645b94851882e1064669468589225002340c5ff054d12ce2158c58885b29d485b435f86be326422e846125610d7e955902508be4aa2124c4352ae2271a0a8c68504910486018843080e30e5c1af815100e2158437281210ac90d966288cbc82a312cc4b48071072e21440a883650bca108ca0d895686cb05440388397096625a43098817124e05ee1fe86a508ce0cf42f9415180e205441cb8851096626844b4853b08561794985842d110e0d940bd83f902562dbc3408a6d13be299a340c1c507b230bc4e09045231a00f4340920c96df12cc0388151110e4c2c0bd962a9303404c93c845f24ed1dae836876b210d12ce25984e584ba58320a8c151256d12ce4b484b309ca0e5c61944e58c260e5c0388817124e1b9429d96bf0d72124423384c9015e2232259c071130201c4a768969072e205c0088927201e184c2e7839716de12cc27284e90d2e1a7c848835c993b332464f8505198104860a881209933409c22d902a905f43d41dd882f06fd312e2fd82a697b34b9454e4a7588be42ca4e0c9c11526140c53a4bd1a5f653344e34bcf97b23fb24e2cc4b17a2271253cc2d507dd271682a8fa0896714ec5b784b309ca102a4e0c5010a1229e2038c39725fe0a7c038497b813612440c840718d4a01c41ccc6e3291501c61cc839700e225ec4e2960d0c2525ee12e861300e30e5c97f83990c0e0e5c12d897b00e200424bdc43100620564ada407180e2096c1cc8565072e4b342e686a50bfa2504ada40718732181c2b2839712f601c45e7842b0a7e139457c801092f7096c1cc85650b9a0e5c4e086a50a7625ecb1595b51282056434b8119201a2a3a005c39700150e66a348299073131665af801098a74b6c6798d1b29b2352a628d2952322407a5ecd23d08be48fa1ccc39912762f62627d61d0c4d30d697d85f9138d22269b08888935726ac61a4c4d8c4e18a404d806c9867403c0084c318d961ab2617cfe7245e117c9154c2da59a0042090c39902420faa593cb2723d12f765ee8ff886bf0a7c97f4017802e0d7a1c5c38b2c7e22fc87a4c258062007c0ac4bdda49a117492a4bd987320394b648561034d2bf63528817067a217a4e0c9c106762bf25e9c5fd08064bf45ec435f9fee3fc422d8ff282430d7c090819e802f005c230845f2491005e00b925297a3118422e9184979f1b94b344b5fa5262d7c9d1901c977b14ec9664bb18d3a102a57ccaf9251525ee36f897b16dd2e3e2808cf296df5ac41f74b679a8e348c2208cbe96bf4a1422d9016964f11848f14afd86ba0d7c02c92f2895f140c20a84ae95f3407c22e9294938b27141b240a78a06105422080a695eb06eca57965d10b92bce1e696aa95e32e9c6a9887515392bbe62c841b18cd2b8611b82cc819307a40644ad783d24fc2537c4411e7929a63ec854d082a210630780108683026404a82da84c30984320836306821a74947434184c254dc1b188410d3a3f9216cc63b01320254ac382d885cf0974173433f8d3a0d0419f85e7084610a401a48678f42219c01a4a65876a) (ReplayFast.packedGroup 6 0x473c90291ff1ec21174003475d875a460cb2c471394c232845764061a3f6118403045c38c12010a1fed30900f6170c5364075946a2e8410a807484f3298403d8b62808709e46ad827900860974a3b800b067a1394041839b0d62207c3ec83fd0e2604a469f47139546016c59c875d2c790ff6095840d0aaa31b213cc04309ca0974a3b805b0016171c19e82790c9a54bc307808307361c4c3b58797006a0ff461294af1a811dae08e811916de4c2a3aec3b1117e0ea2389c05b2a5e1ac440f882510521f6437e87a50eba1c4c3cb8035138e108c32191bd16e254ac5bd4713867a053408c83a907621c4a3aec40d0a9a31c2389c3dd07be0c3451b820d1581010e005864d008604a43898d408e2b0cf440b808300160d6c0aa814d009201b413c45f38be64f3a094c33d0376256c09447138e2632c4a3b47138256277c683464d867a002c12a82b91ed60c644da4279ace60af413c89b48087010c041839b00160a8414e947702560cf4352864d0e26445c38a8b3b175a356c64a8cf5061a02846e147158d6220a43d289df1512263c68e47138a4e1c4c45f92c721c6205465a471380b6014c652464d9866288c3268bad1ab63254334c30d1cb1193651186e70d62207c41487a50c9a4f3c88b94931b76396470382c716ad19365998af1191d17ce30f86e684fb205c02485cd04f915ee0df8f7112bd010e0218612889f10d49ef862482f718d4a44404381060a940218083053a51dcb3a817b0855010e227825528ee020c021844f0022560431a85cd029a05541ab825507361a9415082dd0aa6522405682b70aca2f4c96684b516562234312444f8af619a4021808306ae0d6c005839b05420a440a68155002217343528817186659cc0248bd30aca113c5528bad1ab6193464a444f8c2a13dc35a881f0ff21c4c2f98467089d1c4e30a812b0b9a1a5c30186430d6a209437e866f1a3a32dc69946698086020c1ab835b07360a440a681550b9a1a94b398bd30aca30b2326c30d10d509f613e96728af720dc041453f816e00d2021c08307361594021446580221ad440f87f9089f339caa48d368087020c14e94770016020c1cd857b05420a74148804280f71dacad082c710d5010e240886506ae1a941a688170086004403d8cb3186630947b5846521ce14fc9fc844f249a4c248bf836916a901ee0218481002201ec6198f6b0c66167432690e12cf20cba326cc2525ee17cca2884b5154a56843b5886b058e2eb22e1ca9b08322a1a03dc6330c99010e6198481184a0044021846527f201ec29fd4a701d614fa03dcbdd089e01ec938903723fe41448bf407b80f626ac20b84151a2901ee03d836908ba461a232c5cd259a17e497d86250d72170a021cf6b00221204319864d09ee010c029960e808712747b5801118661204095954308ca22fc02192c688cb3dac00d8c590087078c232843717ba19a4a27845d215a010c91346699fce404c0218f7288cb1ad440e878f104a1edc23286692b421dac4358e63058e1c4c38a8b510eba1e047b191cf26fe0db2334c6b5103e1f64651464d93764b322bdc61301060a94005857b0dce1a949e7457b81060a4414e800b07361a9429d85690856004496685f50bf217f4ab7833d28ee59cc2018049134915b66298cb3257d10b62168f72893f299c2b68a6a89033094b3a41518baa0542227cc2f255905fe202891282a301b40bf80991899020e35281512ca60cf43528083102e249c0a8866909021ab41ff84090806002c97f95b50256096c12e82372922058430a861f089e0ea41d381b305520aec290849f0eae2a945ec86af0c9a207c3b792dd145228ac8678a30893f29d411b847f1866127c8b2444fa94e113c05f857a893f0ec41d481d7093e35049738ce08eaf297452b90c514a919a697f825d0c261206041833d2b6a52449e392ff102e249c30a84810cd116e65508a9b150e28d453085b9002119a6305829f0aca58ac546461f884218cc248852709851206041833d292256d49e392ff046e181c305829f0aca0044b158a891fa22a720a8c0830d4a205c19e89270ba60544240862f0c4a326420446158376151c24c85788af723e41d181dc81d703ac8444481a5fe0a2414f829901060cf440b892702a2119cada814d04b60974126949100161a942bd86130ac61ab41ff8403090224c430a94a725a60f5a30acc332c56213a2e7c33d102e0ea44b381d7021915ee352860b17a610ac29d8569185905460a8833d00161a94308860b0dce113c29ed31f074d113e9f7830321110546041833d292215a497f825d102e249c00586a5053e054433c844e82a3184c37385f90be64f3c1fe8150834f1a7c5d840d981b2036c334417f80da187c30a80df134105465de80108107069c0a88817193e088c018833d001614f462c817f0a8e15cc2bd808308ce3bcc43083a68107020c0d2457b82a215ec0d38817193e088c0058031067a14f462c85470ae61a942da93ce8b730c342dc457b834e054440b8c9f0446002c29e8031067a31642a385730b4213d4233453d902e327c11181a7197e00cc19e90e30af656d409592ff046e2392205c2bb12d1069e0a88c9f197e25ea0a8cc9f0a7a05442af8087034d0546205815089674444232440b867a1a9440b8c9f0446100c2fe86ac82a3327c29e840b05ce10ac97f86a5053e)) (q (ReplayFast.packedGroup 6 0xd5c09689af290a170e4e386bf2b6115ee501804f809e097486f804f04ba1a94021952f09ca18c42e3857b084610a41a392ff28ee0a44b3980350232536c1d486c10d7916ae2a68b7e8af7013c12e860d0b8e183c31884e500861a9419e92ff05ce51dc1508291054a016cb39930b2b5650e43cb93cd138e14ec332856f8d96173a2a2ce8500223a2c22f8d8a8a470ffc3dc44bf9242130a231c3c907510f2e1e595ca861f0c3cad34381806a12644254361989a026403688a300690cee2968560850b205c30a8926830708540c1418b8d52483c1e68284809f12fc027833b03160d841ae8463029a234c144838086c30d8425fc18b19524bfa1b0c18b009e0d84b45920f03821fb2240c4f505f90d86027836103164bfcada814b14f20efe97f881706761a94461430f8d365622027c04303164bfc126804f102e096c0ea95b5025608dc4b043098ac23c0a13ec47b08ee4c4a0c5c38d0315073e29695c680a31634167854500a21ba20c5c04f031618bc503418b8086013c0c5856f039e09f4877947684fb073c3528043009e022419e800b02561204a8987770d5e2094aa889df0dfa2dfc6688d0305f24a4418684a50762527c16541cf839e20da106c81702aa0534036835b067a1a94353865f04fa100c14890628317062c41b41d58b1a4384197418b8d4a010c02786dd07360cf440b818b0b1a1af42bd80e70aca074c1e785212b25074e30c83a68317062c021804f073604ac00586a50112074ca8989df0f4a2c2c53f8b7f10ea340a0e9c75715ce315c0628c64831704ac1cd800b03a6544c35787a50e76207c3ec89710a9e3444541820d0315073e09583be811318cc9e6404f80861a94222804e80ef010c0d183d1102e0f3c329862f0db64bfc2c385232b6a248430480110ca618bc36d85870ac2266c03b829f0e6901de2158088809f0cf402792d100ee243209bc5d30d4e197c201828920c501de03b883681eb202c0dd80090d4101de40b804f02aa0534036835b02560cf4968800b00ee04dc0e781bb03ae07542b186af103e209c41487d91a5e1ce43f987a50612261c10a91f7202216ac2d89087237e59ac17181f709a603d2184c3b107460f7c4b4821515090756027833d102e05540a6806d06b600d41489672839f04ac19e881707520eb41d882bd00921854357881f10521f643d283df1a5e08544c3413793be31b203bc04f02560cf4968800b00ee04dc0dd81cf061a158c34441cf93be2dfa0c5c84503162e345a9413780ee04ac19e881707520eb41d882bd009218544ef929116fd01de09580770376120203bc12b067a205c1d682bd00921854240404f826e013c005833d2b6a04ac97f823707620e9c15483a90352073c03b812b0d5e207c3ec854f1a162c441088e5c839f01dc97389470e8a1dbc3ec92dd12e23f145ce4137867a013c1d883a90736002c09b81d5106e0cf41d883a9035204ac18489fb2a26519439d81cf03162b7c0b48b188613287c54994651f89075619e804f07620ea409b839b106e0cf41d883a9035204ac0ea94652a26277c3d28309161a08340e743099f8a08544228ab083ab544c4ef87a5145628642c18a80826f002c1cd81a9026e4b9ca3286b5046e207ca3b87d90256153c52b8c67236a2b9209bc9d915d22974a3281cf026e31a2027c04f03aa4bfc11b92e70612350c7f48b2e8613425ca8987a507ba0c345ce82111571075602795b502564bfc11b800b00ed074e4ef8c6880ef1abc40f87d925ce2612027c00b0736013c03b81d313f6425a03bc0772d32425a0e9d55f212e4a440c1c20d156d01de9488a2f1fd22842027c00b0736013c03b818303a62bac5b08c8518ba083c050946503aa36ec095910328ed074e35892e72aa2209c11b87f328ee04ac57789df18aa22e45724183991627646418c5b027b1acc282813c80ef297c52d8a27142a29745288a550d62141405092e7103e209440e95510f9608dc120823b0e8a1f0437e878f08220c3c1849477238e59241b7812b09b601dc0e9404f80160e6c19e8043097e0ea4a9385c31cbe386c0c381831b3637bc02788be8b870cf41d382bb102e297452c86b12b96124caa88213081a184c3a09312897f002c1cd80430d4a119452c84bf046e4b9c63c44bf8d4a1194a3b812b18ee30a4573820f2c7631ca240c9df18c911960e386c7279d04a610a820d1651020e308801080871934021860d0086184409480830902119435280430c5e28041cd85690856347c6aa93eb1e59119619e8043001612fc32b85c3136a0af431084648253010c30881288acf15346834465808618bc40b800b0a52130c21384210e2a219a094c00b090204a42b384650b87002c19e80430cae26d431086a50c5e170ca0e867f09861ab44c945678902020c14e86a5008618bc2e1833d102e51dcb22814d0e2a01b43438624897f205c233871528ee26f40ed448180861834021861100861a94b298083073615a42b38043053a0a9433d9477184a120425f8c2c8d0f1ab420445678106002c1cd80430b86184430682a1053a0a4415286a52ca651dc19e86a5109e1a1c88b86ad2cae159c40a46878c5e124c9e7883b0d0e244a427c6a5067a1ab4b2b856728ee213c88b881589022052427c33d28ee1d7431786ad0d4a119c24092f70d42188c932481594461dae7ea91dd242a) (q (ReplayFast.packedGroup 6 0x4dc97f400b80de18240218089023a01bc096800b01760564303833d04aa013c305801d184a10bc09489b700a622fc3f8932d0e3502ee0378607017505661e895ca825310bc320944905ba132c24596b08017002c027806f00861a9c044811d025a158c00e93c70b9a197c57e95db00a6069c0948356825b01bc30581ec823b022403780430d4e0cf43528c2525ee173435040bb80de1a9c305899680eb1d6c263406f80de0e34994833d102e01d435280bb0c720474a0e892708ce124432a867f098e075c0578462823b01bc05d95fd00ea16bc86f825b049a205c08e822308ce195409683cb10ba1684724412d817601bcafe81d4823b01bc1c680bb00ea437c994804f2bfa096c08e40bb80de437c12d838d067a205c03a800b0d4a02ec96896cf124e062c31993cf00da119c24885f30dce0bf427a84e90aca16f205dc06f025a013cb1c90df04b60e34994881700ea18cc08e822312f6174c23382fd01b213a405d84c6823b056445f811d16dd04b686f825b071a0cf435483cd241e0efc08f838280df01d4352804326be01ba044c8372b6901ee15c875c80df01d4037807b04aa02e4b25407b867a01bc96886a500ea010c044856304ba21a49f686330d7a205c03d825b025a053437b806d08ce12442e7840b08021b144b3844d132e02bc264412d8d4a01d40218089001601bc19e92d110d20974027807b04b608dc2b193ed102e56d40ed829b036e01b439284670816190c226812d0b7101ee19e92d10ac6010c40b804f0d4a51dcb22814d00da03d40b4406f867a01d403782550ab6592c4f59477016e22fa037c0750c66010c19e88170d4a0b441cd8223197e25ec1ae803100de4f3c03d817880df01d440b82d10446119c321833d07360d7411b804f04ba002c69e8c7f173201bc69a42d1809e097435280750086022419e88170ac60b446198c25003a184c0b48493279e59f4232895f05761fc43a0805b262505a67158c3f1a4205a454642d18016013cada947705360a544448f8b146a28845308aa1152a0844334425d84ba4bfc03a881705a20b9c021833d0d4a13942e3842308520a44b398049117e25041d486c1279d0b4612e863d067e0d8a142cd2b199907560278d40832318e436d8653284624845314161881213220a5c5230bcd01de21485e680eb01dc03a92ff2b6a013c12e812b050a0b4203bc07700ea4bfc12e804f1aaa33d4b418d1e80ef0d1c03a92ff04b60974126881703aa052cafe807682970d1c03a92ff04b6093440b81d5067a56d4352856f0446052c2e98499077e05e41cb82a90016013c03a95b5067a058497f823704ba440c219812b032215ec2104397875a0e5c1d3457ba5ba1dc43fd87db0bb6126a0c8cb3719e606445d5456f8016013c03a92ff04ba10cc19e81612206158c09481a6868f01d497f95b504ba013c1a3456d902e217229eccfb1a32110465644c599660042253d2eb16bd126e2a78d128867323462f968318dd10be21580110ac214ec2b643fd92920feca004397874630c4316435796c62bb4615835718bd069e0d38a6086af31d438980a1236109e634a8372834f28d453d8a2110fe2a520c8cfb710f504a60948e6e825b15a47c5407b8d2a1afc3124075915a0a741c680430d4a04b441b8357102e01d4b22814d00da03d203ac38d106e0e6c1ab8c33025a0a94150829d0086013c0059117032230940d3843300f6194c36d862f0c221a2c41a82350aca13dc03a407ba22e01ec0e9c61310b2039a0c8c837222e0e341cd8357186604b4152829105420a74021804f00161a9434b8695034e0644329862f0c2208d4312882b0856159413c876b07fa04a451a419187360a7441b81a7071a445c15282a1009e064403d41a789ca183cad54191853a20dc1ab838d00861a5c88b812b025a0a84027800b0d4a1b7435e858d1fae18c40e989c107460644210830d1d6a370c1628e7880eb0ec41fe807480f704ac9c1856310c601ec210412d853a013c19e94770256069cb228397025a0b42210cb7908422e221cbc04f053a51dc095833d034e0e3402182a1054a205c1489645029a01b4b398049072e0b42210d0c51749100635f86cb0a790e5e40b964528ee053403686a509ca18c4307860d07f64f342e789c70a7615ba0d3c29d28ee0e6c0278c25034e0d1e09582d199ca34d48628d04834f1394307959a8323323462f90c518dd01d603a827882f7189c31485d3093504b635284e50c1e50e2027c04f2c7218d4021812d0b9a1a9c32f860b02f60a3c253417b809e0954b1c8635025a181ca7980430c12182c008861906ba54d432f96a50b9a1a9c16e84b5085e014c1a384010c060a4c5af4153a9b600d2096c04f0c6a53cc12a812d0af6193430c835d2a6a1a1c0a9819112f60e5c0bd82d10c2610840d3846f098905ee34386190c9a04b4b5d817a8d0f013c30c86a52c7218d402193cd1219193602796390c6a010c35286530db60ca49fa868a8c33013c12a884282f7013cb1c8255141605ea2bdc04f04aa15ec19e947713d6075cb2545cf892a1994312457b809e09542bd85c393c2014cb2542618c6a52343158627003e2512096c04f2c7218d4a79804304aa1a9427285c70b9e0984211842903220d1c0b082a1025a154c25c85c31281173e02782550af64bfc027963909ca183c02186a50542) (ReplayFast.packedGroup 6 0x25cc357881f0f0a1fe400581ed094640e41a840c98a02194c28083330dca18bca1180f513ee14941e286d70b2603222add03906a22fda2aac6dd26f90da62ea9672801f0da4007443d8b9a10f22a5c5d30b9d1516372892c866f1b8c19b45378ba625a2291c0d311b90cbe42490f483b354a419741398272071e0ec81c681b7036c42d400f85da003a286c097109908a607c8228887f041421f44e58ff21434ae184e48a1b2facaa480108a031844357881f0ff2002c02283cb09ca1abc40f87f92b86128a272cb712a922dea251c00b17d6552488a41ed953a07b459981351835122e443801488cb1174795440988122f9a231c2b9024a3d9a226cb3f219e2d02219c6351ed6592c8058095016610943b1927b0d3a01b40db89ea82e705ccb54442f965e5454688442d8a9e3362212c2b900ca0eac6b784ef0945108631a82b90ece460c4468c4e88170ec43218d6e8813433c5f94401aa0e2dea1cbd507072d0f7e68a951b15390f2e59983bf9836545468a439796f6433c5c542e7aa0e2fda149c417002109ee5c18b4723fa2ae20f6c3511835052e4288956819317144a940458c0e183c06481ed008a58342e386310d521a8c1a188d12616052a12ac14f0a6d07b6064960d0016103435a881f0fb20e349808566834f09ecb3940c98192015cb06418b8d620e3c40f41558aaa58ccb1a8a1a8193183c0aa8045079a002c064818b0c1a15a429d86312c1a171c227815b018609547378dd71bfa0a4c15182a5039a4d620c5c04503160f340aa418b8c1e03240aa80450d5220d4b0685c70c62113c29d83950ac2011457b829304a90556b0681690c1a062a064c60f02aa58342068169008a0f3430680c882ab01141a1960d261610340b486a30c1a032435496ab02a9032635788250dfa207c3ec80c882d318c4b06860f0b8e181c227860d05ce05a4151853b0ac209520b4c045023b0e4449d4045808a276cb06811d072e1834206860f0d62209437e881f0fb2069c0b4411d83da5834a978631008a1a8c307929d26161af40dd92c902390e5e31886a3260a07b60f68045072e5834a9781bb0c2a4b24391800924c50e6e83a958e872f1a8c31893cd072e07b6b06840d03d90e5e31880450d465834a978599037618549e692c90012542c42942b58e460ad20bcc8250dfa207c3e08178865b0f04196438d8a9a2fda1c1cb8723fa2af21b1c65310710d765f583578782068a1a3c35118090c0631f8300867f0ae485e433d82b6284c6da43098afa057a180c6a326090116180860f008a0c22180c60d0c1e583430380450ac214ec31885c7089e0a9412a4045808a0b9e31886a30b310b4636f829b8c62487213cc3c104bb1b7c9ba925684ab00446d692c11e7908365f0865b14e5011610680450b8e095412dc4932c4909562e3960d0c620114126c2b913e1088e9c0941e841b5834022805793c2015cb2540458c0e1834022416982d2340a0d3c54d002233445bf89c918c90116b06840d0c62171c02281ed03aa069a0f6c6af103e1f642b341d58926576c17e80d909d2031a0d3c0452c1a062e30786af104a1bf440f87d9081a03220b4cce3258632e2064c54d02d101160d386310b8e58340c58425089e011420686b5103e20943ec87b70dfa07542a680c91e7907562a685c703aa083432188392bb608cc0f6420da37a19bc624850918cd07b60088ead1e7a33dc0f68d0083ab2e045be8b6923022e120d3d60d03161094022856083170114307960d03aa1034357881f0fb254f431885c7089e4a74180818b034e153466c418b8d5e207c3ec818b002215347568f3d199e335c0f6c5eb22b9075623b8560808b252c02240c99a2e33e42208caa808b183c106800b2c1a54f42d2840d0c62171c2eb844f253a5a84073830103da1ad441487a518ae011491090a9248244040ea822708720f741f0892301910116150804483db10340f6420d8016583420684770c62171c227953d041a093435a881f0fb2153464b8ccf0446335a126c18b0d6a207c3ec854d1a2e33e4655822388823bda0c5c6af103e20943e086fd0315083615081ed008b011466c8b052a2a2f9a022c6b510521e9440f87d90f0a0e7c0c0854d15fe2f7c5b98c97199e335c62a8351025e2114220830d008a426a0f6c6b5104a1bf440f87c103161ad441287b7103e1f642a68d031a2e33e465592d92b25062e0c58643138e120c990801083ab0a4c151924124ce089c21c41a78d5e209c3f9853b034e075415082a5002226042a282c7085905e64029649090605e20eac53b00223bdc77f850116cd069e55e8b9f16c224a45b6418f96922af4a868a32831754ac00841798c86271a0b4cc711a3a2e2c66e89c9195d0566357881f0fb2433c584953114f9055631885c7029505363a084ca826f1234076412d857209e40c741298cce1994076411d865e1b0c1b040f58c5e194c28540bb8c0a30d2037c493201a15dc34d86c32bb5013e34d8624808735145988211191900768db82110afa20cc1ef400b809e01bc40b833d00160e3413f911d2652437c89e8117049a096c2e8856d1a81002e021801d00150226686841b19d50076037833d102e1a941cd801d0445002e0378043067a205c3528089001614340aa80f50d4a01bc02186a7067a022440b800b0a1a1a840a6854b067a01bc352820d003b)))) (q (q (ReplayFast.packedGroup 6 0x4e449240f5a21a14b432980f50aaa164419b832301d9102632187e08803124cb1280650d3604e21e5c2b928de49eca52876286bb1a6c2e985d5257a04e421387f086330ae43f08663136900c601881c2859f413404f41d1a1de027e0058045013e03145f28b03265e050466a40c58016011404f81d1059e031418c951506b90efe36d80c886bb345468495130d6608443d288270fe60074acb842e8633011404f81d1059e031435788250dfa207c3ec8b0f25862c94041842f2d520c341828f6b1571031602280c5013e0744605969b0d5e4de44138c1b0afa1fcc1c39597182d09ee1a4836883a30c641ae8045013e545467f82cf008a027c18c83cb077e1b54022809f0d62209437e881f0f0a57ec0e8855104f50f2e18c835d2a2a011404f83bf046a33fa1aec045013e0b3c60d835d182e011404f86b1104a300437e86d503a215445a3435d846a300218cc2cf013e0114599809f008a1ac44128b1d0dfa08d436a8b2f03a2154455c42cf808a031404f8ae9178e5454634429388824aea064c62f29cd027e00582cf0192027c06288ef0d520d0c1e6946f106a0a4c18c8bbf17c62cfc8ea8be6859f032404f834303a20a4c1678319aa0e4cbc0a08b7285270f2c56341d1ac9627844f5946f1ed610fc00d81fb038649ec2c5849711fd04bea3791511ed5032600580c9013e4da411e82432a0e07441e68343002a106c20b8411052651bc9978ab1116e22ecaf78135025d032604f81d1018a005420d8bc115920f34354883517e60c640648bef15e62fb218cc305061a3dac5a04261aa0e2e6a0e8c09f04c24da49978015048608f481c841b082e10441498181135a26a458a812f825e07420d8c6ed036107463768395010e06c6382807f1b2d05662e687f6819308442828818813f027c0ac80c9001606c4a8381d1265e0c641ae9515235a0c147b58b7286bb2c145578f6b060a35f420586fa86332c040a08cd283a30314571951518a906c60628bbf17c62f9c56382110d6220a43d283e1108a0c147b58b3e82e715f41d8886c813f03140ac80c900160054973841d0836104418c86b1104a207437e878f06e20d74a83823d080210240b986b110521e9441387f3104a1bf440f87850e8a518c8d6821128c24c9437986f10dde0ed41d987810e8606c40e8809f0df2129438e964909c216b20b9cab102e62c42204d5070d62207c3c28d0b161a26545c094631ed61bbc1828d7d0f961bec28383b52c1110066338c6d02e62d6a1aec0c50d6220a43d28bc117de2b2410883e1060a3dac204884508990c6606480c502b2005420b801125ce104420d841d184e0c64997835d15b21004108860b027a3112200c60b18810d7611e86b1103e2094414874510061e9461c8ad9042204bca3093250a2a17c42f780690de61e64ab193788633002c5dc8bb51586084409e40c9818a0564064800b0632541c1ae969d0d6220a43d288270fe624645bb801d155d0d76062891916b10c665df8be3158e1ac441388290fe61e9400e8bea84c3433c5fb420d8c220a4a0acc1590016098410642cf97be005420c8401002109861ae8261001608363588015103e1e1418c80110802541c997849f19ba2bfc668820d0dba5434167858d0daa118c93d8a710a6a263224fd51b02822c2450b8aaf0dba157c31a8d730d79100600588ed158e2fac5f08bdf0dba1634b16915f080228f218cc00b083233744bc8bdf19a21b74a8382cf22be2dcc93d88711ed5098600580c50d620054414841b082e00443d2820d0c6a127c99784a305723dac182831907ba0ec40328d6f074e1874b0e86d504c1128e638893918ca287436e82cf0b1a457c29a842c893f002c5fb8bed11e63dac36e82cf22be0c9c216c1290ecd083697380c5008a0834a83932f068e1dfc5bf95ef0dba16348af84018abe14d42dd81290a420f3c36b420d904a1bf41068bc0870b26745a1420d97ee2fcc5a08bed0dba4a444ff91bc82b32464064800b02b2100411a950716e905665f5823517c10326308935d0021031619690cb008a032419680c500160d5c21683c10d5e209437e95130f1a056436f820d070a2c0c32d8a76870b519cb5440c591c203121aed35d1985031606290cb06590c262ca849707090316062835d06124b9ca8d823f14510d768678309a5ce08fc558865b14550316196800b01920d74062820d8d5e209441386fd0fe6127c51e8ac7041a0c24999449f8dbe127c2518a4b2c921d341e0952289474ccc107857d2b2e057c602449f95a22b2c184874c86bb032400586af2aa21844008841706b903165f18acd17de0314522442d95222c9432d8c0a8797541c557432d87960cb402295f887970cb4005804518350cb6196800b031d0f164d9849e868f541c19ed32f17160504560432d91c20e5a0c7cbf7219e2faa0acca99165e543460b40c991c2032492b81590192063c2af8f02831f1abc40f8045001613941e540c9865a0f141ce80c9008a002c35a881f104a1e143ec86fd031e1ad441286fd103e1e14321800b068e19c418284a2831f190cac984f70e6619bc509833d031e10b40508988878b0cb41e285018b2616442518331063e550407644a38782225a1a3c9752c6e0d1a1e2c6e512fd0cb61ce8159808a002c0ac41edaa0e30220acc6af103e1e141e581590ab5032602280c9065a) (ReplayFast.packedGroup 6 0x4ac209813300be1bb437886f30dde1c143a1876d0f7a01fc0d782ad090e360c6c88da5036e188431183e2826f021c0c0849d00a204dc15f80b90866407c11190a8826f014409b837100df06ec03743718d6a207ca49808708b20604305847d08ee0dc45a89507176511de6029507172d0dc635a881d0f1e209437e8371002a365c0258c0316862fe45e188fb14ca46f417c969709aa13ca1b8c6b5103a1e3ca838243047a4cbc1b880151b2e2dfc462807f082604cca58413780a218cc9e786930d1e3c04aab93ed08ee11e4094813688fb002c04241d99fb6076223cc52b266111960db84538292076a226c1fb0406077425c8576885f18cc24684e90985097608c9566810b02141e0825d010903d607f9362810b014407a80850172077421783a3064a54fa217c05101ea021405c8641085d109621296c4886711dc84c442f864a401c1f3839d2aed107601e81aa87c7119ca5a82bd00690e6644681368263053c9a94085873203d431980510bae04c434e868f0f5217542e69671083a0f8cadb8085085e1974133442f854e021c91240858c661a3c20e95b70f520f8c34e95570baa10cc153922508f20214217848d0ec510ce75f9576883b1a74aab85d50ba620843d0841d00b60782217c4c9098611f4ab9441d8baa174c34e8633074e208431184c883db124ca5741318262014407a81ef03da2e6a09bc633296a189415d813683db04c407a805103de07b2208c6330b3e4dcc9d541ef8926576c876895f03dd06d631984932bb606d444682fc836b124c0da8576873303d409880510c661b8c3d495a7073207143088333273224242b48f011dc60a7414882a51d1a3aac6d589b11baa02bc3b192068817119479d413181ea04c402886e5279e1a3428094e92b5a4cdc28e87d28263014407a8131017219044b99577200d071e5fb9507171504c620586e501ea18cc97484110d6a207cae18131038e2e6a208c6e501ea18cc974840b0262071c604440b80a203d4886852d0c7253a4199910f112e1b34057966687df45f43b14397864a55521c1c39d07dd0cf60948d6e81eb09e407a86b5103e1fe40289365086500260dd94712cba002211dc23b0f410cde2eb861282cb4e1425b81da826358bc150889681eb0e5c0c740758c6604a49d540518016074409880f500a201d43589369046e0d5c19b8165265e0504a838b7e82cb209437e8164866f074407a805126d208dc1ab86b1103e1e14a838131070501d6358950726d2207c41282370ff21bf41ab8abd156a233c1ae4051866e01d409886b101ea074419e8051180a1ac441487a5103a1f8c41286fd093a4b9c11b8357178623ec47b8b43252246f417c884507660ed426a80ff042243043ea87eb0f3614442c2864f26562fe21a3c34b0495014641387f3104a1bf4028834702cb05941aec4930c664c4caa1958b09ee041c33786431076456c314859512c50d1e5e48c0f0422005482485b0867b01d409886b1104a1bf40e88ac5159621f45688401154e0be48248014866f0cdca8380f503a20cf49b48237068e2d441abc6330572592c05b80b10a6e025439187cf23062634094848d0c510d1e0e895070c664cbc00a8141081a562c2008b4e867b0744554888108022b6a19bc13100ea03d40e88baf11be2ee419b8b3d08022eca19bc30d17662b0c02891ad176903d6098807503a203d4a839369046e0cf4173c2b91ed6592c29b8095016e1c8c3e780eb087d03d6610891d179a0b9c07a8b4c85cf1ac441286fd103e1fe431981ed05f2124c27b88cf098508d611b812e8263074409882350db60ae4231942507a20f3c2468190846b04c411a889f18110906182888e846b08d4098815f03a108d603a81310dc20ae4abd90c30d2626d20b7c2b9136904e68fe8ae6826305bc09882350d6201d40e8813910521e9441387f317222ad400e8b5c846b01d40e8816f026204e4a8386b1104e532c3f98bc317fe007456541b18d6a207caa38b7e8273508c32995db0d361a5409c8834826305bc0e88609046a06c4308865300221abc40f87d9026106c611a80832a0e005420c8bec82df07440b7852903625164989423b857a1f3a0e7c1ed173506c6358881f0f0a07b45c58ac123fa2d320b7c0110d62207c0b7833d169905bea83954717ed04c629686e10c66119c34581cf08a60a8c5af840d0b5501d60058075026222cc9b4415faa961002098c07502621b7c1e084628263074448e80f58802302203ac1d100ea541c19e95070d6a207c3fc85d9081a057c55a951516fd01d60e88075169a0054206815f168501d607a807502de074435a881f0fb24b9c00a8241047610340af88fb15962fb447b962d082610642a78a43002204c41ce80870361057e1e0925f0dbe457c0af93132a864f3c2ca81070d261a3491d80ec82df07443198c1317ee247435880150832209c206801118121fcc1ae84932626576c0ea895f0a56223203ac1d102de0b9c19e83c124be01d2173d50702df1b940e880f52a324f3c03a82e7169901d637293cf0d1a1a4c31983c1260e5af491d92330da607f4310875b00ea130c0b783ec85cf1a3c0e8863305ce005420c8c090022182c0ea40f581ea0cdc1ab8346866f0d5c5fb80150647106404140f586460744a8280f5068d0c8e0e8950501ea3024b2386912a0a14b437185452a76)) (q (ReplayFast.packedGroup 6 0x5d60ba81d4839f03040e7425588f22d2a0e7cdc716762eb40508cf482eb1a6c34a857311a9047608e828f023a073c1c883432aae43d41dd8174839f0eec1f490f5036606dc9b785670686555c129949b0722002c15e936d0fae125401a828f105e0954b068d41039e34da2b3c29902390fa644d83e882eb20bc1bf817520b6125c3eb455ba0b60a3c83f45518d461b7c9e5454584060bea18cc3cd241e48040db83cb057a0c621e5c4292c190c6631e87e9251e1e82126c5c71fca1a8c20082b90ece589434287cf0e4650bc4f583cb23060c6496f815880af18fc2e389db05725834126962300ad14d617e816e8a5f04447ae452981f603dc8fa452780d2024c26b871c8a3f0b8494f451d8d72132a212c60d0cba109228dd65b084b08bc005826684b71b7c1e0842508c50756319825b03a90dc64f5869d2c49064e36e819283db18cc24981ed21da257c348869b0b3a0dc2235c63d200905be35184010b8e5abc15c8fe50a6e1f3c391830313d6460c0b792df298911a6372890a84e7171c12d405b88be49fa012d1e901f6089c0058e5b08d657fc8f782ef024217a42fa85fd04e64d2c3819391030247ac02d802501d211a2090c46b290d016e07d80731cb658549c891e303023dfcb32805b0bc2275200dc01b024114568518f6908be429a288c06300d24062280c4e109be4a5a08ac11527c913ce12e82a689cb023cb0443e9872220bc27283bb051e0fa2272c391121913468f68a34896f00bc00d826687d31b941c883e8896b24f435044a3a6de350214fc29f0bcd127e20682372c1912462e395da89032ccc2408c1a868b108c21483448903050468a407b8ba622f403d447f9a32050459a44799712050455f40b1816204321e1c419078511de20c8bde88a70d0ca37443380aa583a218d2fb20e613221e1d68d0021059e3548166804f3f2c83e91c523e2009c8fc4339993a352c5c78cc885fb0d0c1e6946e850b0a146ac42ad8c66392424982ac856f0f0cb55425d80b2099a0f8c63309264c4c28d82fd0d36403472481fd0809069e1a181a68373476419c41b5856e076205bc0b7084e07c20d1c419082e3152016c019005a10c4ac540c98db6194c06488350da2080c4904167879a2bda03fc1b908a5017e0288167034611f4005805f036a01fc1cf85290a5a28349fa407f80a211f4010805f036a19ec9fa868f00fd068e02f81b50a62147c29686db283a068c349898c836b11f4005825d00be06d41cf86110c6656a450043658546405212ec1b500be01442eb86e10b8227f4a8286331402119409884770d261a3c1f180af06c906d60da825c871710c4b3a935284bb09742b4847d06d3002ca5d4365a1c620fa12ec25d06ca0a94781436580be06d412e838b0302002c02881c50bae04c41b284310066119c30a82670cf20994a458f531d1a3d34736911b1b550d96028813100be06d412e838b0c66562c98984c308ca124497d803506ca1c8c14e829106d10e2e36d80c905030a84781425d8ac206d6308805e82fb02e4a4c825d03b904de05a900280bf01440b3847d001604dc1cf81b51e02014402f817d00220cdc31986af104a1bf4219859d050243b41c5443380a211f402f813700160e7c0be85d7036a16f423b8433114d11de31984c7099607842489674886711f40058137073e06d48f5805f02fa004402885a5038a55cc807901f081a211c97242818b9a18cca0884f70cde190cb0b94b5096a0aec0ee81b30eb506d60be81370ac905f6305847d001604dc1cf8f0300be05f435681b508fa5464028861f026e002c31982810d6e11dc05a823b0e4603ac35092e1086511deb1881e1084e2752140c05f0a4e014423e861f073e1694319849d038a170435e8a97280a0a020bec05f08fa002c09b852700a2187c1cf85a50c6612740e286dd0aaa17040be940505021af21b8c633098e1894a1480af10c10a0622c8efd1cb63bd470a80ff09a2079c28887d10eaa086c0c3847f1b2906d602f95190a4e014430f86330d3a175435a881f0ff217642069631098602d43118035036e0eb209bc05f00a2175c1b881370926546430a82810a3a14bc19b85cd08ee585c0da858f11190a06249863305010e2e35a881f0716301420c95c3170d11de31994112d4a10f42328491057a04c401a413786e20044005813686e3182c1b8438b8d6a207c3ec838b2a0e30121b8c05f0d6a207c3fc8527288a021c2af861f06e110ce03683e327de08ea1b8d40511510ab6240862480bf002c02f41ef892200d20d8d2c9086106be03781b080bf11f402f839f12190666b6282992c95059e05c92e7046e592a02fc18108fa01440e2805f0dce059c15f80b925c607bc0d78dc5097606646ca41ef9e02375415284bb1b55059e02f805102ce06c60f6869b03dd059e0e7805f8c6601442eb805f251a059c05c86130cbe447c23381e10292053c01a4199833252620b3c5d700be004431981370926059a09bc6b5103e551c0d8950717d9017e028813700be0a744dc41af8336526202fc05100be01be319806f25d207b202fc0870d6a207c877805f292501fe098846507c5017e22c818100a211f435a88250dfa18cc00a840d08ee562c02f8b4317862fb494891bd1ace0ec432180b508ce08ea02fc63300a20054206958b009612740e29507047a4cbc5bf88c51182) (q (ReplayFast.packedGroup 6 0x4d0a078d46f057235bc03281250a6e1a641d594a509de1f4c976850c819718d415c8d6f00ca04947df84ef01b24bb416b40bd83820e02052c135041e40a2039c05b1a32444c54f839d24ae3562030c1af1a71016e0058c1c804f03dc9f840258bca10aa00bc845168d003e5e28c0f061a2d12002c09105d500061ce8333002e1164030800105320a3c1518b27245a46e47e48025238500061518333073a005c22c8061000213c4abf8072800300041dd8017073a0ccc198845900c20a3c5e78c510a222d7c00083e5040606040e283d929d2009c3eb86cd033e1334052945b05de003c9e595b72cea130428a81dd011a03cc1d083ff25de1ab42b085e90b4a02f49f8875503ce00147cd400f8856178c2cc856080030ccc1ce801708b201840c081c507b2032c26684f109ea003c03180f700b607a410c81ab0e9e00043fa82f10149016e00780cb09e20e74199801708b2018402d9280801f0e7480a80cb09e20f641ce800f09ea03d407f8181038a07a499e874f0a22408c80d80f128ad03d61ce8333002e1164030901c81e30bbc178828f1fdd032e18f8331073a005c22c82072c5e0424100856103490296951902308be4a62030c4e700c258bcb584017873a0cc418f8333002e192427380612c5e4bc42a080870e0208049364061a9d2192a00bc061002e0e741518fc880c3005c1ce806105464064a74807280c3018400b800f073a06040e28331063e0ccc1ec80a501ea322406587b10f661d5499f80f1267a07a41b240f58546408c2f5828f1fd9032e1018333063e0cc41ce800f00c202941fb8017030207141ec8c890f621ecc3aa933f019603c499e81e70546009c7cd40f1a03a4a8c1468297247e55e490f40cb83020d9c065933d203a4a8c146934f247d032e1b380cb03ce09dc1518f9b06f63fb2052c0a50bd232243d687bb01e21b3404a966681e3029427a84d707ee081c1f586b928222234a09848503fa12740ee965d29a10296a4b93fb040d01ce007839d064a0cc427887d7040607f410083eb034a236435c81dd0f925272030c017001e0e74a1a401780c2005c039811d004f502c3df401780c201cc007839d038a067c00b80f701e203ec07a9209210a02540eb87d7234213c427a920324220fdc013873f0f59009eb03828f2399005e1ce8073033e01840078181038a0cc404087050e22005c01380a5012e075c3eb86cd029213c48f38115298247a208ad081000e0a3c83b40a5804e060404087050e221c0c00781c5014a05d40d68fb9022906b68d094c120e105d61ce91e6814b009c0c080810e061cf4030800f038a02543eb84cd09e202948cf81ad226d0296192839d00e6067c0a78331017e060404087030f4e479424e95cc804f060404087090eaa0e740e283d904324dac0f29121030202043848755038a0f649b580170e0a1c441ce8073033e01840078331012e075c3eb86cd09e245ac013906f20d2001c1479060804f00e405284a122d9005e0c080810e121d543828711073a01cc0cf8061001e0714198831f07b258bc103810909e213d400b902103ae009c9b581e920ca45d4a609176804f009c0f99137022b44e4a60905e804f01cc1478026802f0e74103831f00c20cc4b17810909ea13c4266818101021c243aa87050e221c0c3d38073033e003c0e283d90432005c0eb8149022a47cc8f891f520fa0fdc25084848293482c8458039297e484208ac06305e256bca2b9082802f06040e283d9073a081c18f8061066258bc08484f509e2003c00b828f02290186039800f073a06040e2832506620f6407481e3040607f4100820707d6069446c86b903ba02fc26187c900c202043848755043247841ec80810e121d5410c87030f561c1c031831f0666052489b87b5227244d4b048c890c0244fa0a4c3d901021c243aa82190e061cf40d69198802f005c030c0f701f647a200bc0810e121c1c3aa821923c20bb41fa91370a4e44d2007c39d03020714192833106660f6404d84ed0fae078c10181fd040258bc10381dd03b6597405f94e509c605240078073034a0a6414780170ac2182c2388265292e123c01a822500c204540ba83f5243610748f0417581ee14a407d87192341045608a80f701f6473208ac06301021c243838755043247148e6919709ca474a030c0f501021c243aa8061043244aa07ac0f701f644e2030d173228645a40119166802f01cc22c92fb00c2005c4e2969f06bd003e151800e810b311c0428c42801f0f6419981c5073a026c27687d703c6080c0fe82012c5e0774271828f030203d40ba8f9b022a3eb47da8fb1267a003c3a94115822a4cf47e595d31f8505d67fb902b1f4a574c7de40f5873a026c27687d704020f64199820303fa58bc0ee84e3051e060480e81c505323f7c7ec8f931f5e03d47e04115822a1d4208ec17526de094c482811d07220eec1f583e70d720c140e786b1104a1bf414790cd0c4a190c3388d3e839f094c251817587220eec1f3839107d23c1c9b6817506620d0caab8253023a0e44a4d82bb21c6185c1bf81ce82eb0cc408e83432aae094ca4d82bb26da05d4871861706fe0a64196437f8c66031a0bac39121ea0eec14c828f013e0dfc0ba905a87d30a642be90f507760fa404f855b02eb04741c88253118e24140ba43e98afa04741c88253118e24149b68d41039e) (ReplayFast.packedGroup 6 0x54c5668c13168a2ffc1068be3008a440c050829d1b8d083610682b683431ac440f88250ede1bf40c6d2dd031a46f20a9c153181e06846098363084a5834106c40d0dfe05a20d0c153181e302c00a81a100be08345f14153838a084c6068b4511fa2404358882510521bf43d2815318160cc45e29697237a4a4417c88450c8a0ec40f480ff17fe563c9f881bb2762046c0c0931c82a7171c3518c1317fe01bc0228c1312062ffc30a81bb1016076c118965b02a5084e30486071816084c23e8bc500be2f8c5da8b450bd223f44808c0f001e4a443e58d7d07660ed427c85072b45084e609827f0c1616041e692fb04250c3e04e851c8537197c23340c5a1de03120fdc3311821074e3199311020e550a0d0cc1311a22ffa0afc25100ad045600581148287057c2c686dd0285057e36e915f0342564ca81815f0dba0a6c0e941a18b1a0e1cac995030dba068436b86971fae0e8c0fd8839079e148430942d98d46184a138d1df00a255620ebc1290ab105fe24e80c482ab0d64523815502fe0c3a0aaca4f061e075c51c8a4d0666291c3078a3b0d6a09c440e88290fc61e941af8a4902aa0f844e686dd14821594ac1932a82ab293c18781d7147229341998a4704e228fc35a881f0fb20b64186960d144a09cc0aa435f949e0c3c1378a42861f0c3c523835986662932187ca4d147a28fc357881f0fb24b0c1874155881a0552199c3311486293c1998a4b03ae28f49ae861114750cce51c8359144a0ccc1868a3d002a41243e54359949e0bf402f8a3d0667293400a841b147d0cc608e847c861f183c51d42d9861a096451242718d6a209437e82710c8612445214271a99e28948de8a3902ff1544527415f8a720f1a05ec5c90bcd02ae0af80ab0dc206bc36d8639092602f44af817e835b014c02a9476817b02ac37086db2a9618e424980bd1076257c15e867f0a4620fa0cac1ed035d02ae05580bc81df06540d640c78d7a1a4c1d340bd8c72124c187966d2c9a18a405e81bf0cae20fc490806a8157124c31c86bd013218e434886930d1a25742b980ab018e131a055c6910ae625743468693013202ac063c52d124248ec20240ab8d2252bc35285790382577c0af86f50746026431c866b093a031c26180ef020a02ac34595ff057a00d41f8827105b20cc403180791bce37dc6f68df91be6117c1718093099e07a428943319b4e364c6cc8da31b3e024c2678069040d0b66381870b0f4e1e042438edb10363c42138cddf1b0a39a47358e6500765844138848682bf057ca8f888305b2100217dcc951a9a084459d415f8db61b840af40eb8852108c31e86a30d7a06bc0dd872312b21b7498b83ad01d6113417d432d911a1f8210bc57125bd05ae10b816b0b610c7ea67814884c7096402b422fabe201120c9cc0501cf3084073831f008a09645a4831f01ce18c4117858d0b8e2fcc5f380450326438456891032b0a02846da8a130dfe10546eb855f002108be073831f008a08dc5f3891104a22d241319401055208bc198885d295e0cb2198cb49063e039c022823717ce016402a8a05065b1abc568881f0142512a131c483063e303c5f98be7255e004430780e684a3171cb12825104c654e424c8034863f039c5f98c21056e0bae20686fe856f01bc16940e7856e303c0738c05182e2fcc357881f0fb254740f68be6856f039c6028c1717e61abc40f87d92a3a2f9c2d281ae81cf301415b8bc9182e2fcc357881f0fb254745f388270fe62b442a6840d01ce303c48f90da81cf305c5f986af103e1f64804801115a254c45258c050abe039c61042b785d60adc60242eb982e2fcc357881f0fb2153ca8e8be700be284c1c9925718410ade5f98c170d5e207c3ec82b72a3a06bc5f342b798422fcc60b86af103e1f64a8e8be700be0adc60242ad8a76374a151c211212e1ad41d896a7104d075e1518a4a82af014c08c81d702ad0a8e15686a907a60a8c42b80c885470a8c156ca4d00be183452342a38cfa0c1436d880d2ad2293451c83b10df50a667ee91b684ef0f4cad9863907aa12fa132cb1b08822bea126c02b0132006404d82670c6a18aa10cc033003e099a107c237290505a60058bef1a1a05a45c0820f1a12413402b420f8432343423e820e843305a45c082fd1a1d05a610c8c67023a343410c8c671a1e1b7c0058bef08fa4da468482370d464f3c0b442199a1a002c5f782191a160c34b44824d2a0e3422126cd0d10720aa467e8491008a08dca16834e8433002c5f783d9041e1834684420f99fa343c8838b8105fa343409a8050840f206c07e8778840323a413241e58c1210d20e7c609133506d61ac8658835b045cab341a580c607ac26996b30e0e4e4a0bace3d055904d60dd82b90269052612c8044824b18d416e93d7016606d208acd1b1926307c59b90311a9503ee17d88610b4503d67f08c1e80e7276c126405b8016307402d8d1908fe53fa030c2a11b8d016e02d80731a7218540dd8061175204946a781151aae08fc07a83b112b2177cb2d92c91d01018607d806080e701cc15c8d39037604d6b6a8dce824b03ec092806119e104960058c1d022a355c4ed8ba900e6324407d8d490a0a4c343c4839b1a7104566ac86db022a547c6a741158db618bc35e800b0ca61a3c1b98767084a528c6b140fb9a72064c6ac40f5869a01cc6488ba92946))))) (q (q (q (ReplayFast.packedGroup 6 0x22eca3a8879032a23120bac8c5103e1f040ba88b528da23240a188da82eb1a8c9e786df11b5003e0ba800b001d05d61b0847d103e1dbc0468091059a08dc0ba822f0ede024404682cd046e0d843c2839b013d08be40f876f01220234166823706c211f43a2808f045e065444c9475133108be319881f0b8e179c206947b04f226b20bac361138618c42e385e705d62642007c36108fa207c3b7808d0122241c57085c70cd6209437e8361008a181c11788e711f61244321866f0a12003c372814302e905be08e80eb87ce03ac4578361011e023404895071286101440f87450ede0b3411b8045126e51d449f8195110903ae07582fd12a103ae1f383610116023c046809102de22bc6e0894328ba1d1c3b882cd046e0114b06893728ea2214075893e82df022c204894313b605bc0af893e88130d840288135127d101635a836087ab002c45543c7801623c21b0c3c7129a10145048361114a0234048840911ae267c3ba874b07a910264e784051412022c049808d08121d243e28a0f0802050c4c5946b13c910261b088a507ab023c04683d4880b273c1b088a5078e253420289e528c202ac20489f30c6e262c3a487c50ee60d844528093011a02440af85c711ae0b3482790f888130d8445283c7129a10144f294610156262c3a487c50126023425684170c2225ba1eac9a728ea0f52202c9cf0286283a1b0c9cf06c224bc4688a0e86c30d841ea43ef888e04b21b0c9cf069a0aac1e38367011e024c04881bb1c8a38dc71f8621057a083403f965d06c10fae30689a287d327ac15c834b07560f440eb43e78016238a0a8c1512c490f9631a82b907dd0f1e4e783c7141d0d960dd808b011e024c04680910dc61e4c87b86931c6a390c6db84ed06ca188408281070a150f560058914878f1b7c00583c12d260f1c45281bb295e202c1d586210da50f1e48a808f011a427c4d34337857218d4032837112d618a2099c05f026605a40238c9b002904ce02380112d1e017c0f883c7066e0f5411b936902650f5648c8b72866f07c41e3804700be325c1ea85e9066d0f5602f86b3104a1bf45b98cd72c86336428484090cdd0f1e9ae8011008f11f4023805f03e20f1c5ac968316b50f1e02f805108fa0f1c09a8c56878f014423e9683026a31920ecc00b178105ae0f88b908267002c5ef404780a211f40f8800b008e005497394cb083608dc099932f025605acac78b7e82d704d41878d0682672d0409a8bec808f002c0ec805f0d6a20a43d288270fe6207c3ec878508b201440f883c716ee22d45b98b3f2a36277c0b5834f0a9a28a40238133047a104c04389ed16ea365c3968dac878f017c028847d026a2f841ddc051209a0c3e15c86351ed6592c0978341060a0414059834b0df6075c1d894c283b3017c028847d03e22dec09a8ce6824b447c092865d03b107c60059507061e07c456a8bf70d5e207c3ec8c092a3a06bc5f543b3a5ce017c11f800b031e0c3ea83830e874319bc9b385a8864318cc26184cb016a07ba187c6b5103e209437e876f0662002c00a840d06422f0c1d08be100be1aa4afe920106660aa417c899d133e13dc18743a180160e1e8678bec8643002c1d98331032a0c845df90cf17810c861d086b5104a1bf41d9800b032a20a43d288270fe60eec0c98387284615f42cb85950b5213dc19083be87774a4417c88450762141410a88ed2b1e055430a814f04750ece35a88250dfa002c0f88acb002a4b9c2068237073e027a1d0c00b2a0e03c20f8c1c500a2541c9738237013e005420681f1001603c4a6586b1104a1bf41cf95fd023a0ccc2c18bc2873f02ac1ae833283e3002c0e28015081a027c5fb84190022182c60480ab03e10e4e6fc8de70cda380a1c0cc1717f62fc40538be486ff18e49bb437b8132026c06f80e129010ac65838c5f042233aa018c3cf05621f3c01883aa856b0ad401a41ef813607ba1b9cc931a96410c59b43658ec60ea2052c0a10149019e0338f7c819b190c066436385223db21afc00b06650d6614e960c85eb0f1c07686d305ea1a2a0c1c1831422289c1088a2e8307060c5298aaa867f06dc29b93cf00da18cc3e7896b0c4d0c060f584e10e610836005839e836b4134022407380e60c04106415faa5e057a0d3c5d5034d046e08d81b48667064c60f42dd8cc2586215bc03d27190536ac5814c82a317340a840a3807a028c28f4153aa2a05a2078cc1102a60adc23e8c0b067e003a065c0f101950ade0a9936d001d07ee1e4845282a7304c0078c1102d21ac440f87f902a62f8ca9081491815054e60886b1103e1fe40a98c0f001e18ec48182b7299e02e4605832905ba017c11b81fa856f2f146088153181e240c35888290f4a0adc9188c0a856f0144354827787a6084e41a9151019107ee1e986a90bba10343298835019209dc1ea848d0639054e0a98bd7001e07ec605821317c6003c481840117fd084e28184172a9224ac3ff87f90c861f1c40886750c6a0ae418286292d8a120c04e84a883f7084c5f181fb1821084e0078903041b533c29a415382a6183c60541fb801e12740a44153801e304435892e7103e08dc3fc835717c654840b4400f9822304c0a9820d181601443548b450426303c0fd86b1002a4b9c5e2800f081a08dc4ce87cb17fe027c35c84f72621084e6098153041a302cafe8050841b) (ReplayFast.packedGroup 6 0x8544378a2d010e0e5480a4175ac9219bc5ba84f7064105be0078b910d62209c3f988251006207c3c288c102222ad40bf821128c65454b37841f07e617b2073d4cb07c20f7400781e9118235f43e582f109aa03fc390871f0f321d541dc836701ce546c5bf4149a19e2dfa0a2c10b02220044307810b028a34d4358881f0216432c5458f8d19fd0516129847d0227441c5cc41118016301c5ea81110c1e0cc460041118016301c5ea8bc302260c345a1860f18020bf408841138016301c358881f0fb22f546be860f1802044c5a1814517c2051e17e805e828b002ca8e8bec82271ac441487a50c86002c5e181f107ba1b741d895690223017c1c38be0821703ac6a040f3a88e207a075c0f301d634dc085860f197903ae13080eb1a6e341c08894cf2a2a2c8a088c0eb029234da085cd41001e002c60486b510521e9441286fd02223204085818113a603ac69b86070c1a34ec6838d3f2a2a2c8c18f8b9b061a493c17c88452d2e1bec07f84fd15ad0446085811d0d6a207c0888113046e1f644eb847d1a6e01141e58d07008a18f423287e9291e179a089c00b26d23022088c00b18122c8ca8a8d06821735040058a8f1812546c68340eb9a0e002c6a08c0901d6541c5cd8015265e106c095949919cd03ce0058c0881d7341c5918c0902824cbc6a040798d6e0fb49ed40678bf2184a020d4bd06b64d1a002c189000a07ac0e680f300f21c243aa821b0b4e1c0c3d387950ed201040d583d90e0e12ec15f806302260444a218067021605140b78e3b028e03ac3108edd09b212241f883f708ae3b620a3c79505da0fd41dc81471c2505be3ca82f71c8e0a2c75482ed07ea0ee40ef814786ce52820a2c1eb01e6073425d80790e0601040d583d90e121d5410d85a7000a044c088944300ce0afc77f82f71d9d042e15f814505ee042c77f41459d6a0ba4b0083b9055e13741b3822504563b647af80ea82170afc17b8ec1058a0a5474540678ed20afc7858eed1c9a019c76582c505d23a4c157828304563aca033c00f012e3d4408582f305163acc03383f5099a077c0fc80ec8223003c0898005039a01e4384875503d603cc10d87030e5612ec02081ab00c604441618307271a50ec2bf8765028a05bc0a38e4d07463c7a0b7cebb1d8a38dc0b78e0e828f188478983a31c8905167858eb70c423bea088c00503d6073407980790e121d5410d85a7097601040d583d9057e044477f8ecf05ee3c2a088c1eb039a03cc03c87090eaa086c25d804103560f743cf87e50f221e743ec876f022600142d387050e221c5c39387030fce4d2c39583d9057e05d40bb811103fa3c5c17b8f1e8223003c0e680410222051c0a293f70a9a103ca6f41fd801e0afc1b79339059209d4a1880cf0b1215742208443287e043c0ef83752c09077e71882f71c4d05de7698e3b27ba0e8c75a4175857e0db429780eb05163b947098ed31c7605be1ba819703fe05da075ce991d520bdc7594005801e07ac0e680f300f21c0c395804103561c1c03184e1000a0c04ad782ef05e20f743cf879102260db429780eb02de3ab474f8e0d032e4d820b7c16f02ea0a2c75a417587460a2c71d416f85163b4a075ceef1d6e0e8c71f40e7826601442d293888127024c5308aa501ce0b4454d40e78126298400581550bae2a9436f80e70782118c26891df2a21039e552809314c2175c005815510e6031c2689482818f0f0436f825b05723d9c6b780ad075607f4094409381262a3205cc49f1f51024e5438aa502862a5400581550ac6024c55283d911a20da2049ca2102b63eea048cbe915a602845a5400f86c2003c4a3408f86ae0b9a046d4db03bd022e319848d085e189202bd0e5013d003e04580570126003c4bb84011322003e02b80930e8a023c0468091001e031c00588fb28ea0ae444880b92a7e0a8484a400f811e1d1400783d9011a25f400588eb28ea04d444540c781161002049c093018e039c0b7808f011a003c3b78091133e08dc00587850e8a03ac475897d28ea0d548d7888a81d7093c12f808f0e8a022c046860d1396243c249885d28ea52bc45040e781261dbc007808d012222ec4cf83ea81271dbc0468091012603ac049876f001e0d84046809102de25944cf800b11d623ec05580e682df22d41ea808f118a1d140469475032a21e2063c74506c2023c0468045001608bc3b7800f011a02444cf838f07d5024e3b7800f011a02444668983133e270c05589ee80af1f043b78361001e024c0468091093a015c063816f008a23344cf82cb13de12ac18284f7077e27e20b7c7850ede08dc0ba800b069e22aa063c49d02de08dc063416f801e0f641b08045013e04d44e140c7893a1e14005834f0116241c12888fa80af1f041b08365018e015c09940eb917625941e340c78f820d941b083c7135a541c17e88ba80af26b40a18990801f0d8435880eb103e003c02b80c702de002c3a282cd05550d96049808d28f90b3619883608557023c0468907133251d444c82ab06c905be1b089c3120a11f2063c361066227ba02bc00b103e1e143a2860d06c2023c046890f069e08dc0228469134651d44e581af1141003e075836102de11f400780570dbe0afc7b783c10572031a02bc36108fa27e4005891b001e207c3c290e500ad05d604680910599003e1b0847d001e05d4466422f9156)) (q (ReplayFast.packedGroup 6 0x1a34005808701a2004424595c301fe0052043c057028608ca041c05702861aa402f8cfe80af1aa4041813300ae029c043824319fd021e04180570d5e207c3c286a9010e04cc053834f046e027c4058cfe814f020c04381b50d52020c13c860d00ae068c0b482431a061abc41387f3104a1bf405385b105f208445bf94cf1615029e2848030810f020c13c80570d5e1aa40d1816902661a540058bf10c1a0ccc0438bdf04862fb2043c8250dfa14140bc82f9081a58a45a040578d52020c09982790d4e002c05380870cd61abc41288270dfa1fcc11c805701e230545e38be52c925aa43a695970702190c182830d0afa5a6c0188125168d015e0418239010e1abc40f87850cd6029c02b880b01a908e60418279010e1abc40f80a7047229a4022823700161abc41286fd103e1dbc34a8bbf0dfe06342069629167d021e35480830266021c13c800b032603c43068c01178e1abc41388290fe61e94405801d159d021e04186a90266029c357881f0f0a1f6411c80871016015a043cce12586021a11cc0830d5e207c34a86310481029e35480830266029c3198695001608e43068333128e09063c287d90a9a413c1a7423984861a349af8d32814f090c33580a701ab08e401840a781061abc40f87d9291e18cc12186950bce1a9c34a803108b215845e88089847a0a7457c408384a2090c041816919d60224b418d448113020c0448d4b19d634940b486a700b6183c0538cc08113020c044860d1a8902260418ceb02d20904044951d0fba1ff4adf85b71741020e06a860d01060354353805b0d2a194c317862509d618442b0842b0022131414940d584820944129825b0226202c1308ced16f203545834261ad064004598425b8482344c08991071711044e34a86990225094e30785610a760ce47a7408384a233ec66f8083082a094c008408399be1a5412d8d290c1a194c3178d270c4a120c7c3808284b7153466f86970fba1f643e287ef100a24cc3a6425399be106c3078d2684a3341469082511a6a1a9c02d860f0ac22f44537803084a3004c018424180162fd41208c192d062fa460382438d2a1a5caed86c91c91090600586a70c1e2ff402d856117a229bc5ed4113a8de1b2c3b340e9822634d203ac0e900e908f6318829e84731164977423388b200c20b0c3ff02c100060008382845f08bc0ec82fd18e107661198c6916b631bca8381d884674b54637823900162f04321823318d24134022849118c908e6637823318d2183c624915d18c508ce638800b178208bc637950705fa2d6a117cc6f0347068c1178c688347090462486b1103e1fe402f81a30bb108be13181d918e2090c02f8c69045e31b42e382331afa190caed8c648467090c02f8c69045e09046248c6d047a31ac9b482372c1a2d6c35888250dfa0b1c1198509047205a2119c5c70c66113c3378643138e20e4a4284b10466424c2f590b08487090462486b1103e1fe462a954918d2002c022904d178108f6303823c8483183c11ecc7118de31a4099823982863192117c60d18d2319463786b1103e1fe43088c492a9202ac62a407780ee0112115c27f2212232a103c561177905261dc87990291003e0078206804f003c013421b801e0ada0fec00f269907e6007919c83c3003c40440fd801e03f20efc00f0e6106e600789e68357003c9c64183801e21ba0bfc00f2ba1000e007800282ef003c3754175801e55f20b7c00f29bd05ae007871c8293003c3904147801e20b2097cf7f033e024a096c18303e2276207fc41708ed00c60858031010e020c69e40b78142411a043c083016e094c23e8d330aa2021a066ccff2a2a2c72065c16b1a5902de42080cb016e004430881471a6502de05b80cb8022183c0654087808a08dc00580868197002c30880c7980a2e5ca838d32816f02dc00582fd025a30146998c7d29960eea05bc045046e002c0968087a6d23012018c8410061011e36e95b08063042c04380cb018e04440088047019a413400586dd006203fc7cf82fd041a592c7b580d1020a1a3c780847b0aaa10b2018c6dd013e014405b8379241e432401889b71ee903fe36e94e9276e146427b87cb060a0acc9eb40cd98f24da4a65823706ae0c3c04f40478222011c69680cd19c209048ed40cda09a0d5a023c01105fa011a063c66b0782497c06340cb810e042c06689d10cd6031e1e080c70396032a066c10b1976021c0888c7f01fe08dc3078d3505723dac182814910021fe43d28811025e19c434e80cc82930d5c67295211a0903fe1a7860f2a1e34d2043c10b010e32ec30780fe828b36a496e40ff973204448838d34810f042c0a28111010e541c00880ff0c86183c63c830d1af903fe07383cd240255a430786dd2a0e19ac63c8d2d061a532c9978845256a04ac1088a8b163a0e5415d81b91d9d039ea83860f18f230f4007830d2a0e26fc9b486fb265e1ac46be87cb04720bc41da812b103e20a426a876f0f4a211407f87210eda0abc4cf809d039a078458e408796d6021c3078b92810f042c088814516ba039c043805f02922dd2043c6b1104a200c3548343079a021c36e95690c8605bc9d6917082df09a413f85ef1729021e00783cd06861aa45b586b1104e1fcc41286fd06160c440889369047a090c11b8b910c162e5400a840d034e05bc1d481b702ea1914b3783db0416) (q (ReplayFast.packedGroup 6 0x2b3c0378bc680eb09e40158019001605a41178b0f042201be00e85b10a1257ea023c01f0032197cab7860b0022277c0a0804705fa2ae2023c01904f22ba40158b250d6220a43d288250dfa207c3ec80570016493c96195fb04ee2c0a00fc01f003201449b48237013e09bc066401f801609e400c8051005603c4b4d8bc7212e05cc9bc4019803201bc01880190c66007c045802b00ae11649468047011a181c03a408d88b2006400f808b0056023414d81b105360b742e68633251a02b498b83990a860f4441084ca815b0d24b6b408d88b2011c02b808b003e0064319802b251a01d631992250c261a8c2f3890b0796108c11d86c5138e0f8c25c808c808f006400f802b0116025402b800b0462596c13385c70d4618cc94681dd03b602bca6d80750a8600d421183208033011c05685e5015a171c015808b0c620064307854b047a181c0088455040d006602b800b012a011c00c801f015a1a8c2e3893529b6076a056c01f008e08c404a800b1d7e097450280fa808f007c023802b0266002c02286af103e1f640ed812b265e153c5f8401f815a007c05a825f008902d600f81bb01f5007e056802b0116015c32e83cb016a007c213838a816b19741e580b50c6606cc07f80c70cce197c06540ff8c660e8c1e7843d0197053430940c78c66132424681b30376166c36c40ad836606dc0dd8097008e022c13c805700da02b41f1865f025202bc063823305b102b60568097036e01b40dd808b0056015c07d86a30c1e24d429d8011019608f414e80ff074a129ca0040ff811600ac02b8403040d032e35183ff074a0ff2056c1bb008e09e405680cb01f7011c0158133006233fcb428ce0819709e401580470266022c0568097036e01b40d9805707c6197c09480af018e032c112827b051e02bc24e82911d9a371421c8e7a819702bc31981ef098e14ac30940c78c6606dc04b833f057a0e940b08034815b025c0db806d0d4618c402285e7067e108c15e83a30f41025615c8635012a0b6cb62832704ae02b41b8809b07d102b615c8635012a0b6c12b96c5064e025c0634095812a02b405983e9018f06dc0d981d6814f340c018924f16fd022e02b86db0ca61b4441a820328464fa404581bb286603b412283bf020e0772045c279008e022c13c802b0266183402b86db0ca61b442be883507621ac441387f3019616a427b83bf060a1bec63c408b826a0fba023d5fd079a0bf4468808b00561ac441387f3104a1bf402b800b0196031c02380308117480415d808b008a0a2414e8166811718c42e386a324020af490781b706864fb48c583cd00ae002c18c8813011603b405781612aee04c411d408380ae551c0b480478a120e82015c1430062116436e80472b6200ac0e58612808f050c13c8057006203ec358881f0106011cb6f80a72a8e2e4a053c27902861ac436e9507133a31e2023c6dd0286002c023408384f2050c04180fb0d621b7405340fb8056002c0a196df018d020e1e68343241e1b74864857d02861ac440f87d9010603ec015800b0062031c68192c31216338a07dc0570dba1ac440e87e3028609e44ce803118e64cac1158c7a810700c45bf92c320122dd44858b92808f0e145e1402b8056015caf486dd0286194c41a94230c5e03fc368817b0b260e8c07d824513ed00ae02395fd0055011e02b86dd005609e402383cd0da6190c35888250dfa050c041822f16fe46f46814111956246f458840838106183c01586dd008e002c864857d0c0e1ac440e87e302860444092951500622c5c9958b1e824b1ac400582790dba050c02b8333133a2f0a088cb432a2a2aec559932b1559020e0058143010603346004083808e00ac35886dd0286020c32183cd2ad1020e13c800b104a1bf4aa88031018e106433892cb045d00ae015808281ff18cc36e86530a5a0dfc2aa833505e900ae015800b0b8e1834319814301fe064c357881f0482340a07fc0470dba050c13c805700161ac440f878501fe04444ce8b432a2a2ad2088c139178503fe0a180470dba09e4053c057034626745bf402b813e08dc0058279008e050c167802b014e01440058c0080570b3c04f804701fe0de40a1802a81ff08dc0a182790016029e30680ff066500ae00584b70386483a00cc02b003254bc133404785fa011a043c54d045d011e023808380a2002c0a18c0100a2050c06640578226021c13c80570286029c0058083022218340228125066503fe07f8bc28223021c02b8143014e002c041817906661ac440f8be102224efc60041798c5e087402b4083814e015c04181430016301a041c057014e050c354800b0106017c6004083801609e402b86dd0106029c30683330286062cad88125978608dc07fc1a11685029e34680570dba4f3c02b86dd0d1a034405380870106015c0a193690d5e207c3ec80ff19c24b0c01840ff847e433c5ba40a7836a021e02b80870c620872043c0570dba1a5404386530c5e1894053852d091a4fcc9be8190814f021c30886a7010e18bc34a86530c4a13ac053805b0022131421584411e45021e04392ee814f015c0a18d208107015c0a18d05014e020c306800b0d5209e40d18125008a08dc07f412580ae252c04140ff8d62207c412876f0dfa03569b48b41031a0cca053c057008e020e02b81431a0a015c0a18cff0d5e207c04180570dba) (ReplayFast.packedGroup 6 0x8c0b783671eae043c9fd8f5309ba58140b5940f02da38a2001cd730d46184c0018087009615f40028d5d000e01bc2f480672d9a0a9c73d8e5b1d9a1a0478493a105fe00f407b81eb05ca1404135801d0355019e037829100ee019c73b8e571dd63a5c70884e12692051a033c06301f2019c7278e911cea38240f584e103be05d40c3939c80cf019c2708d7680cf03e40338e511c0a07d40bf406781f207ac0bf8eb11c160b940a34003810e012c0028d5d000e01bc27493ef189613a49f786a30d4a019c2fd8561011a000c0cb93d502ca09c46af400389d24fbc2f4830300de1a4c2b2818111620f5c4da83a303c6188405380031d0639947518f3309b207e2001c0f909ba000c704817f1c15000e26e855700063a9427d8e32814f01bc76b8e111c7213ec76d408d872a1592043c04b0d46184c2be868d0d6e197c368404b8e5235d2002c0051ab900961488d94800b35cc23d80051ae6012c2f48007010e02342b085a50b6600940cf8564804b01bc35b83ed0d1a1a4c148838927b6060401280a701f2448c381870926961d546538eaf1ca23a740fb8220814f01bc7688e571d2e1a0c708408d825601bc3468693011a17fc3408389004a01e2046c06f002215940c0819b1896023422e8ef4811b01bc0538ed7011a3c82053c06f014e3b4472b8eeb1c22137c1788146814f018c8918703011a3c347308f3109be03f2046c6a30d4a10ac00d84bd2bae071489187050e2200f49bd8dc9288636e2043cd73010e1592045c06f1dae3c3c73281031b95021e0088005007a35cc025800700de06040cb86811896021c77a845d1e1a3b547988e6103d207f2043c6a30d1e1aec21584b10c4900166b9804b000e01bc35186a51cee39f423d82e30022021c741845d1cfe10ac00d84b1097a3a1c6de84d7011638240778de3000a0604ad781e91c9d00169c38e8f000a393a045c06f1cee0b8c35186a503e65b0cad796871bc5021e23d806f1cee03e42ff86811cea01dc70483f5030e393a03bc1970ac901d622c85e900de36ac7718f3b08ea00f407c8f2b00fa0fcc38187ab2696112426f8f570bf63aac11395748097001c03b804b0d46184c22c846f08f6021c03a4089847e2f2a043ce8d1b563c6479d8e6d01f20b8c0f4807d03061c2c26f84d70f023d5c7a2870f0c423b0a03ac06f08f63b8a025c0751b3a012c6c440778d4611d43094025830201bc0cd81971af6379c6f28ded1cce3772003c29d0512001c7788d9500c601bc76680f90d461a9474d82e108ea017401291891dea1274258807704323be401c82bf09ae088c3af8e5b040a082441840079b2a00fc0438f0900de3b341448e9b000e11bc78092fb0ac2159477c85b30302136c7828e5b03d60782003c06f1d9a03e478486a30d1e1a348488ef508b2001a043c0671b2a3bd422e8011010711ec78040678d4611bc03340779de212f46e24075807e00f473f406f854235aa015d5151505007e0dc8702803b38546ca81871cb5006626d95ae802f36346cf85eb1b650056015800b00ea1ac417e881f104a1bf400b81f100322d048799547002a2cfc018840d073d006600e802b002e07c403a86b1104a1bf4afe82fd003254545c3801525ce01bc206823706ba027a00ec02b002e07c403a86b1104e1fcc41286fd103e1fe4afe82fd079a006402b8ab1156e2af486785d900262abc1d0840d123e00c200bc0750d6220a43d288250dfa0bf4afe836704f2006400f801d0056002c00b8077165a2c945748895165e2ae404491bd248a211428784ff0c8e07a40a44017802e0cca03bc1532a2a08bc6888583170501d600c801f0056002c03b801900a2020c0058279003e00ac357881f0f0a01d41ab8257057208dc29b87cf07620d3cb4d9097178d01d600f827900560064028800b0d5e20a43d288250dfa207c3ec8083010e57ec03a808d01162c3c55c854d01ce10341ae408d80a2005eb4d8017178d022e0459515034621145c1408baa2a08440d1408995d20be455c4075803e01d2043c02b00ae508c9f48611019215841404083801609e400f80190056015c04f80830db6194c31786d101c6161a041c051059e0ccc5f2969b027901de02880f102d25454592406f80de00c203ac01d0c25011e1488f00803f011c00f86b1103e1f6403a81670a9a10341ac4075803e1ac440f87d90a9a1034144960c803f171c318801f008e54bc351801900ae01d411b809f0bce0d1421186a1079a069c01a812306c612d203ac279045e011c35888250dfa207c3b7860d00160bf406a4047808e0af400c80570b8e172cb11824f013d011e307802b04f2183400e86b1104a1bf440f87d900ea500427588390c8618c42e386a30032015c2b08263003e0044023840d0f2e0d2c0de86a1042e021c1d7854d0d8a05a4151811080eb183c008827900ae00ac00c801d0c1a0ae430785610d5e01d40d18169104a1bf42e38631003e2f44a9786a3008e179404f84230e46217c053407597a2004417580478b8e0224b06401f84be01da00ec6070c16004400f86b1103e011caa3802b03e21ac441487a5104e1fcc32f956f003209e402b8169045e4d74037807507a6084c00e8afe80eb0bf45c3406f80561ac441387f3104a1bf440f83cd0105011e35888290f4a209c3f9802b0c16004400c8279001601d402380f12d36)))) (q (q (ReplayFast.packedGroup 6 0x3772015ce2102ca3c3a013c1eb0d46004465985a508ba018c35280411e82388417284e1032e009c0aa83c50055011e33d803f00221174296803d03d603dc29c85a500c6061c0208f410aca0b94270819b0436009c6f98e83038a07348758dca808300fc02084e109b207947a5404183d6078402082e505223ac2020c1eb01ee06aa01ec1eb01ee01bc33d80771dd638442708187035601bc9a482911d2d00ee01b8560807300e401d84e109b23cc47928651086900ee730803b0cf63cc201dc0771c3a061c0f5806f1daa03e4172821b053a39fa01cce6103d601bc76a80631e4219ec26e8f3103be1cbc01c8e1d0aca155c0c3819b02e237c201cc1972cf5006601b8025002e008c00180191c5a01dc7a940199ce2061c0f3806f1dce19ec7ad82e501f2004400c8f2f007e11740d58f3f09b607947a3401980de3b9c17286a3085612c425e8f470032376201bc611000500960118083002e008c00186a300223c042b0852d0a4a10ac778845d1dea1824a1b40179b5636bc0128d7f03ea008c001967b0302005c22c846d08e6367c6ce855709ba503c3d8930302e2573c6bd40179afe158401b8d9f0aae005c6ca40378006158429686a308563674262801109ee10dc25940258046000c012967b1b55005e6cf84dd00d201bc6c980030d4614cc296842b1b0a36740f583f30cf636cc0ef87af08960a4400b40259b2a065c6d54023800601bc35b86bb0d1618440089613004a4e6c35b8022804b000c30886b71b56008e2e08560803f3c84793845f1b39007617080251b19001603793970202364a001c0471aba01bc0019397003e0604040870b0f0235ac1ce83950022012c011803d000a00dc01c801d06260b846b2401d8d4600741d98015191d00de0018d71009600dc3368003008e004400f8d5d00de4e5c0c0808100c61c0c305830b1ac20f6c0dc8d771ada4fec6ba40398d4a08bc01c903f179500e635180150266323a002cd6b053a000c0238011003e35746b5839d072a00dc02580230c1600e46b08011007a01bc3518005002a04cc6478f6b061a2e9a002c6a5000a57d4186803b04a900f635b93b6807701bc35d8246800b19b4095806f272e06040408703038a076c3ac800507463a7473e8f1d05c2188478884cf028e528470c40058cda00147588e9d1d2a4fec0d28eae800b19b403182e1037200ec114800480773ae476493fb1d8d00e60018d70803f35ac6ae801f053a3584351818901260054358881f0ff22a7404980150d4a0554037950720722a2451b95210aa629f200fcd6b053a35ac01b80031aba011c008804b0046182c6b2803900de4e5c03186a505c2007c0ad83931bbe378ca1e80a30e060d9c0dc807927f637fa00fc2e1007219b4037939700221a8c34686930d6e1aec352803b1c9e3a446f1801f07da01e473e838907b6045c98d815d2ace04dcafb8c5b25ce317a00fce4f00c605949fd8e091d1e007c9ca403b838a0b84031806f0d4a50f405189b10e061c2438583670eaa1e04106807907b2059418982c100764dac7398db91caa18849fd8e691ce253746ef815702c500ee7028e2f03724fec716403980de1a947538e6b1bf23a240ad803d014607141b3820d00f20f640b289dd1c4900de03780031aba4e5c023804b00461a8c3528333006e0a9c11b8e9b0076060401c805d12d900ee03796cd1cb601d43528089066500de352833300de000c6ae9397008e012c01186a30d6e00dc170806707b20e441ce83ed062e02141d8877d0e0e50f403e803b007e0d4c3c1878f06de4e547278ddf1cc241e40ad804102fa578a033c04b0006008c0238d5d006e1a94199806727b60d9c051808700ea0226649822f14be1ac409d9034810f0a7472740758d4a0ccc03a80150b7e347203ac093042a352c69e81431ab5019e03780031aba4e5c0258023008e00dc170818101021c2c3c0831500ce1a94199806f000635749cb804b0046011c01b82e103020204385878100ea0c5201cc6a506660b84040870b0f020c54351803f007a0d3c3c487fd2b7e354400a8d52806f01bc9cb8ea71ca200e4043803b006e37940cd8eaa810f01f4381870b0e1a1cac3c087d51036208c74e8eaf010e0e547798eb105ca13544a78f830416060a043c6a506664f6c1b383751c16061c407932f012500e6728806f0d6e0f641ce83ed24d200dc03e870b0e1a1e043ea83171f06208c0678eb11d5e145c36686cf0b4a23d201bc6a30d4a00dc01d803f007200f46f28ea11b7e39d40ae815b02ae010444e93ba80eb1a8c00a95071aa5019e3518d510d4a441c199405da6d2441c6a840479aba000c6b884590096008c351846108be011c7508ea3085648d402e95ff093a36fc73a8eb105ca19b43bd404788be1184023829d1de2017477a404780960b8423084590046000c03786a3054e184c02380071cfe3a341fc92352bfe1f2403b96751b7a3a447478e091bc613540fa96c2808f17a422f846100de4e5c22c8ca726961c0c9c88181008e159479540478302011c2b28f3a808f1a8c21586bb008d012e0378d68808f48d42184023852235aa00ec6a30d4a02246464007a7c23a22002ce911cfa4fec7474003800611ec6d5800308b200140038e8d08ea11bc7958075003a011c755401d807a01bc771883d0e061eac79d83f30e0e03e403182e10146) (ReplayFast.packedGroup 6 0x20a43d280490686002411a92e6809300540388049219e3182038c015009233740388009275e01d6031801280e30124062406f8926004a024c049012e0264b36801280bf14dc12540498012100400940438ae6004a004c331001204cc35885d703e2010caa892e7081a08dc009804911a24a8451b8ba310ee2d92024c013025a027caa1931303a6583c8dd81ad2bde3782004c06f002a008402f85d700260d0c0dd81952542002430a80ad075a076c57a965d03ba01242b5862329a60134018803f06fa13ca02fc06f002a008400981bb0012163c963834b00bd01be0038043001640e44ef806e8087010c005806f802a071a021c04303a2010c02886b100260e54aa88419002209f4781405f837618540568068808700540108013037601fc30a80ad006a053cac7401f9aaa007c02f8b30803f344c0058c190282007c64680071a8a010c6768fb30f86410c252813e80cf1f0c05b4043800e004c6a280ab13ea1004021401f803e432c0498ced0dbe002c60c83c107da0c141928ba500ce5434050878923521dcc0d482cb05520f041d5405f80be3552034d65d0069010e021806780be2cc2021c5a5038a019c00f804280cf344c0058c19028235445d2801f191a126caae884480c706ec15c813507564dc406d8762803f1b7c00f405f8016306404a8ba500be3234009861500963544031879d0f0a0e6a031c30d03760f741d8965d12b1017e36f83c1003e555400981bb2c9e0eaa001c00301a1017600181588097000c222404780060cba020c003087500fe0018854807b000c33b403b80064f3201cc003076d00de00194a88067000c35e403180061a82017c0030dce1af2016c635275e114c15c81fb0d9a0ef2015c2590001009e05d8bd0800300040228027032a004a013c001008a009c2e380150026181c0ea40278c1a0002012c0030b3100060058001004a04ac000805f002a1ac440f878506a2063a012c051003b563c00940078286004a000c0010022002c00e800715ba2edca8a8c3a803b1acc40f87d9002a34549618cef032a34da000c01d000211f413c83de80030074038847d000209e4240932e8003009423e82792732354c00081af1a6d009623e8279002233bcb428d148047000ca29401d80e211f413c8c1a802f54bc200815e8027005c0094001873a1b94072800106d61702009c013003a02546a040138016301c074801313b60072009c10b04f22e643068d3d18fe0c34085801319ca00c428184592dbe34c429d955b05423b82009cd050062116400e8013299e0f0c69a40138062341401180131a69008e01185c7021600c40058d31004a34f400f86df18fe2e6418686330a123414603867504822042012c00326be042a011c10b0dba007e00193ce803b005c590801d2002341200ec00b002e301a00dc2951bd100663218672802f0054085400780160d9c028800715d22f1ca8a81a2801f175401782bd069202b4b1190ae800f00541b38051000e027c11b800b26d2306a003c00b128e0d9c0288c1b000e1e141a7823705cd001e075836700a22e9c05586331aa60c3435887cb1afa207c27b86430ede03ac2498629045a131a002c00b1835000e6b582a5006e001c6d58017001e367c00880031b3a116c3948da68007001c6d580170d46006c0018d7f2bd64e1a001c6a30856001c6d5800f1b3e01a40378d9300061adc35d8019097a4a943458da7000a00746d184cf002e1274001866b0d1e1a4c05590e30ca610446c285a503ce05da00cc0070d4610ac24e806f1b26000c3358d79003236cc172877b262a362200ccd790d4610ac24e806f1b26000c33586bb0cf6131c1fd91891b121dec16f86211b1d003e00b800300de1adc35d85610b660062003c007001e000c03786b70d760066b09868a801f009c003c011002e15f435180070856102c007846108ba32cc79b85b3261e052a007c0110d4610ac00740078022005c003840b0032118422e87291e6d0066008800f8816005c394801e800f127400b806f0d461a940078f3b1dae001c2d984bd0ad2372c0c08223057e0b1cade8e82800f1584001806f0d6e1aec34586a3005a004400b8e6500323ccc1fd92a52cea46240868dcb1be6001c36681cd011500662d28f37000601bc35d8ed701f21a8c24e866b0906133c97a96810f9a0fc482b400f8d46006c35d802d00c6004400b800300de1adc22f80190a5a0dfc73580232d023d0c1f884d7001e3a240128181030e4e1c712400f806639ac0378edf002e000c33586a30d4a278c058800f0d9a3c52012c06f1dbe12740e49122804739ac0378edf002e1a8c1fd92a52cea46246e8810d1bf23a243668189039a27a478a40198022117c2b0801700061a447a684e70a5a12c410080030cf614c400b84e70d1a1a4c35b898d0da5005e00186a30d1a1adc3488023002e00dc0088019004a00ac205842b096212f424e852d0ae63cec7a28dd509ba0fdc33d86d11a6e35040f88761100d00ae0118037004f073c0014025806e1a8c012802300060cec21540258046009401b80190022005c001806f0d4a00e422e803b0a4a009c7328e5700ee03e433d8e051ce607d417284e1053a393c10d8181030a114483c8dde804f00fc008845d0d4614b4659803d0a4a169433586a50cf6011c013818103120a7404f81c5043e00ac03b845120f2)) (q (ReplayFast.packedGroup 6 0xdc627889301fe0a341438f6a80630d0c4f582b9234a42e431a837b00da05446278217006d003e1a189eb0572469431a837b023201ec029803500da003c62786ab00610156028834313d618d41bd807d0572000c02a800f0a6e14fa02ac00306860ae422983770c6a00c403680a905420b5a028c06300a2529c00182b90c6a0dec0328f6b05ae015400785370e4600d403e89ea80cb018c0018263003e002c16a8017011e01d403c90d700fd018e02880030572592cb62947f230607fc14b8295023603fa028c00303320ae41d5863506f6001406082b91ade0194277863500a24bb403782d6800b0ae41d3806501520014391405d869a022406d90fb045d013e03784c2809b032c0a080b0807f041403c4021807e013c010808d016e02ac042804d0199013e02780390155013e05b808d038a0284061860f01ca0ab2026c1c5069a00740798066807f00e40558085016e02340528093073a495c0404039804218c4004402981e200e419940258c5e0022010c00300e6002403180ad0042555c1d6861b0a3603644aa805d03b600d40a7931c804301cc05680630d3e0d2c06c809b00d1004e00580a2801301cc04a80090136034c06e80df01c2008407680250211002601980950012009405680630026017403440138052018c0568003002603642da806f03ba076cb2e804d017e1e8401a94a7022e119401f962b012500a634d869d00520362004c095001203d407680d909ea013a004c063015a59743d08723006a0eb400488f50a89025603980ad0066018c059809b2cba0252059c07301da0364363826c80c7018c00280d8812b08ec01a86c70011000e04a807303ba000c01180210166043c004801300c60ad2087c00300465b52001c07305720dc400183ab013603d402083e50dcd0436307853a81db01cc076410babc2021a082c015028201d2006d3c50019040639b839d012503ee1828329064a03e2035c06b01ab001c00a406b802e01140788211020a03ec1ec807101aa0054025810100de18cc199807d0182010c186869b00c650a431282bd02520674035803481f701140788211002e01c406291a70e961e8c00a804b01f5041607883d9002e01c40d4801500960ccc1868101018a0244282802f805e3b843998dc2820301bc07640fb908a0cca009c575002503b62bb801281b315e400940c1837e004a03ec1c1002501ce0dd801280c7151c009405d8a92004a028d58106590126a978072802f035400a804b0666004c0a18401002d00e628280c4805f012c00580450122028c10880c125ae421200bc635057200bc7b5964b0682041400b8039067a04a41e7830901d900e61e88050802f00bcb2586350682018c7b5830500160ae400b927b00ba01d400a807d00f240c4041401782020c1400b801f057218d434e946f087e125c31486430ce220448798078805f00e4335863506f6018c0174039802e002c0898039049a58940248499068d00e615c869d0ba6555c07d402f821618d4335837b05721d9cb128499005e0b5c9c580a901b21c8c2fb8038821718d4335837b05721a742e980fb875a0704125402f8c6a0dec15c927b00ba00ba05dc0c5017603ec03f835100961e149a280b68203040405890010195041e00580448207002c00a41018016031201dc641007503d624b801280830ae431d90e9008216dc00580410762040411b810b002a020c3c3813501e9040631d86e3006500060009246803f000400f40918002024207fc001025d024e000809281fb00041b940fb80020ac207cc001022903de000826481eb000417d40f3800203d202dc00100b503be000828481d7000429e40e980025132073c0011fc10396000833881c700048ef40db800257d206ac001122d03460008bfc819f000464340cd8002324a065c00119b503260008c36818f00045bc40c580022fa205ec00119bd02ee0008c5e816f000467940b5800233aa058c001160d02be0008b288157000459b40a780022afa051c0011795027e0008bba813300045fa409780022e22046c0011755022e0008ba0811300045b1408780022eb2042c0011a95020e0008c94810300046ad407f800233d203ec0011a9901e60008d1e80ef0004576407580022cea038c001169501160008ad280570004589401d8002346a00ac0011845004631e8423017900267ed8012800b126400940018002002412c804504e6004a000c0010d62207c3c2800521ca00240c58015171600440b486b110521e94004811d03b2007458a8211108a183468e401d800a00540049369021608dc0ca8044800300040044011802a0014004904d0026171c3068607003a0112000c011000100760f681d4802308dc9b480048003183c00040098012004400a8d148023277c008812b003900464ef8015001600242404005802a0024002800b002218341994011801600540388bf715aa00240028075023a1abc40f87c100562d34a3d8013081a183c1698011095e2faa03ac015001200140058bcd0d6201d440f8b4d0fb249d4206838c8057183c01540758b8e1ac440f882500261dbc37e818d237a08dc32195db008901c6005801517ee004c35780f32b1d0176195831b0ec601460df83aa806300c493d9625080e0126b1282b9007100de01b805c8013012402880090266010400a863506f601d2024c3310d62) (q (ReplayFast.packedGroup 5 0xd3400c800301d200e4073903f0039002601c80030032039c00e903f0072000c00c80e701720072001c003001a004c1a6803901b601dc1178083000218cc0448fb3081a002400f823f207d00360018019001e0bf431a8083000201bc19b803280070044001802100260d3401c800d096e1964008803f010e0c3400d8dea801b005c0088015002600e43188075010e3ecc186840d001a002403f40218022005401c8013069a008401c801300220d3400f803f0215005e0088013002e009400f823f010d009601c8013002a004411b834d0043583420681051f51005e0018011800218cc00a80390026006400b8011069e520c3c5801f0fbe0124a47800880230004319806f2d4a016c003823706ae029c883801f0022183c2b0824901ee3cf200bc013200200560098015002e08dc03c800106ae025c11f801f0b8e11ac3038bd101d63b641508ef6802f00540098039005601e41a78785000e1e748928168802b004c182830d012e3dac1318020802700e40838013001600e400b806b00e215f41868015004a035414c80f0804b002c108800701e10086107801e8033012c0058015004a006402580791f6601d200cc019009601e200cc60d0646007a004c06f0b8e179c02784c9001210ca000c279000e00e4000804b001600640388333014602440788029061a00ba00cc035000e00e400080210032033c057808b061a0284006823f003e030c0308030801b00341a740198002008401a80070072012c2828037014e01dc00c9107003d0066186803d046e0d3c0a2878905521bf400c8838807b58343078607024214ec02d80f71e7100de01a80010042141401b8089027e025a01bc001004200d401c8037003e08fc020803c8043001c025802080830284186933a807b017400f4037806a028400380390002012c0618037019a14140868dd2806f00e400080c310fe00d600380390002002c06380c5016a02c401a804d017500d605e800b018a047492b8101019100c60618dc28003098c00386350012002c1cb8017003e520c11b8f6b0b860c1407d8001054237aa000c00101b60134b548505102220643fc82112a4200aa016c8e10005001603c803f0a9d000e007804124be000c15c8d6f28de0d2c016800501ae017c31d832905ad00166b7865524be20fc18e80052d8900b615c803d27ad003e0018051068627ac007964b005a046402c8030805b003cb62964b052a003cb62964b052e03fc007964b00a20d0c4f58003023e095c018400f80a20d0c15c91a508a618d41bd800f01520f24016842101ea1a6c021400f800601440078055068627ac15c91a50c6a0dec0188127023e) (ReplayFast.packedGroup 3 0x30002002c0028039008e027c0688003001600e4022800500ae0264000925724660e742be9501012500160818003800200140018279010d000e01c834d00020e5c01f802d046e0d4c3c587df00050016002800d000e08fc00f860f0ac2181c01380ef1e79001e0038008801b09e40004009800209e403c400780720d340009217207e01d486580e2800b00040118007010e001400086e500f2485c11f80330c62007a002c03900e9000e01c834d0009000600c800306be002401c80190006039c3e1800f000200ec07c80fd060a0274b6240098032000c1af8009003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35786 : (runProg 6 (evenMask 217) (s35786,get4 s35786 0) p35786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 34] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h80 h84 h93 h94 h106 h107 h110 h116 h117 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s35786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z6821,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z4703 u124 124),(R Z7465 u80 80),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5391 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R u61 Z6159 61),Z2658,Z2658⟩⟩,⟨⟨(R Z166 u20 20),Z4064,(R Z6939 u80 80),(R Z166 u20 20)⟩,⟨Z969,(R Z4861 u106 106),(R Z7736 u28 28),Z969⟩,⟨Z1866,(R (R Z5631 u45 45) u63 63),Z1866,Z1866⟩,⟨Z2913,(R u61 Z6371 61),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z344 7),Z4287,(R (R Z7133 u28 28) u44 44),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R (R Z5763 u45 45) u106 106),Z2041,Z2041⟩,⟨Z3339,(R (R Z6554 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨Z546,Z4530,Z7269,Z546⟩,⟨Z1389,(R Z5270 u106 106),Z1389,Z1389⟩,⟨Z2408,(R u61 Z5963 61),Z2408,Z2408⟩,⟨Z3550,Z6739,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R Z6845 u28 28),(R u65 Z24 65)⟩,⟨Z783,(R Z4749 u124 124),(R (R Z7527 u28 28) u44 44),Z783⟩,⟨Z1739,(R Z5416 u63 63),Z1739,Z1739⟩,⟨(R u117 Z2761 117),Z6206,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z267,Z4111,(R Z6993 u28 28),Z267⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4901 u124 124),(R Z7760 u28 28),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,(R Z5662 u63 63),Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),Z6418,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4321,(R Z7178 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),(R (R Z5034 u45 45) u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2061,(R (R (R Z5794 u45 45) u107 107) u124 124),Z2061,Z2061⟩,⟨Z3388,Z6602,Z3388,Z3388⟩⟩,⟨⟨(R Z594 u80 80),(R Z4578 u106 106),(R Z7302 u80 80),(R Z594 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5296 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2452 u107 107),(R u61 Z6003 61),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3617,Z6757,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),Z6871,(R u1 Z40 1)⟩,⟨Z883,(R Z4790 u107 107),(R (R Z7593 u28 28) u44 44),Z883⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨(R u126 Z2818 126),Z6266,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,(R Z4221 u45 45),Z7042,Z297⟩,⟨Z1077,(R Z4936 u63 63),Z7809,Z1077⟩,⟨Z1969,(R Z5691 u124 124),Z1969,Z1969⟩,⟨Z3244,(R u61 Z6475 61),Z3244,Z3244⟩⟩,⟨⟨Z459,Z4446,Z7202,Z459⟩,⟨(R u121 Z1271 121),(R Z5198 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,(R (R (R Z5837 u45 45) u63 63) u124 124),Z2080,Z2080⟩,⟨Z3445,Z6650,Z3445,Z3445⟩⟩,⟨⟨(R u93 Z644 93),(R Z4626 u45 45),(R Z7412 u80 80),(R u93 Z644 93)⟩,⟨(R u93 Z1583 93),(R Z5342 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2504 u80 80) u110 110),(R u61 Z6051 61),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3672,(R Z6779 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R Z4010 u106 106),Z6904,Z88⟩,⟨Z908,(R Z4836 u124 124),Z7668,Z908⟩,⟨Z1831,(R Z5607 u63 63),Z1831,Z1831⟩,⟨(R u117 Z2863 117),(R Z6318 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4262,Z7082,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z4979,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5726 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3304 126),(R u61 Z6515 61),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z492 u106 106),Z4486,Z7243,(R Z492 u106 106)⟩,⟨Z1338,Z5244,Z1338,Z1338⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R u61 Z5895 61) u80 80),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4662,(R (R Z7444 u28 28) u80 80),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5365 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R (R u61 Z6111 61) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,Z6798,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,Z6830,(R u1 Z12 1)⟩,⟨Z764,(R Z4723 u124 124),(R Z7474 u80 80),Z764⟩,⟨(R u65 Z1704 65),(R (R Z5396 u45 45) u63 63),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6178,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z189,Z4078,(R Z6943 u80 80),Z189⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4867 u63 63) u106 106),(R Z7743 u28 28),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5637 u63 63),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u116 Z2923 116),Z6382,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4294,(R Z7148 u44 44),(R u71 Z367 71)⟩,⟨Z1186,(R Z5011 u63 63),Z1186,Z1186⟩,⟨Z2047,(R Z5768 u106 106),Z2047,Z2047⟩,⟨Z3355,(R Z6566 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4546 u124 124),Z7275,Z557⟩,⟨Z1393,(R (R Z5275 u106 106) u124 124),Z1393,Z1393⟩,⟨(R (R Z2427 u45 45) u63 63),Z5974,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3568,Z6743,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z6850,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z4773,Z7547,(R u1 Z817 1)⟩,⟨Z1757,(R Z5435 u45 45),Z1757,Z1757⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6218 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z285,Z4190,(R (R Z6997 u28 28) u44 44),Z285⟩,⟨Z1023,Z4922,Z7769,Z1023⟩,⟨(R Z1947 u54 54),(R Z5666 u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3057 121),(R u61 Z6431 61),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,Z4342,(R Z7188 u80 80),Z436⟩,⟨(R u84 Z1221 84),(R Z5040 u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2068,(R (R Z5814 u107 107) u124 124),Z2068,Z2068⟩,⟨Z3415,(R u61 Z6611 61),Z3415,Z3415⟩⟩,⟨⟨Z599,(R (R Z4585 u63 63) u106 106),(R Z7355 u28 28),Z599⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5305 u124 124),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R u61 Z6011 61),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3632,Z6761,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,Z6877,(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z4794,Z7605,(R Z888 u20 20)⟩,⟨Z1788,(R Z5588 u106 106),Z1788,Z1788⟩,⟨(R Z2848 u53 53),(R Z6278 u44 44),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z309 7),Z4227,Z7048,(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4942 u106 106),Z7820,(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R Z5705 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3254,Z6490,Z3254,Z3254⟩⟩,⟨⟨Z467,Z4458,Z7210,Z467⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5205,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2128 121),(R Z5845 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3455,(R u61 Z6663 61),Z3455,Z3455⟩⟩,⟨⟨Z654,(R Z4638 u45 45),(R Z7416 u80 80),Z654⟩,⟨(R u93 Z1590 93),Z5349,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2541 121),Z6066,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3679,(R (R Z6783 u28 28) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,Z6910,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4842,(R Z7694 u28 28),Z917⟩,⟨Z1846,(R Z5611 u106 106),Z1846,Z1846⟩,⟨Z2876,(R Z6326 u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z331 71),Z4270,Z7092,(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z4985,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5732,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R u61 Z6523 61),Z3317,Z3317⟩⟩,⟨⟨Z503,Z4495,(R Z7250 u28 28),Z503⟩,⟨Z1358,(R Z5248 u106 106),Z1358,Z1358⟩,⟨(R (R Z2294 u106 106) u124 124),(R u61 Z5911 61),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3517,(R Z6721 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),Z4674,(R (R Z7448 u28 28) u80 80),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),(R Z5371 u124 124),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2613,(R u61 Z6127 61),Z2613,Z2613⟩,⟨Z3753,Z6806,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z6834,(R u1 Z16 1)⟩,⟨Z774,Z4734,(R Z7482 u80 80),Z774⟩,⟨Z1718,(R Z5401 u124 124),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6190,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4091 u45 45),Z6964,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4883,(R Z7748 u28 28),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u117 Z1903 117),(R Z5645 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2952 121),Z6398,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4304,(R Z7154 u44 44),(R u1 Z389 1)⟩,⟨Z1202,(R Z5018 u106 106),Z1202,Z1202⟩,⟨Z2052,(R Z5776 u106 106),Z2052,Z2052⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4559 u45 45) u106 106),(R Z7287 u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),(R Z5285 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2435,(R u61 Z5983 61),Z2435,Z2435⟩,⟨Z3575,(R Z6749 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,Z6856,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4778,Z7558,(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),(R Z5446 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R u61 Z6231 61),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z289,Z4206,Z7017,Z289⟩,⟨(R u93 Z1051 93),(R Z4927 u106 106),Z7777,(R u93 Z1051 93)⟩,⟨Z1951,(R (R Z5672 u45 45) u107 107),Z1951,Z1951⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6446,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z447,Z4422,(R Z7193 u80 80),Z447⟩,⟨(R u84 Z1225 84),(R Z5045 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2072,(R (R Z5821 u45 45) u124 124),Z2072,Z2072⟩,⟨Z3427,Z6626,Z3427,Z3427⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4594 u107 107),(R Z7379 u44 44),(R (R Z625 u29 29) u45 45)⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R u61 Z6019 61),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3647,Z6766,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R Z6886 u80 80),(R u65 Z65 65)⟩,⟨Z897,Z4800,Z7612,Z897⟩,⟨Z1814,(R Z5596 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2852 117),(R Z6298 u80 80),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4242,(R Z7069 u80 80),(R u7 Z317 7)⟩,⟨Z1105,Z4949,(R Z7829 u44 44),Z1105⟩,⟨(R u7 Z1984 7),(R (R Z5709 u45 45) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3258 u125 125),Z6498,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z478,(R Z4467 u63 63),Z7219,Z478⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5214 u45 45),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),(R Z5860 u124 124),(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3470,(R u61 Z6687 61),Z3470,Z3470⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4644 u45 45) u124 124),(R Z7420 u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1595 93),(R Z5353 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2548 121),Z6082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,(R Z6787 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u124 124),(R Z6917 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R Z4849 u106 106),(R Z7708 u44 44),(R Z938 u20 20)⟩,⟨(R u116 Z1852 116),(R (R Z5616 u63 63) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6338 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4275 u106 106),Z7102,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z4993 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5745 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z6538 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z515,(R Z4510 u63 63),(R Z7254 u28 28),Z515⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5257 u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2339,(R u61 Z5935 61),Z2339,Z2339⟩,⟨Z3530,Z6726,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R Z4686 u124 124),(R Z7454 u80 80),(R u7 Z720 7)⟩,⟨Z1659,(R Z5376 u106 106),Z1659,Z1659⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6138,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨Z3760,Z6810,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R Z6841 u28 28),(R u65 Z20 65)⟩,⟨Z779,(R Z4741 u106 106),Z7517,Z779⟩,⟨Z1726,(R Z5406 u124 124),Z1726,Z1726⟩,⟨(R u117 Z2749 117),Z6198,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4099,Z6984,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4891,(R Z7753 u28 28),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u117 Z1914 117),(R Z5655 u45 45),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),(R u61 Z6407 61),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4310 u63 63),(R Z7163 u44 44),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5026 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2056,(R (R Z5781 u106 106) u124 124),Z2056,Z2056⟩,⟨Z3382,(R Z6586 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z587,(R Z4567 u106 106),(R (R Z7297 u28 28) u80 80),Z587⟩,⟨Z1432,(R (R Z5290 u45 45) u124 124),Z1432,Z1432⟩,⟨(R Z2448 u107 107),Z5994,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3611,Z6753,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,Z6860,(R u1 Z36 1)⟩,⟨Z869,Z4786,(R Z7584 u44 44),Z869⟩,⟨Z1767,(R Z5466 u106 106),Z1767,Z1767⟩,⟨(R u126 Z2812 126),Z6250,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z293,(R Z4214 u106 106),(R Z7031 u44 44),Z293⟩,⟨(R u117 (R u93 Z1058 93) 117),Z4931,Z7788,(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1957,(R Z5684 u45 45),Z1957,Z1957⟩,⟨(R u126 Z3201 126),Z6458,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z454,(R Z4432 u106 106),(R Z7197 u80 80),Z454⟩,⟨Z1232,(R Z5055 u63 63),Z1232,Z1232⟩,⟨Z2076,(R (R Z5830 u45 45) u124 124),Z2076,Z2076⟩,⟨Z3437,(R u61 Z6635 61),Z3437,Z3437⟩⟩,⟨⟨Z632,(R (R Z4614 u107 107) u124 124),(R (R Z7401 u28 28) u80 80),Z632⟩,⟨(R (R Z1579 u29 29) u63 63),Z5324,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2497,(R Z6042 u80 80),Z2497,Z2497⟩,⟨Z3661,Z6772,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,Z6894,(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z4830 u45 45),Z7624,(R u84 Z903 84)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨Z2856,(R (R u61 Z6307 61) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z321 71),(R Z4250 u63 63),(R Z7075 u80 80),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z4956 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5714 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3263 u125 125),(R u61 Z6507 61),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4481 u45 45),Z7224,(R Z488 u106 106)⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R Z5868 u63 63) u124 124),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3488,(R u61 (R Z6699 u44 44) 61),Z3488,Z3488⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4650,(R Z7437 u80 80),(R (R Z700 u80 80) u110 110)⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6090,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3708,Z6793,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4055,(R Z6935 u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z944 84),Z4856,(R Z7723 u44 44),(R u84 Z944 84)⟩,⟨(R u116 Z1860 116),(R Z5626 u45 45),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2909 116),(R u61 Z6359 61),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4282 u45 45),Z7122,(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z4999,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2033,(R (R Z5758 u106 106) u107 107),Z2033,Z2033⟩,⟨Z3328,(R Z6546 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z541 u107 107),(R Z4516 u106 106),Z7262,(R Z541 u107 107)⟩,⟨Z1379,(R Z5266 u124 124),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z5954,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3545,(R Z6733 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z4691 u63 63),(R Z7460 u80 80),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R (R Z5382 u45 45) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2645 116),Z6150,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3776,(R Z6814 u44 44),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z6823,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z4706 u63 63),(R Z7469 u80 80),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5392 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6166,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z184 84),Z4070,(R Z6940 u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z997 84),(R Z4862 u106 106),(R (R Z7737 u28 28) u44 44),(R u84 Z997 84)⟩,⟨Z1871,Z5632,Z1871,Z1871⟩,⟨Z2914,Z6374,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z361 71),Z4288,Z7140,(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,(R (R Z5765 u45 45) u106 106),Z2042,Z2042⟩,⟨Z3351,(R u61 (R (R Z6555 u28 28) u44 44) 61),Z3351,Z3351⟩⟩,⟨⟨Z547,Z4531,Z7272,Z547⟩,⟨Z1390,(R Z5271 u106 106),Z1390,Z1390⟩,⟨(R Z2423 u45 45),(R u61 Z5967 61),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3563,Z6740,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R Z6847 u28 28),(R u65 Z25 65)⟩,⟨Z784,(R Z4750 u63 63),Z7539,Z784⟩,⟨Z1744,(R (R Z5417 u63 63) u124 124),Z1744,Z1744⟩,⟨(R u117 Z2764 117),(R u61 Z6207 61),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z268,(R Z4114 u124 124),(R Z6994 u28 28),Z268⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4902 u63 63),(R Z7762 u28 28),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,(R (R Z5663 u106 106) u107 107),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6422,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4330 u106 106),Z7179,(R u65 Z428 65)⟩,⟨Z1217,(R (R Z5035 u45 45) u63 63),Z1217,Z1217⟩,⟨Z2062,(R Z5799 u107 107),Z2062,Z2062⟩,⟨Z3390,(R u61 Z6603 61),Z3390,Z3390⟩⟩,⟨⟨Z596,(R Z4579 u106 106),(R Z7304 u80 80),Z596⟩,⟨(R u93 Z1487 93),(R Z5297 u63 63),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2453 u107 107),Z6006,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3618,Z6758,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3943 u45 45),Z6873,(R u1 Z41 1)⟩,⟨Z884,(R Z4791 u45 45),(R Z7594 u28 28),Z884⟩,⟨Z1779,Z5496,Z1779,Z1779⟩,⟨Z2825,Z6270,Z2825,Z2825⟩⟩,⟨⟨Z298,(R Z4222 u45 45),(R Z7043 u28 28),Z298⟩,⟨Z1079,Z4937,(R Z7812 u44 44),Z1079⟩,⟨(R Z1971 u110 110),(R Z5692 u63 63),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3245,(R Z6478 u44 44),Z3245,Z3245⟩⟩,⟨⟨Z460,Z4447,(R Z7205 u28 28),Z460⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5200 u45 45),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2081,Z5840,Z2081,Z2081⟩,⟨Z3446,Z6654,Z3446,Z3446⟩⟩,⟨⟨Z647,(R Z4627 u45 45),(R (R Z7413 u28 28) u80 80),Z647⟩,⟨Z1586,(R Z5344 u45 45),Z1586,Z1586⟩,⟨(R (R Z2506 u80 80) u110 110),(R u61 Z6059 61),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3674,(R Z6780 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4014 u107 107),(R Z6907 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4837 u63 63),(R Z7689 u28 28),Z909⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5608 u106 106) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u117 Z2864 117),(R (R u61 Z6319 61) u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4263,Z7084,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z4980,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5729 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3305 126),(R Z6518 u44 44),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,Z4490,(R Z7244 u44 44),Z493⟩,⟨(R Z1339 u94 94),(R Z5245 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R u61 Z5899 61),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨Z3501,(R Z6716 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z705,(R Z4666 u124 124),(R (R Z7445 u28 28) u80 80),Z705⟩,⟨Z1639,Z5366,Z1639,Z1639⟩,⟨(R u116 Z2598 116),Z6114,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3716,Z6799,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z6831,(R u1 Z13 1)⟩,⟨Z768,(R Z4726 u63 63),(R Z7478 u80 80),Z768⟩,⟨Z1706,Z5397,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6182,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z194,Z4079,(R Z6945 u80 80),Z194⟩,⟨(R u84 Z1001 84),(R Z4877 u45 45),(R (R Z7744 u28 28) u44 44),(R u84 Z1001 84)⟩,⟨Z1899,Z5640,Z1899,Z1899⟩,⟨Z2928,(R u61 Z6383 61),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z370 71),Z4295,Z7149,(R u71 Z370 71)⟩,⟨Z1191,(R (R Z5013 u45 45) u106 106),Z1191,Z1191⟩,⟨Z2048,(R Z5771 u106 106),Z2048,Z2048⟩,⟨Z3357,(R u61 (R Z6567 u28 28) 61),Z3357,Z3357⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4547 u124 124),Z7278,(R (R Z569 u28 28) u44 44)⟩,⟨Z1421,(R (R Z5276 u63 63) u106 106),Z1421,Z1421⟩,⟨Z2429,(R u61 Z5975 61),Z2429,Z2429⟩,⟨Z3569,(R Z6744 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z6851,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4774 u106 106),(R Z7548 u44 44),(R u1 Z823 1)⟩,⟨(R Z1759 u106 106),(R Z5441 u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R u117 Z2770 117) u125 125),(R u61 (R Z6219 u44 44) 61),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z286,Z4191,Z7009,Z286⟩,⟨(R Z1044 u29 29),Z4924,Z7771,(R Z1044 u29 29)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5669 u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R Z6434 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4346,(R Z7189 u80 80),Z440⟩,⟨Z1222,(R Z5041 u63 63),Z1222,Z1222⟩,⟨Z2069,(R (R (R Z5816 u63 63) u107 107) u124 124),Z2069,Z2069⟩,⟨Z3422,(R Z6614 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4586 u63 63) u106 106),Z7370,(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5310 u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6014 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3642,Z6763,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R Z6878 u44 44),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4796,Z7607,(R u84 Z891 84)⟩,⟨Z1791,(R Z5589 u107 107),Z1791,Z1791⟩,⟨(R (R Z2849 u53 53) u63 63),(R u61 (R Z6279 u44 44) 61),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4230,(R Z7049 u44 44),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4944 u45 45),Z7822,(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),(R Z5706 u63 63),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3255,(R u61 Z6491 61),Z3255,Z3255⟩⟩,⟨⟨Z469,(R Z4462 u124 124),(R Z7211 u44 44),Z469⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5206 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5850 u124 124),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3456,Z6670,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4639 u45 45),(R Z7417 u80 80),Z657⟩,⟨(R u93 Z1591 93),(R Z5350 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2542 121),Z6074,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z6784 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4027,Z6912,(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4843,Z7698,Z928⟩,⟨(R u116 Z1847 116),(R Z5612 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2878,(R Z6330 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),Z4271,Z7096,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z4988,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5736 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z6530,Z3318,Z3318⟩⟩,⟨⟨Z509,Z4502,(R Z7251 u28 28),Z509⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5250 u45 45),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2332,(R u61 (R Z5915 u28 28) 61),Z2332,Z2332⟩,⟨Z3521,Z6723,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),Z4675,(R (R (R Z7449 u28 28) u44 44) u80 80),(R u7 Z714 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5372 u63 63),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2632,(R u61 (R Z6131 u28 28) 61),Z2632,Z2632⟩,⟨Z3756,Z6807,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z6835 u44 44),(R u1 Z17 1)⟩,⟨Z775,Z4735,(R (R Z7483 u44 44) u80 80),Z775⟩,⟨Z1720,(R Z5402 u63 63),Z1720,Z1720⟩,⟨(R (R u116 Z2713 116) u124 124),(R u61 Z6191 61),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,Z6966,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4886,(R Z7749 u28 28),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u117 Z1905 117),(R Z5650 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2953 121),(R u61 Z6399 61),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4306 u124 124),Z7155,(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R (R Z5019 u106 106) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2053,(R (R Z5777 u106 106) u124 124),Z2053,Z2053⟩,⟨Z3375,(R u61 Z6579 61),Z3375,Z3375⟩⟩,⟨⟨Z575,(R Z4562 u106 106),(R Z7289 u44 44),Z575⟩,⟨Z1426,(R Z5286 u45 45),Z1426,Z1426⟩,⟨Z2437,Z5986,Z2437,Z2437⟩,⟨Z3579,Z6750,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,Z6857,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4781,(R Z7561 u44 44),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R Z5454 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6242,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z290,Z4210,(R Z7018 u44 44),Z290⟩,⟨(R u117 Z1053 117),(R Z4928 u107 107),(R Z7778 u44 44),(R u117 Z1053 117)⟩,⟨Z1953,(R (R Z5678 u107 107) u124 124),Z1953,Z1953⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R u61 Z6447 61),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z450,Z4426,(R Z7194 u80 80),Z450⟩,⟨(R u84 Z1226 84),(R Z5046 u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2073,(R Z5825 u45 45),Z2073,Z2073⟩,⟨Z3428,Z6630,Z3428,Z3428⟩⟩,⟨⟨(R u93 Z628 93),(R Z4598 u107 107),(R Z7398 u80 80),(R u93 Z628 93)⟩,⟨Z1558,(R Z5319 u45 45),Z1558,Z1558⟩,⟨Z2485,Z6026,Z2485,Z2485⟩,⟨Z3649,(R Z6769 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,Z6888,(R u65 Z66 65)⟩,⟨Z899,Z4826,Z7613,Z899⟩,⟨(R Z1815 u107 107),(R Z5597 u63 63),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2853 117),(R (R u61 Z6299 61) u80 80),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4243,(R Z7071 u80 80),(R u71 Z318 71)⟩,⟨Z1108,(R Z4950 u124 124),(R Z7837 u44 44),Z1108⟩,⟨(R u7 Z1986 7),(R Z5710 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3259 u125 125),(R u61 Z6499 61),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z480,Z4470,Z7220,Z480⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5216,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z5861 u63 63),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3471,(R Z6690 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4645 u45 45) u63 63),(R Z7422 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨Z1597,(R Z5354 u107 107),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),(R u61 Z6083 61),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3694,(R Z6788 u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R Z4044 u124 124),Z6925,Z141⟩,⟨(R Z940 u20 20),(R Z4851 u45 45),Z7709,(R Z940 u20 20)⟩,⟨Z1855,(R (R Z5617 u45 45) u107 107),Z1855,Z1855⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6346 u80 80),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4276 u106 106),Z7106,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z4994 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z5750 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,(R u61 (R Z6539 u28 28) 61),Z3325,Z3325⟩⟩,⟨⟨Z518,(R Z4512 u63 63),(R Z7256 u28 28),Z518⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z5258 u106 106),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R (R Z2342 u110 110) u125 125),(R u61 (R Z5939 u44 44) 61),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3531,(R Z6727 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R Z4687 u124 124),(R Z7455 u80 80),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5379 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2640 116),Z6142,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3762,Z6811,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z6842 u28 28),(R u65 Z21 65)⟩,⟨Z780,(R Z4743 u45 45),(R Z7522 u28 28),Z780⟩,⟨Z1729,(R Z5407 u63 63),Z1729,Z1729⟩,⟨(R u117 Z2755 117),(R u61 Z6199 61),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,Z6985,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4892 u124 124),(R Z7754 u28 28),(R u84 Z1010 84)⟩,⟨Z1919,Z5656,Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R u61 (R Z6411 u28 28) 61),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4311 u63 63),Z7164,(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5027 u107 107) u124 124),Z1210,Z1210⟩,⟨Z2057,(R (R Z5786 u106 106) u124 124),Z2057,Z2057⟩,⟨Z3384,(R u61 (R Z6587 u44 44) 61),Z3384,Z3384⟩⟩,⟨⟨Z588,(R Z4568 u106 106),(R Z7298 u80 80),Z588⟩,⟨(R u84 Z1434 84),(R (R Z5291 u45 45) u63 63),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2449 u107 107),(R u61 Z5995 61),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3613,(R Z6754 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3923,Z6864,(R u1 Z37 1)⟩,⟨Z871,Z4787,(R Z7589 u28 28),Z871⟩,⟨Z1768,(R Z5467 u106 106),Z1768,Z1768⟩,⟨(R u126 Z2813 126),(R u61 Z6251 61),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z294,(R Z4215 u106 106),(R Z7038 u80 80),Z294⟩,⟨(R u117 (R u93 Z1064 93) 117),Z4932,(R Z7799 u44 44),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1962,(R (R Z5685 u45 45) u124 124),Z1962,Z1962⟩,⟨(R u126 Z3204 126),(R u61 Z6459 61),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R Z4434 u107 107),(R (R Z7198 u44 44) u80 80),Z456⟩,⟨(R u121 Z1265 121),(R (R Z5056 u63 63) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2077,(R (R Z5831 u45 45) u63 63),Z2077,Z2077⟩,⟨Z3439,(R Z6638 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4618 u63 63) u107 107),(R Z7402 u80 80),(R u93 Z635 93)⟩,⟨(R u93 Z1580 93),(R Z5325 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2501 u110 110),(R (R u61 Z6043 61) u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3663,Z6773,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,Z6895,(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z4831,(R Z7627 u44 44),(R u84 Z904 84)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨Z2859,(R (R Z6310 u28 28) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z322 71),(R Z4251 u63 63),(R Z7077 u80 80),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z4958 u45 45),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5715 u106 106) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3292 126),Z6510,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4482 u45 45),(R Z7234 u44 44),(R Z489 u106 106)⟩,⟨Z1328,(R Z5237 u106 106),Z1328,Z1328⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R Z5872 u63 63) u124 124),(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3489,Z6706,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4651,(R Z7439 u80 80),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1614,(R Z5361 u124 124),Z1614,Z1614⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z6091 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3710,Z6795,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,Z4058,(R (R Z6936 u28 28) u80 80),Z163⟩,⟨(R u84 Z945 84),(R Z4857 u124 124),Z7724,(R u84 Z945 84)⟩,⟨(R u116 Z1861 116),(R Z5627 u45 45),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2910 116),(R Z6362 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4283 u45 45),Z7123,(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5000 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,(R (R (R Z5759 u106 106) u107 107) u124 124),Z2035,Z2035⟩,⟨Z3333,(R u61 (R Z6547 u28 28) 61),Z3333,Z3333⟩⟩,⟨⟨(R Z543 u107 107),(R Z4518 u107 107),Z7265,(R Z543 u107 107)⟩,⟨Z1384,(R Z5267 u63 63),Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z5958,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3546,Z6735,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4698,(R Z7461 u80 80),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5384 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),(R u61 Z6151 61),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3778,Z6815,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z6824,(R u1 Z6 1)⟩,⟨Z759,(R Z4707 u63 63),(R (R Z7470 u44 44) u80 80),Z759⟩,⟨(R u65 Z1701 65),(R Z5394 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R Z6174 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u84 Z186 84),Z4071,(R Z6941 u80 80),(R u84 Z186 84)⟩,⟨(R u84 Z998 84),(R Z4865 u106 106),(R Z7741 u28 28),(R u84 Z998 84)⟩,⟨(R Z1893 u45 45),Z5635,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2916 116),(R u61 Z6375 61),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4290,Z7145,(R u71 Z363 71)⟩,⟨Z1182,Z5009,Z1182,Z1182⟩,⟨Z2044,(R (R (R Z5766 u45 45) u106 106) u124 124),Z2044,Z2044⟩,⟨Z3352,(R Z6558 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z548,Z4535,Z7273,Z548⟩,⟨Z1391,(R Z5272 u106 106),Z1391,Z1391⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z5970 u80 80),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3564,Z6741,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,Z6848,(R u65 Z26 65)⟩,⟨Z811,Z4768,Z7541,Z811⟩,⟨Z1750,Z5431,Z1750,Z1750⟩,⟨(R (R u117 Z2766 117) u125 125),Z6214,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4115 u124 124),(R Z6995 u28 28),Z269⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4903 u63 63) u124 124),(R (R Z7763 u28 28) u44 44),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,(R (R Z5664 u45 45) u106 106),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6426,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4334 u107 107),Z7181,(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5036,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2064,(R (R Z5800 u107 107) u124 124),Z2064,Z2064⟩,⟨Z3412,Z6606,Z3412,Z3412⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4582 u106 106) u124 124),Z7325,(R Z597 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5301 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2454,(R u61 Z6007 61),Z2454,Z2454⟩,⟨Z3619,Z6759,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R Z6874 u44 44),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),Z4792,Z7598,(R Z885 u20 20)⟩,⟨Z1782,Z5500,Z1782,Z1782⟩,⟨Z2831,(R u61 Z6271 61),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z304 7),(R Z4223 u45 45),Z7045,(R u7 Z304 7)⟩,⟨Z1082,Z4939,(R Z7814 u44 44),Z1082⟩,⟨(R Z1972 u110 110),(R Z5696 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3246,(R u61 (R Z6479 u44 44) 61),Z3246,Z3246⟩⟩,⟨⟨Z461,Z4450,Z7207,Z461⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,(R Z5841 u124 124),Z2082,Z2082⟩,⟨Z3452,(R Z6658 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z652,(R Z4630 u45 45),(R Z7414 u80 80),Z652⟩,⟨Z1588,Z5345,Z1588,Z1588⟩,⟨(R u121 Z2535 121),(R Z6062 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,(R Z6781 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4018 u45 45),Z6908,(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4838,(R Z7690 u28 28),Z910⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5609 u45 45) u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u117 Z2865 117),(R Z6322 u80 80),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4266,Z7088,(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z4981 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R (R Z5730 u45 45) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3306 126),(R u61 (R Z6519 u44 44) 61),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z497,Z4491,(R Z7248 u28 28),Z497⟩,⟨(R Z1340 u94 94),(R Z5246 u63 63),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R u61 Z5903 61),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3503,Z6718,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R Z4667 u124 124),(R (R Z7446 u28 28) u80 80),(R u7 Z707 7)⟩,⟨Z1641,Z5367,Z1641,Z1641⟩,⟨(R u116 Z2602 116),Z6118,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3719,Z6801,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z6832,(R u1 Z14 1)⟩,⟨Z770,(R (R Z4730 u63 63) u124 124),(R (R Z7479 u44 44) u80 80),Z770⟩,⟨Z1712,Z5398,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 Z6183 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4082 u106 106),Z6952,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4881 u45 45) u124 124),(R Z7745 u28 28),(R u84 Z1002 84)⟩,⟨(R u117 Z1900 117),(R Z5641 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2949 121),(R Z6386 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4302,Z7152,(R Z386 u80 80)⟩,⟨Z1197,(R Z5014 u106 106),Z1197,Z1197⟩,⟨Z2049,(R (R Z5772 u106 106) u124 124),Z2049,Z2049⟩,⟨Z3359,Z6570,Z3359,Z3359⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4554 u106 106) u107 107),(R Z7283 u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5279 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2430,Z5978,Z2430,Z2430⟩,⟨Z3570,Z6745,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z6852 u44 44),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4776 u45 45),Z7549,(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R Z5444 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6222,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z287,Z4202,(R Z7012 u44 44),Z287⟩,⟨(R (R Z1048 u29 29) u53 53),Z4925,(R Z7772 u44 44),(R (R Z1048 u29 29) u53 53)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5670 u106 106) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3069 u107 107) u124 124),(R u61 (R Z6435 u44 44) 61),(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨Z441,(R Z4362 u124 124),(R Z7191 u80 80),Z441⟩,⟨Z1223,Z5042,Z1223,Z1223⟩,⟨Z2070,(R Z5817 u45 45),Z2070,Z2070⟩,⟨Z3424,(R u61 (R Z6615 u44 44) 61),Z3424,Z3424⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4587 u63 63) u106 106),Z7377,(R Z621 u45 45)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5312 u63 63) u124 124),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R u61 (R Z6015 u44 44) 61),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,(R Z6764 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3967 u124 124),(R Z6880 u44 44),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R Z4797 u124 124),(R Z7608 u44 44),(R u84 Z892 84)⟩,⟨Z1792,(R Z5590 u45 45),Z1792,Z1792⟩,⟨(R Z2850 u63 63),(R u61 Z6291 61),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4231,Z7050,(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4945,(R Z7823 u44 44),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R (R Z5707 u63 63) u124 124),Z1977,Z1977⟩,⟨Z3256,(R Z6494 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z472,(R Z4463 u124 124),Z7216,Z472⟩,⟨Z1288,(R Z5207 u63 63),Z1288,Z1288⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R Z5852 u63 63) u124 124),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3458,(R Z6674 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z663,(R (R Z4642 u45 45) u124 124),(R Z7418 u80 80),Z663⟩,⟨(R u93 Z1592 93),(R Z5351 u63 63),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R u61 Z6075 61),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3690,(R Z6785 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R Z6913 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z4847 u124 124),Z7705,Z932⟩,⟨Z1849,(R Z5614 u106 106),Z1849,Z1849⟩,⟨Z2888,(R (R Z6334 u44 44) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),Z4272,Z7099,(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z4989 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5741 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R u61 Z6531 61),Z3319,Z3319⟩⟩,⟨⟨Z512,(R Z4506 u124 124),(R Z7252 u28 28),Z512⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5255,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2334,(R u61 Z5919 61),Z2334,Z2334⟩,⟨Z3524,Z6724,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z4682,(R (R Z7450 u28 28) u80 80),(R u7 Z716 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5374 u45 45) u106 106),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6134,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3757,(R Z6808 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z6839 u28 28),(R u1 Z18 1)⟩,⟨Z777,Z4738,(R (R Z7485 u44 44) u80 80),Z777⟩,⟨Z1723,Z5403,Z1723,Z1723⟩,⟨(R u117 Z2746 117),(R Z6194 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4097,(R Z6972 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4887 u124 124),(R (R Z7750 u28 28) u44 44),(R u84 Z1007 84)⟩,⟨(R u117 Z1909 117),(R (R Z5652 u63 63) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2955 121),Z6402,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4307 u124 124),Z7157,(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R (R Z5020 u63 63) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2054,(R (R Z5778 u63 63) u106 106),Z2054,Z2054⟩,⟨Z3378,Z6582,Z3378,Z3378⟩⟩,⟨⟨Z576,(R Z4563 u106 106),(R Z7293 u80 80),Z576⟩,⟨(R u84 Z1428 84),(R Z5287 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2441,(R Z5990 u28 28),Z2441,Z2441⟩,⟨Z3606,Z6751,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3899,Z6858,(R u65 Z34 65)⟩,⟨Z859,(R Z4782 u124 124),Z7581,Z859⟩,⟨(R Z1764 u106 106),Z5458,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6246,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z291,Z4211,(R Z7023 u44 44),Z291⟩,⟨(R u93 Z1054 93),(R Z4929 u45 45),Z7779,(R u93 Z1054 93)⟩,⟨Z1954,(R Z5680 u45 45),Z1954,Z1954⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R u61 Z6451 61),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R Z4430 u106 106),(R Z7195 u80 80),Z452⟩,⟨(R u84 Z1227 84),(R Z5049 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,(R (R Z5826 u45 45) u124 124),Z2074,Z2074⟩,⟨Z3430,(R u61 Z6631 61),Z3430,Z3430⟩⟩,⟨⟨Z629,(R Z4602 u107 107),(R Z7399 u80 80),Z629⟩,⟨Z1559,Z5320,Z1559,Z1559⟩,⟨Z2486,(R u61 Z6031 61),Z2486,Z2486⟩,⟨Z3653,Z6770,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,Z6890,(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4827,(R Z7614 u44 44),(R u84 Z901 84)⟩,⟨(R Z1816 u107 107),(R Z5598 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2854 117),(R Z6302 u80 80),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4246 u124 124),(R (R Z7072 u28 28) u80 80),(R u71 Z319 71)⟩,⟨Z1114,(R Z4951 u63 63),(R Z7843 u44 44),Z1114⟩,⟨(R u7 Z1987 7),(R Z5711 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3260 u125 125),Z6502,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z483,(R Z4474 u106 106),Z7222,Z483⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5220 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5862 u63 63) u124 124),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3472,(R u61 (R Z6691 u44 44) 61),Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4646 u45 45) u63 63),(R (R Z7434 u28 28) u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨Z1598,(R Z5355 u45 45),Z1598,Z1598⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6086 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,(R (R Z6789 u44 44) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z156,(R Z4046 u63 63),(R Z6932 u80 80),Z156⟩,⟨(R Z941 u20 20),Z4852,Z7713,(R Z941 u20 20)⟩,⟨(R u116 Z1856 116),(R (R Z5623 u107 107) u124 124),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6350,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4278 u107 107),Z7120,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z4995,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R (R Z5752 u63 63) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z6542 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z525,(R Z4514 u106 106),Z7259,Z525⟩,⟨Z1373,(R Z5260 u45 45),Z1373,Z1373⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 Z5943 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3533,Z6728,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),(R Z4688 u124 124),(R Z7456 u80 80),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z5380 u106 106) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2642 116),(R u61 Z6143 61),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3763,Z6812,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z6843 u28 28),(R u65 Z22 65)⟩,⟨Z781,Z4745,(R Z7524 u28 28),Z781⟩,⟨Z1731,(R Z5410 u124 124),Z1731,Z1731⟩,⟨(R u117 Z2757 117),Z6202,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z247,Z4103,Z6987,Z247⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4893 u63 63),(R (R Z7755 u28 28) u44 44),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1924,Z5660,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6414,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4312 u63 63),Z7166,(R u65 Z422 65)⟩,⟨Z1212,(R Z5030 u45 45),Z1212,Z1212⟩,⟨Z2058,(R (R Z5787 u63 63) u106 106),Z2058,Z2058⟩,⟨Z3385,Z6598,Z3385,Z3385⟩⟩,⟨⟨Z592,(R Z4570 u106 106),(R Z7300 u80 80),Z592⟩,⟨(R u84 Z1437 84),Z5292,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2450 u107 107),Z5998,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3615,Z6755,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R Z6865 u44 44),(R u1 Z38 1)⟩,⟨Z873,Z4788,(R Z7590 u28 28),Z873⟩,⟨Z1770,(R Z5482 u45 45),Z1770,Z1770⟩,⟨(R u126 Z2815 126),(R Z6254 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,(R Z4216 u106 106),Z7039,Z295⟩,⟨(R u117 (R u93 Z1067 93) 117),Z4934,Z7800,(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1963,(R (R Z5686 u45 45) u63 63),Z1963,Z1963⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u61 Z6467 61),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z457,(R Z4438 u45 45),(R Z7199 u80 80),Z457⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5193,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2078,(R (R Z5835 u45 45) u124 124),Z2078,Z2078⟩,⟨Z3441,(R u61 (R Z6639 u44 44) 61),Z3441,Z3441⟩⟩,⟨⟨(R u93 Z637 93),(R Z4622 u45 45),(R Z7403 u80 80),(R u93 Z637 93)⟩,⟨(R u93 Z1581 93),Z5340,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6046,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3665,Z6774,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,Z6896,(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z4832,Z7636,(R u84 Z905 84)⟩,⟨Z1822,Z5605,Z1822,Z1822⟩,⟨Z2860,(R (R u61 (R Z6311 u28 28) 61) u80 80),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z324 71),Z4254,(R (R Z7078 u44 44) u80 80),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),Z4960,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5716 u63 63) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3293 126),(R u61 Z6511 61),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4483 u45 45),Z7240,(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),(R Z5239 u45 45),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),(R u61 Z5875 61),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3491,Z6713,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4654,(R (R Z7440 u44 44) u80 80),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5362 u63 63),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6102,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3712,(R Z6796 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4060,(R Z6937 u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),(R Z4858 u63 63),(R Z7727 u44 44),(R u84 Z947 84)⟩,⟨(R u116 Z1863 116),(R Z5629 u45 45),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2911 116),Z6366,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4285,(R Z7130 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5001 u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,(R (R Z5761 u45 45) u106 106),Z2036,Z2036⟩,⟨Z3335,(R Z6550 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z544 u107 107),(R Z4523 u45 45),Z7267,(R Z544 u107 107)⟩,⟨Z1385,(R (R Z5268 u106 106) u107 107),Z1385,Z1385⟩,⟨Z2401,(R u61 Z5959 61),Z2401,Z2401⟩,⟨Z3547,Z6737,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z4699,(R Z7463 u80 80),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5388 u107 107) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),(R u61 (R Z6155 u44 44) 61),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3780,Z6817,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R Z6829 u28 28),(R u1 Z7 1)⟩,⟨Z761,(R Z4722 u124 124),(R Z7471 u80 80),Z761⟩,⟨(R u65 Z1703 65),(R (R Z5395 u45 45) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R u61 Z6175 61) u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),Z4074,(R (R Z6942 u44 44) u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z999 84),(R (R Z4866 u106 106) u124 124),(R Z7742 u28 28),(R u84 Z999 84)⟩,⟨(R (R Z1896 u45 45) u53 53),(R Z5636 u124 124),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u116 Z2921 116),Z6378,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4291,Z7147,(R u71 Z364 71)⟩,⟨Z1184,(R Z5010 u124 124),Z1184,Z1184⟩,⟨Z2046,(R (R (R Z5767 u45 45) u63 63) u106 106),Z2046,Z2046⟩,⟨Z3353,(R u61 (R Z6559 u28 28) 61),Z3353,Z3353⟩⟩,⟨⟨Z551,Z4542,(R Z7274 u44 44),Z551⟩,⟨Z1392,(R Z5274 u106 106),Z1392,Z1392⟩,⟨(R Z2426 u63 63),(R (R u61 Z5971 61) u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3566,Z6742,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z6849,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4771,(R Z7542 u44 44),(R u1 Z814 1)⟩,⟨Z1751,(R Z5433 u106 106),Z1751,Z1751⟩,⟨(R (R u117 Z2767 117) u125 125),(R u61 Z6215 61),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4118 u63 63),(R Z6996 u28 28),Z270⟩,⟨(R u84 Z1017 84),Z4921,(R (R Z7765 u28 28) u44 44),(R u84 Z1017 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5665 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3055 121),Z6430,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4338 u45 45),Z7182,(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5039,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2067,(R (R Z5805 u107 107) u124 124),Z2067,Z2067⟩,⟨Z3413,Z6610,Z3413,Z3413⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4583 u106 106) u124 124),Z7346,(R Z598 u80 80)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5302 u63 63),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2463,Z6010,Z2463,Z2463⟩,⟨Z3620,(R Z6760 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,Z6875,(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z4793,Z7602,(R Z887 u20 20)⟩,⟨Z1787,(R Z5506 u124 124),Z1787,Z1787⟩,⟨Z2832,(R u61 Z6275 61),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z306 7),Z4226,Z7046,(R u7 Z306 7)⟩,⟨Z1088,Z4941,(R Z7819 u44 44),Z1088⟩,⟨(R Z1974 u110 110),(R Z5697 u63 63),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3247,Z6482,Z3247,Z3247⟩⟩,⟨⟨Z462,Z4451,Z7208,Z462⟩,⟨(R u121 Z1277 121),Z5202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3454,Z6662,Z3454,Z3454⟩⟩,⟨⟨Z653,(R Z4631 u45 45),(R Z7415 u80 80),Z653⟩,⟨Z1589,Z5346,Z1589,Z1589⟩,⟨(R u121 (R u117 Z2538 117) 121),(R u61 (R Z6063 u28 28) 61),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3677,(R Z6782 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,Z6909,(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z4839 u106 106),(R (R Z7693 u28 28) u44 44),Z915⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5610 u106 106),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u117 Z2866 117),(R (R u61 Z6323 61) u80 80),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4267,Z7090,(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z4983 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R Z5731 u45 45) u63 63),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3315 u124 124),Z6522,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z500,Z4494,(R Z7249 u28 28),Z500⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R (R Z2293 u107 107) u124 124),(R u61 Z5907 61),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3505,Z6720,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z4670 u63 63),(R (R Z7447 u28 28) u80 80),(R u7 Z710 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5370,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2611,Z6126,Z2611,Z2611⟩,⟨Z3750,(R Z6802 u44 44),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z6833,(R u1 Z15 1)⟩,⟨Z771,(R (R Z4731 u63 63) u124 124),(R Z7480 u80 80),Z771⟩,⟨Z1717,Z5400,Z1717,Z1717⟩,⟨(R u116 (R u84 Z2708 84) 116),(R u61 Z6187 61),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4086 u107 107),Z6963,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4882 u45 45) u63 63),(R Z7747 u28 28),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1902,(R Z5642 u63 63),Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6390,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z4303,Z7153,Z387⟩,⟨Z1198,(R Z5015 u106 106),Z1198,Z1198⟩,⟨Z2050,(R (R Z5773 u63 63) u106 106),Z2050,Z2050⟩,⟨Z3372,Z6574,Z3372,Z3372⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4558 u45 45) u106 106),Z7284,(R (R Z571 u28 28) u44 44)⟩,⟨Z1423,(R (R Z5284 u63 63) u107 107),Z1423,Z1423⟩,⟨Z2431,Z5982,Z2431,Z2431⟩,⟨Z3572,Z6747,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z6853,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4777,(R Z7557 u44 44),(R u65 Z843 65)⟩,⟨Z1761,(R Z5445 u107 107),Z1761,Z1761⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6230,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z288,Z4203,Z7016,Z288⟩,⟨(R (R Z1049 u29 29) u53 53),Z4926,Z7776,(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5671 u63 63) u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z6438,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z446,(R Z4363 u124 124),(R (R Z7192 u28 28) u80 80),Z446⟩,⟨Z1224,Z5044,Z1224,Z1224⟩,⟨Z2071,(R Z5820 u45 45),Z2071,Z2071⟩,⟨Z3425,Z6618,Z3425,Z3425⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R (R Z4590 u45 45) u107 107),Z7378,(R (R Z624 u29 29) u45 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5314,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6018,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3645,Z6765,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3971 u63 63),Z6884,(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z4798 u63 63),Z7609,(R u84 Z894 84)⟩,⟨(R Z1813 u107 107),Z5595,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z6294 u80 80),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4235,(R Z7068 u80 80),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4946,(R Z7827 u44 44),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z5708 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3257,(R u61 (R Z6495 u28 28) 61),Z3257,Z3257⟩⟩,⟨⟨Z477,(R Z4466 u63 63),(R Z7217 u28 28),Z477⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5212 u106 106),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R Z5855 u124 124),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3469,(R u61 (R Z6675 u44 44) 61),Z3469,Z3469⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4643 u45 45) u124 124),(R (R Z7419 u44 44) u80 80),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1594 93),Z5352,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2547 121),(R u61 Z6079 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R Z6786 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,Z6916,(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z4848 u63 63),Z7707,Z935⟩,⟨(R u116 Z1850 116),(R (R Z5615 u106 106) u124 124),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R u61 (R Z6335 u44 44) 61) u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4274 u106 106),Z7100,Z334⟩,⟨(R u7 Z1148 7),(R Z4990 u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z5742 u63 63),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R u61 (R Z6535 u28 28) 61),Z3321,Z3321⟩⟩,⟨⟨Z514,(R Z4507 u124 124),(R (R Z7253 u28 28) u44 44),Z514⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5256 u124 124),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2336,(R u61 Z5931 61),Z2336,Z2336⟩,⟨Z3528,Z6725,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),Z4683,(R (R Z7452 u28 28) u80 80),(R u7 Z719 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5375 u106 106),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R u61 Z6135 61),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3759,Z6809,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z6840 u28 28),(R u65 Z19 65)⟩,⟨Z778,Z4740,Z7494,Z778⟩,⟨Z1724,Z5405,Z1724,Z1724⟩,⟨(R u117 Z2748 117),(R u61 (R Z6195 u28 28) 61),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4098,Z6976,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4888 u63 63),(R Z7751 u28 28),(R u84 Z1008 84)⟩,⟨(R u117 Z1911 117),(R Z5653 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),Z6406,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u124 124),Z7160,(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R (R Z5021 u45 45) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2055,(R Z5780 u106 106),Z2055,Z2055⟩,⟨Z3380,(R u61 Z6583 61),Z3380,Z3380⟩⟩,⟨⟨Z582,(R Z4566 u106 106),(R Z7294 u80 80),Z582⟩,⟨(R u84 Z1431 84),(R Z5289 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2443,(R u61 (R Z5991 u28 28) 61),Z2443,Z2443⟩,⟨Z3610,Z6752,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3911,(R Z6859 u44 44),Z35⟩,⟨Z864,(R Z4783 u63 63),Z7583,Z864⟩,⟨Z1765,(R Z5462 u124 124),Z1765,Z1765⟩,⟨(R u126 Z2809 126),(R u61 Z6247 61),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z292,(R Z4213 u106 106),(R Z7027 u44 44),Z292⟩,⟨(R u117 Z1056 117),Z4930,(R Z7787 u44 44),(R u117 Z1056 117)⟩,⟨Z1956,(R Z5682 u45 45),Z1956,Z1956⟩,⟨(R u126 Z3200 126),(R u61 (R Z6455 u28 28) 61),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,(R Z4431 u106 106),(R Z7196 u80 80),Z453⟩,⟨Z1228,(R Z5054 u124 124),Z1228,Z1228⟩,⟨Z2075,(R (R Z5827 u45 45) u63 63),Z2075,Z2075⟩,⟨Z3433,Z6634,Z3433,Z3433⟩⟩,⟨⟨(R u93 Z631 93),(R Z4610 u107 107),(R Z7400 u80 80),(R u93 Z631 93)⟩,⟨(R Z1574 u29 29),Z5321,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2488,Z6038,Z2488,Z2488⟩,⟨Z3656,Z6771,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,Z6893,(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z4828 u106 106),(R Z7623 u44 44),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),(R Z5600 u45 45),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2855 117),(R Z6306 u80 80),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4247 u124 124),(R Z7074 u80 80),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z4954,(R Z7845 u44 44),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5712 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3261 u125 125),Z6506,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z487,(R Z4478 u107 107),(R Z7223 u44 44),Z487⟩,⟨Z1317,(R Z5221 u63 63),Z1317,Z1317⟩,⟨Z2207,(R Z5866 u124 124),Z2207,Z2207⟩,⟨Z3475,(R Z6698 u44 44),Z3475,Z3475⟩⟩,⟨⟨Z683,(R (R Z4648 u45 45) u63 63),(R Z7436 u80 80),Z683⟩,⟨Z1604,Z5356,Z1604,Z1604⟩,⟨Z2560,(R u61 (R Z6087 u44 44) 61),Z2560,Z2560⟩,⟨Z3707,(R Z6790 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z159,Z4054,(R Z6933 u80 80),Z159⟩,⟨(R Z942 u20 20),Z4853,(R Z7714 u44 44),(R Z942 u20 20)⟩,⟨(R u116 Z1858 116),(R Z5625 u45 45),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2908,Z6358,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z339 7),(R Z4281 u45 45),Z7121,(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z4996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R (R Z5753 u45 45) u106 106) u107 107),Z2030,Z2030⟩,⟨Z3327,(R u61 (R Z6543 u28 28) 61),Z3327,Z3327⟩⟩,⟨⟨Z540,(R Z4515 u106 106),Z7260,Z540⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨(R (R Z2345 u110 110) u125 125),(R u61 Z5951 61),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3534,Z6731,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R Z4690 u63 63),(R (R Z7457 u44 44) u80 80),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5381 u63 63) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),Z6146,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3764,Z6813,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R Z6844 u28 28) u44 44),(R u65 Z23 65)⟩,⟨Z782,Z4748,(R Z7526 u28 28),Z782⟩,⟨Z1734,(R Z5415 u124 124),Z1734,Z1734⟩,⟨(R u117 Z2758 117),(R u61 Z6203 61),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z262,Z4110,Z6989,Z262⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4896 u124 124),(R (R Z7759 u28 28) u44 44),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1925,(R Z5661 u124 124),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R u61 Z6415 61),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4318,(R Z7173 u80 80),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),(R Z5031 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2059,(R (R (R Z5788 u63 63) u106 106) u124 124),Z2059,Z2059⟩,⟨Z3386,(R u61 Z6599 61),Z3386,Z3386⟩⟩,⟨⟨(R Z593 u80 80),(R Z4571 u106 106),(R Z7301 u80 80),(R Z593 u80 80)⟩,⟨(R Z1443 u124 124),Z5295,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2451,Z6002,Z2451,Z2451⟩,⟨Z3616,Z6756,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3935 u106 106),Z6869,(R u1 Z39 1)⟩,⟨Z882,(R Z4789 u106 106),(R Z7592 u28 28),Z882⟩,⟨Z1771,(R (R Z5486 u45 45) u124 124),Z1771,Z1771⟩,⟨(R u126 Z2816 126),(R u61 (R Z6255 u28 28) 61),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R Z4218 u107 107),Z7040,Z296⟩,⟨Z1076,(R Z4935 u124 124),(R Z7808 u44 44),Z1076⟩,⟨Z1966,Z5690,Z1966,Z1966⟩,⟨Z3242,(R u61 Z6471 61),Z3242,Z3242⟩⟩,⟨⟨Z458,(R Z4439 u45 45),(R Z7201 u80 80),Z458⟩,⟨(R u121 Z1270 121),Z5197,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R (R Z5836 u45 45) u63 63),Z2079,Z2079⟩,⟨Z3443,Z6642,Z3443,Z3443⟩⟩,⟨⟨(R u93 Z641 93),(R Z4625 u45 45),(R (R Z7407 u44 44) u80 80),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z5341,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6050,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3670,(R Z6775 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,Z4006,(R Z6902 u80 80),Z87⟩,⟨(R u84 Z906 84),Z4835,Z7667,(R u84 Z906 84)⟩,⟨Z1825,(R Z5606 u124 124),Z1825,Z1825⟩,⟨(R u117 Z2862 117),(R (R u61 Z6315 61) u80 80),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4256,(R Z7079 u80 80),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z4963,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R Z5723 u107 107) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3294 126),Z6514,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4484 u45 45),Z7241,(R Z491 u106 106)⟩,⟨(R Z1337 u94 94),Z5240,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2286,(R u61 Z5883 61),Z2286,Z2286⟩,⟨Z3498,Z6714,Z3498,Z3498⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4655,(R Z7441 u80 80),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5363 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6110 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z6797,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4062,(R Z6938 u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),(R (R Z4860 u45 45) u106 106),(R Z7734 u28 28),(R u84 Z952 84)⟩,⟨(R u116 Z1864 116),(R (R Z5630 u45 45) u124 124),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2912,Z6370,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z343 7),Z4286,(R Z7132 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5002 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,(R (R Z5762 u45 45) u106 106),Z2038,Z2038⟩,⟨Z3337,(R u61 (R Z6551 u28 28) 61),Z3337,Z3337⟩⟩,⟨⟨(R Z545 u107 107),Z4526,(R Z7268 u44 44),(R Z545 u107 107)⟩,⟨Z1388,(R (R Z5269 u45 45) u106 106),Z1388,Z1388⟩,⟨Z2406,Z5962,Z2406,Z2406⟩,⟨Z3548,(R Z6738 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R Z4702 u124 124),(R (R Z7464 u44 44) u80 80),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5390 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),Z6158,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3782,(R Z6819 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35786 ok35786)
