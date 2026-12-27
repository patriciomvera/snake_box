import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s36366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 104460584468502) (lf 57349)) (node (lf 125906229436549) (lf 1026930676404617288) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 963872583295090746) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 1130494775867523092) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155085) (lf 1116991671687872523) (lf 999907975907491910) (lf 1155085)) (node (lf 846771849111306380) (lf 8412553061706957799468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410416455883) (lf 918844283602698312) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 1130500274499485732) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 981896874993221643) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856916) (lf 8412580087702768582708) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134419) (lf 8043744303011894837332) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 16845832296) (lf 3383707) (lf 3383707))) (node (node (lf 990879889287708812) (lf 136348502524010) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685058221) (lf 900819989488533558) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1117019159479009382) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 101164197412872) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 105563317919808) (lf 8781650062872800903194) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1035944472729141332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1116994970223198266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843598311496) (lf 137999849668630) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 647185) (lf 100064618856502) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 900814490588217388) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 8265123239698251857992) (lf 13758931085) (lf 13758931085)) (node (lf 16712130775) (lf 138001058676774) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 116557293109332) (lf 14295408773) (lf 14295408773)) (node (lf 135802505339063) (lf 9150503893848021368884) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151127) (lf 9150611997831264501844) (lf 5839151127) (lf 5839151127)) (node (lf 3293455) (lf 138001863475268) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293649) (lf 1035922482496585772) (lf 53330676293649) (lf 53330676293649)) (node (lf 105565935583414) (lf 9150548930943806783542) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195735) (lf 1103475376321282056) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227973) (lf 1071933684510277644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 10201653374) (lf 999900283486847014) (lf 11074084997)) (node (lf 1400875) (lf 1035951069798908000) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 8486421113790339317824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324271) (lf 1130491477735243802) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113261375783046) (lf 1116994970222805003) (lf 113261375783046) (lf 113261375783046)) (node (lf 11879702701) (lf 954857686116761644) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 1117002666804592712) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 1103486373719425066) (lf 2056413) (lf 2056413))) (node (node (lf 101165808427156) (lf 117656804900950) (lf 101165808427156) (lf 101165808427156)) (node (lf 136901614297241) (lf 9150593965840568942644) (lf 136901614297241) (lf 136901614297241)) (node (lf 5839167561) (lf 8486529212276024311894) (lf 5839167561) (lf 5839167561)) (node (lf 3293467) (lf 138004682096744) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 864791194214334518) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 7527136375461634375738) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821409) (lf 134699302060040) (lf 17248821409) (lf 17248821409)) (node (lf 3342681) (lf 7453250294686092181516) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 104465953521726) (lf 1630343)) (node (lf 102266259726498) (lf 8264952087519248678956) (lf 102266259726498) (lf 102266259726498)) (node (lf 13490512069) (lf 981890280339488832) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 1130493677161185312) (lf 679987) (lf 679987))) (node (node (lf 1319057) (lf 105562176995392) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 1008900882987483180) (lf 3959873587) (lf 3959873587)) (node (lf 15101141137) (lf 981896876067078220) (lf 15101141137) (lf 15101141137)) (node (lf 2105569) (lf 1103490772168654896) (lf 2105569) (lf 2105569))) (node (node (lf 10805797013) (lf 123152416636939) (lf 10805797013) (lf 10805797013)) (node (lf 1414164371814563866) (lf 837769594705231926) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 1035947769519194202) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 828752500516749320) (lf 3309867) (lf 3309867))) (node (node (lf 10773348923200854310916) (lf 102264782798906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 900822188511789114) (lf 15235326147) (lf 15235326147)) (node (lf 7047258149) (lf 138001058463756) (lf 7047258149) (lf 7047258149)) (node (lf 3342697) (lf 8781650055176219508748) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 122052770775062) (lf 155659)) (node (lf 56628540137507) (lf 109961364357192) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840344261) (lf 981886980462428218) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 138001058529300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797121270329483274) (lf 864791188308672523) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288719399) (lf 7527136367765052981292) (lf 3288719399) (lf 3288719399)) (node (lf 113263389532354) (lf 8412670170690432434248) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 1103489671851704356) (lf 2007253) (lf 2007253))) (node (node (lf 10268876947) (lf 1035940073541779532) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 7896107282434980642868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933397) (lf 9150548947436481200212) (lf 5704933397) (lf 5704933397)) (node (lf 3260681) (lf 1130512370872401982) (lf 3260681) (lf 3260681))) (node (node (lf 990895282853150860) (lf 136348502573176) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356244535) (lf 918834386655871030) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 1130480481410842632) (lf 1810637) (lf 1810637)) (node (lf 3522875) (lf 855758702970912776) (lf 3522875) (lf 3522875)))) (node (node (node (lf 873787397950718084) (lf 112160387203083) (lf 855771897110446112) (lf 873787397950718084)) (node (lf 12416589991) (lf 981902376712224854) (lf 12416589991) (lf 12416589991)) (node (lf 98530627489893313900199942) (lf 7822320312737077985344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 16443179030) (lf 7181262891) (lf 7181262891))) (node (node (lf 253959) (lf 954865384644313146) (lf 253959) (lf 253959)) (node (lf 12819226791) (lf 7896125292435443646508) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 8412724213885960978504) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 1103490771497566246) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 116557293273172) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107986675685277862) (lf 954862084163272756) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232641470487) (lf 1117009263874359380) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227925) (lf 1130525565549002822) (lf 3227925) (lf 3227925))) (node (node (lf 10625756967207516225552) (lf 864790094702706740) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 981884782781349942) (lf 1581121) (lf 1581121)) (node (lf 123160269373654) (lf 134702523547656) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227975) (lf 7010456379322219577356) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 837764092583575563) (lf 8191246172719034187814) (lf 13221601413)) (node (lf 58827831877675) (lf 1035953268822163556) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 7896161332227578953792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503584176538449985582) (lf 1130496975293464602) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288473613) (lf 954868683179196480) (lf 3288473613) (lf 3288473613)) (node (lf 1450157) (lf 8412679162496524402732) (lf 1450157) (lf 1450157)) (node (lf 13893214409) (lf 8265096220299510841420) (lf 13893214409) (lf 13893214409)) (node (lf 2105533) (lf 1103490771766001706) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1116991672091082804) (lf 12416622745) (lf 12416622745)) (node (lf 8120885321) (lf 1035945569153761366) (lf 8120885321) (lf 8120885321)) (node (lf 3277089) (lf 630578721601978376) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 963870386016665654) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 8265006138411358617658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181475939) (lf 137998104707084) (lf 7181475939) (lf 7181475939)) (node (lf 3539291) (lf 7453277316283856453644) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205138888510980100) (lf 819754091852234763) (lf 1071965575314260038) (lf 9740205138888510980100)) (node (lf 3288703019) (lf 7527091331768779194412) (lf 3288703019) (lf 3288703019)) (node (lf 110514207752328) (lf 1026926275271098432) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007267) (lf 138001058627616) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 963880280480464968) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1026915281496997932) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8486511192379956658252) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 134701986414640) (lf 3195139) (lf 3195139))) (node (node (lf 10403094669) (lf 123153758814219) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 7896071254737473241142) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 747672311913824264) (lf 3260721) (lf 3260721))) (node (node (lf 99517413499043) (lf 954868684320047168) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 918836585679126586) (lf 14161633475) (lf 14161633475)) (node (lf 134155788370116) (lf 1130511268005314572) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342703) (lf 891794097059708948) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 855785094605422618) (lf 548899)) (node (lf 10847144912193109417990) (lf 1008918476918358092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 1008908578226700346) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 1130514567077117972) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 963870384875814966) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 8412580083304722071596) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 954873080621727816) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 1130514568150859812) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 1117004866834595916) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 981901274113589332) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 138001460822078) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 864785696656195628) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 8412670160794827784246) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 137997836271624) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 7453376393276635529224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 125354526932999) (lf 828753601907441700) (lf 4630585349)) (node (lf 11879620745) (lf 117657945587798) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 900825485704495168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876621) (lf 134703328296982) (lf 876621) (lf 876621))) (node (node (lf 647215) (lf 981886979388424203) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1008916276150272072) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477940) (lf 1130525563401519142) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10256777044239291965446) (lf 1026938371845161046) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 8412679166894570913844) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 981902373625217110) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 1130534361642156102) (lf 3227927) (lf 3227927))) (node (node (lf 12953329809) (lf 963869286505037876) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028256) (lf 1026920777712959542) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1103489669972656136) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 8781343810401557757964) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 981879282806915079) (lf 891806191687614506) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 1117019161626607718) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 40136939708425) (lf 9150539929242110165056) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 1130507970409906202) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 981890277923356683) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 8412697176895033917484) (lf 12953460881) (lf 12953460881)) (node (lf 1695945) (lf 9150539935839179931724) (lf 1695945) (lf 1695945)) (node (lf 1153058959936684220) (lf 134701583761450) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10404368998033136959498) (lf 1117012562409111563) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711688377) (lf 7822257256844736544822) (lf 16711688377) (lf 16711688377)) (node (lf 8120967241) (lf 1117010363788755030) (lf 8120967241) (lf 8120967241)) (node (lf 3227943) (lf 891787497707847688) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 100065759543350) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 864793391492759610) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103472078054785036) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 7453340366678639755276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004101) (lf 918833289090400308) (lf 8191246185913173721150) (lf 13490004101)) (node (lf 3288702989) (lf 819749697295401004) (lf 3288702989) (lf 3288702989)) (node (lf 58829979623499) (lf 105561572851776) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 1130514567882424352) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1035937872303685643) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 94566456573996) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1026932872340865100) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 138001461477438) (lf 3260675) (lf 3260675))) (node (node (lf 10805747853) (lf 1117018059967332359) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 864791191127326774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 1035951068054077536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424565) (lf 828759097586614280) (lf 3424565) (lf 3424565))) (node (node (lf 11611185285) (lf 1026926278358106176) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 8043735281518988918842) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 999890383049900054) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 94568200896523) (lf 7453340374375221149722) (lf 1335429)) (node (lf 12282355879) (lf 1117004867975446604) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 1026922978078392378) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 1130534358286712852) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758734477) (lf 1035927976698888203) (lf 13758734477) (lf 13758734477)) (node (lf 7449600047) (lf 7896107278036934131756) (lf 7449600047) (lf 7449600047)) (node (lf 13758980293) (lf 8486466154184659615816) (lf 13758980293) (lf 13758980293)) (node (lf 8523800631) (lf 1130496976098770982) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 1008922873824018516) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503578662) (lf 8043699249423435006004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 9150593983432754987092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 1130514570298343492) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 963864888458526764) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 8265105215404137693238) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 1103472077786349576) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522881) (lf 1071931485487693832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 126454038577163) (lf 855785095410728998) (lf 2483200005)) (node (lf 96768164659336) (lf 1026940572009267290) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486189767) (lf 7896125303430559924288) (lf 127007486189767) (lf 127007486189767)) (node (lf 630829) (lf 138003608223766) (lf 630829) (lf 630829))) (node (node (lf 1695889) (lf 102261695397895) (lf 1695889) (lf 1695889)) (node (lf 1369121227842879504) (lf 7896161321232462676012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1827023) (lf 1026930674659786824) (lf 1827023) (lf 1827023)) (node (lf 140754200461496) (lf 1130534359494672422) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715094446217) (lf 117656804737110) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 8412697181293080428596) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254360342726) (lf 8486511197877514797142) (lf 135254360342726) (lf 135254360342726)) (node (lf 3162395) (lf 134705073422430) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454617) (lf 98966247915572) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389105) (lf 1035927978309894198) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 1103492968507588616) (lf 17248821471) (lf 17248821471)) (node (lf 3408215) (lf 8191102043237306908684) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 1026915282100977708) (lf 882802290967740464) (lf 319495)) (node (lf 837765199746654370) (lf 136349643423864) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7047028805) (lf 9150548936441364922432) (lf 7047028805) (lf 7047028805)) (node (lf 2105521) (lf 1130514567479771162) (lf 2105521) (lf 2105521))) (node (node (lf 10805715081) (lf 1035933474257109003) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 981879285223211052) (lf 1466419) (lf 1466419)) (node (lf 1843405) (lf 8486466156383682871372) (lf 1843405) (lf 1843405)) (node (lf 1720444884563509310) (lf 1103486374122078256) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698111123) (lf 1026943867054456843) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 8412553067204515938358) (lf 1531963) (lf 1531963)) (node (lf 1549304248956272712) (lf 1026940568922259546) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3162411) (lf 7305604282303086018568) (lf 3162411) (lf 3162411))) (node (node (lf 55528894275619) (lf 900822190256619578) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570617411) (lf 8265042167208377647162) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 1130496974353940492) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 8781541968785162420236) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 1026919680147488820) (lf 891820485338775620) (lf 106507)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 8412634141893413404744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 109960223506504) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 837768493851426868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 9150621000632472748108) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935))) (node (node (lf 14832377997) (lf 126450951569419) (lf 14832377997) (lf 14832377997)) (node (lf 1548475) (lf 8265042165009354391606) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 1035953267077333092) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 882806691161735176) (lf 3408183) (lf 3408183))) (node (node (lf 15369281669) (lf 918844285347528776) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 9150539925943575281722) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365607) (lf 137998641578004) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408249) (lf 12348882966) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 891820483057057814) (lf 155653)) (node (lf 8412526040113556504708) (lf 1035937875659374664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 8265123232001670463546) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 1130496974890811412) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 98964502642699) (lf 8781650087062056714310) (lf 9887652990688889487364)) (node (lf 846773498580074636) (lf 837764095804915756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410282221763) (lf 7896161336625625464904) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 134702523777060) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1243022085866012676) (lf 1008918475777507404) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 169328347742228) (lf 864790091615698996) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 8265105231896812109908) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 138004682702958) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200020) (lf 136347495776267) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1548469) (lf 7822338321638029361206) (lf 1548469) (lf 1548469)) (node (lf 1843421) (lf 126452293779558) (lf 1843421) (lf 1843421)) (node (lf 3391803) (lf 7231979435594699227144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 105563317338123) (lf 828753601639006240) (lf 1335443)) (node (lf 11879637157) (lf 116558433960020) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167501956) (lf 102263037968442) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621361843598295112) (lf 138000118136854) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 253963) (lf 100064014286859) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 14832738445) (lf 8412697192288196706376) (lf 14832738445) (lf 14832738445)) (node (lf 16712130743) (lf 1103486373450989606) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295670933) (lf 116555346771979) (lf 14295670933) (lf 14295670933)) (node (lf 855785096552530086) (lf 7896161325630509187124) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6376054855) (lf 1026937271729553492) (lf 6376054855) (lf 6376054855)) (node (lf 3326223) (lf 1130534361507938372) (lf 3326223) (lf 3326223))) (node (node (lf 1297071879269629968) (lf 94568201404460) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 105565935583406) (lf 963870384271835190) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025195727) (lf 1130496974085505032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 6125012663782550487052) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 10201579531) (lf 101166210678822) (lf 13221568645)) (node (lf 32438747504683) (lf 123155503726688) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 918839884214009920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291535) (lf 1130493676758532122) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 102263642112058) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 9150539918246993887276) (lf 1450159) (lf 1450159)) (node (lf 14966972615) (lf 109959619362888) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 1130507971483648042) (lf 2056381) (lf 2056381))) (node (node (lf 101165338624136) (lf 117656200593419) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 1026919678201331764) (lf 12953526453) (lf 12953526453)) (node (lf 8120885333) (lf 1026938369899003990) (lf 8120885333) (lf 8120885333)) (node (lf 3178785) (lf 828739306377019400) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 900819991233364022) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695649) (lf 7822284280641524072506) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 137997836943368) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391835) (lf 8191120057635816423436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 94566456066055) (lf 1071961177267748926) (lf 1122313)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 8412724209487914467392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 1130494776672829472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1450129) (lf 105561572507659) (lf 1450129) (lf 1450129)) (node (lf 3959840803) (lf 8486529189186280128556) (lf 3959840803) (lf 3959840803)) (node (lf 1646737) (lf 9150566957436944203852) (lf 1646737) (lf 1646737)) (node (lf 2105537) (lf 1130512369932877872) (lf 2105537) (lf 2105537))) (node (node (lf 10805797005) (lf 1117015861950873696) (lf 10805797005) (lf 10805797005)) (node (lf 1414162721943142426) (lf 7379562420672666271798) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 1117012562409242714) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 7305649318299359805448) (lf 3178801) (lf 3178801))) (node (node (lf 11611185315) (lf 1116994972370796602) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 7822338323837052616762) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1103486371706159116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441003) (lf 1071933684510949388) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 828753601236353050) (lf 286731)) (node (lf 56628540203047) (lf 954875281389813836) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 9150566947541339553850) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 1130507970007253012) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887797121270128132100) (lf 900819990092513334) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228259887) (lf 7822284272944942678060) (lf 4228259887) (lf 4228259887)) (node (lf 119860593524939) (lf 8486457146985404858440) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007221) (lf 1103490771363348516) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190675) (lf 1035940071326973963) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 8265042163909842763828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 963886876946251860) (lf 5704818709) (lf 5704818709)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 136347898544139) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 9150503894947532996662) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 7305793433487435923464) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 116558434197588) (lf 882793494874718240) (lf 872488965)) (node (lf 11879637129) (lf 1008923974476496982) (lf 11879637129) (lf 11879637129)) (node (lf 98531217785703672605851654) (lf 7896107289032050409536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 16845832214) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 963872583899070522) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 8486511190180933402696) (lf 6375989323) (lf 6375989323)) (node (lf 1117028512710705334) (lf 1130512369261789222) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256632915856606773254) (lf 116556688949259) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974287311014) (lf 9150539922645040398388) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 116556689129556) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 134703462809670) (lf 3326229) (lf 3326229))) (node (node (lf 10805780625) (lf 900818891721736244) (lf 10805780625) (lf 10805780625)) (node (lf 35738356162593) (lf 8412724203990356328502) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373646) (lf 138001058430984) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260743) (lf 7305604284502109274124) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 900814492534374444) (lf 891803992664358950) (lf 11074183301)) (node (lf 58827831894059) (lf 125354526982244) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 1130500273828397082) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731785) (lf 954868679756480523) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 8486466138791496826924) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101190349) (lf 8412670172889455689804) (lf 15101190349) (lf 15101190349)) (node (lf 2007261) (lf 1130512369530224682) (lf 2007261) (lf 2007261))) (node (node (lf 50031738740763) (lf 1035947767908483083) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 7084387493895012302902) (lf 16711622837) (lf 16711622837)) (node (lf 6510256201) (lf 9150621006130030886998) (lf 6510256201) (lf 6510256201)) (node (lf 3227941) (lf 7305577260705321746440) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 1008906382290452534) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 8412580091001303466042) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181492323) (lf 1103466580496564236) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 855785093665898508) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188989884648439812) (lf 837768490630152203) (lf 122058139566174) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9150611986836148224064) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1130507970812559392) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 1008916276754251848) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 1035922479409578028) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1008918473831350348) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 138000521297968) (lf 3219847) (lf 3219847))) (node (node (lf 12684845205) (lf 1035953267681312868) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 8043645207327418089526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1026943867457142880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 828755799051681800) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565667) (lf 963875883574804544) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 9150503897146556252218) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370084) (lf 1103490769752735756) (lf 134155788370084) (lf 134155788370084)) (node (lf 3482023) (lf 891797393312530454) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 909828290133966874) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1026932875427872844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 9150593969139103825978) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 1130525562193559572) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11610988677) (lf 1008906381149601846) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 864785693569187884) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 8043744296414825070664) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1130525563267301412) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 1117004865827602443) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 900818889976905780) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 981901275455766612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244301) (lf 1130534361105285182) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 900814493675225132) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 954863183674900534) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701903) (lf 1130488177992351752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375425) (lf 8191246156226359771144) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 125354527219812) (lf 891802893152731172) (lf 1409392645)) (node (lf 12416491657) (lf 1117010365533585494) (lf 12416491657) (lf 12416491657)) (node (lf 118210990497987) (lf 9150485886046581620800) (lf 118210990497987) (lf 118210990497987)) (node (lf 876589) (lf 134703462531094) (lf 876589) (lf 876589))) (node (node (lf 81605370723245044590002182) (lf 1008908580172857402) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 918828889097732140) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 134701315325990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84023517546408279781031942) (lf 1026938369496236043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 963869283418030132) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 9150566962934502342742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277079) (lf 1130525565817438282) (lf 3277079) (lf 3277079))) (node (node (lf 15100813457) (lf 1008905282778824756) (lf 15100813457) (lf 15100813457)) (node (lf 175926222913568) (lf 9150611981338590085174) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 1130511267736879112) (lf 6510338081) (lf 6510338081)) (node (lf 3195211) (lf 7453205258689818394636) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 981879285827190828) (lf 909820590197129258) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 126454038773862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028807) (lf 8265105220901695832128) (lf 7047028807) (lf 7047028807)) (node (lf 2105583) (lf 1130511268944838682) (lf 2105583) (lf 2105583))) (node (node (lf 10805715085) (lf 1008911878707740736) (lf 10805715085) (lf 10805715085)) (node (lf 1581233) (lf 8486484153190006341676) (lf 1581233) (lf 1581233)) (node (lf 1843407) (lf 954875279644983372) (lf 1843407) (lf 1843407)) (node (lf 69826438225983) (lf 138000118644778) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404369013426501148682) (lf 119855828156506) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136902151184537) (lf 7896044233139708969014) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449786155080) (lf 8412724223781565628506) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3260711) (lf 999873890375352328) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 1116992773347541046) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 7822320309438543102010) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130493675819008012) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 8781505939988143390732) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10268844169) (lf 954862086109429812) (lf 891817186803892286) (lf 10268844169)) (node (lf 97318390292645) (lf 819749698637578284) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174300739) (lf 1116998269160849472) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023635) (lf 1130525562998865952) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 109958276907015) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8043600170231632674868) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 9150611993433217990732) (lf 5839151171) (lf 5839151171)) (node (lf 3285391) (lf 134703329247300) (lf 3285391) (lf 3285391))) (node (node (lf 12684894357) (lf 1117018060974129252) (lf 12684894357) (lf 12684894357)) (node (lf 12953559227) (lf 9150449851752004452406) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029609626) (lf 1117015860944126048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506485) (lf 7305703361494888349704) (lf 3506485) (lf 3506485))) (node (node (lf 15369347237) (lf 1035933477612863552) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 8265096210403906191418) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 134699570495500) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539315) (lf 104465953177622) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597573) (lf 98966248153140) (lf 8781505947684724785178) (lf 1597573)) (node (lf 15503581351) (lf 963886878691082324) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 1035930175990972474) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 137999044263958) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891648401540) (lf 100064618692662) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 13758980237) (lf 963880278534307912) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 1103478676869480486) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 1026937269984591879) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 8265060178308352278580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269653250196) (lf 1008922873220038740) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211535) (lf 1103503967650562116) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 981879286968041516) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8412679167994082541622) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364418591) (lf 1130493675550572552) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 765688905285681164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 10201415691) (lf 882806693175001126) (lf 4630683653)) (node (lf 101166211170440) (lf 119856968843354) (lf 101166211170440) (lf 101166211170440)) (node (lf 127008023060679) (lf 8043699256020504772672) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 16442523670) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 102263641948218) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 8265096202707324796972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1958095) (lf 1035937872572366920) (lf 1958095) (lf 1958095)) (node (lf 2056411) (lf 1103478677137915946) (lf 2056411) (lf 2056411))) (node (node (lf 101715631349897) (lf 117654858416139) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184567) (lf 981883683269722164) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830145734) (lf 1008923971389489238) (lf 135254830145734) (lf 135254830145734)) (node (lf 3195163) (lf 138003608305758) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453030032) (lf 1116991673835913268) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691389089) (lf 100064014712886) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321377) (lf 1130514566271811592) (lf 15101321377) (lf 15101321377)) (node (lf 3178841) (lf 747674510937079820) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 891809490222497840) (lf 581639)) (node (lf 95669055742114) (lf 7379508371979579588652) (lf 95669055742114) (lf 95669055742114)) (node (lf 4899512329) (lf 963875881829974080) (lf 4899512329) (lf 4899512329)) (node (lf 17181819056) (lf 1130525562596212762) (lf 17181819056) (lf 17181819056))) (node (node (lf 11879456905) (lf 105560230330375) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 15101173905) (lf 963882477557563468) (lf 15101173905) (lf 15101173905)) (node (lf 2105593) (lf 1130507971886301232) (lf 2105593) (lf 2105593))) (node (node (lf 14698373275) (lf 1035951068658057312) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 8486340043499488362550) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 828750301493461000) (lf 3195179) (lf 3195179))) (node (node (lf 29140078338053) (lf 918836588766134330) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 8412616119798322495546) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1103478675124649996) (lf 1876069) (lf 1876069)) (node (lf 3539303) (lf 8191264172823892541452) (lf 3539303) (lf 3539303)))) (node (node (node (lf 221195) (lf 1026919677798285323) (lf 999906876395864132) (lf 221195)) (node (lf 846773498580123812) (lf 7822257251347178405932) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291179273090748661770) (lf 8486421118188385828936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1103475378200330276) (lf 2056371) (lf 2056371))) (node (node (lf 945853788618653843) (lf 109959619084299) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1117004865827848268) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 134705074077790) (lf 3416479) (lf 3416479))) (node (node (lf 12684796045) (lf 1117019159478976523) (lf 12684796045) (lf 12684796045)) (node (lf 12953559221) (lf 8412616117599299239990) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 1117018059967381604) (lf 14832853197) (lf 14832853197)) (node (lf 3424567) (lf 891813890416492552) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499013) (lf 954873082366558280) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 954865384040333370) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1130491477332590612) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 130854232637462) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 999907975236206614) (lf 286725)) (node (lf 1368103) (lf 109961364193352) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 8412697184591615311930) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1103478675661520916) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887797105876965343236) (lf 837769590141796359) (lf 1071965570348154950) (lf 9887797105876965343236)) (node (lf 1433647) (lf 837764097147093036) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 8043735289215570313288) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040053) (lf 138001058660388) (lf 2040053) (lf 2040053))) (node (node (lf 1243039678052057092) (lf 1026932874287022156) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101716973625493) (lf 7527172400960118521908) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 8412679184486756958292) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 1103489673596534846) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853200012) (lf 9060728938) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1548461) (lf 8265060179407863906358) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 136347898544234) (lf 14832804045) (lf 14832804045)) (node (lf 3440955) (lf 7305766411889671651336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 109961364430920) (lf 792721502327144480) (lf 1597587)) (node (lf 12416508069) (lf 1117009266021957716) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 1116994970625966138) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 134701985955862) (lf 7449960523) (lf 7449960523))) (node (node (lf 385035) (lf 864793387331960839) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 900814491930394668) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 8486484168583169130568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 1130507971215212582) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 1117009264881107028) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 8265096207105371308084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054807) (lf 1035944469642133588) (lf 6376054807) (lf 6376054807)) (node (lf 3178773) (lf 1130514570432561222) (lf 3178773) (lf 3178773))) (node (node (lf 1297089471455674384) (lf 1116987275789402156) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105565935550638) (lf 8486484158687564480566) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162959) (lf 1103478674856214536) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 6272586616372495335436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 819749693805658123) (lf 1071957877524906022) (lf 10000375941)) (node (lf 58827026571307) (lf 1117015863091724384) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466154191170060422) (lf 9150503900445091135552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 1130494776270176282) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140957193) (lf 102263037575179) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 954857687458938924) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 1117002667207360584) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 1103489672254357546) (lf 2105589) (lf 2105589))) (node (node (lf 101165808427144) (lf 1008926169741606923) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115288703129) (lf 9150611980239078457396) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272585) (lf 9150611998930776129622) (lf 6510272585) (lf 6510272585)) (node (lf 3211553) (lf 7231754255613330292744) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 918834389742878774) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 7896071256936496496698) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 1103512759717183496) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 765688909446594572) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188959098322862084) (lf 94567060717612) (lf 999907981276201030) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 810742498040643628) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 1008911876761583680) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 1130496975696117792) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 954873077803057159) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 1026915280154820652) (lf 3959840787) (lf 3959840787)) (node (lf 1843345) (lf 981896877409255500) (lf 1843345) (lf 1843345)) (node (lf 17248821441) (lf 1130514568956166192) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684894363) (lf 1117015860944044043) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559963) (lf 7527136373262611120182) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558295504352788506) (lf 119855224012890) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 828753600028393480) (lf 3211569) (lf 3211569))) (node (node (lf 12148056227) (lf 102264782962746) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 1130507969470382092) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 8191102050933888303130) (lf 286739)) (node (lf 10846928735012479320070) (lf 963882480644571212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 981886981804605498) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 1103489670777962516) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11611021453) (lf 918834388602028086) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 7896071249239915102252) (lf 7449485359) (lf 7449485359)) (node (lf 119860459299010) (lf 954873079279550536) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023543) (lf 1130512369127571492) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 112157300195335) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 8412616116499787612212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 8265123246295321624660) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 1130525565012131902) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 810742501127651372) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 918834387998048310) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 1130484879457419272) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 8191237149027105013768) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 117657945825366) (lf 891800694129475616) (lf 1409359877)) (node (lf 12416508041) (lf 1026938372986011734) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164155175485482) (lf 134702925594646) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385055) (lf 963872580610506763) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 8265060173910305767468) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 1008916274808094792) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1103492970520854566) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 981902375571374166) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974220161190) (lf 8043744285419708792884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232641372183) (lf 1117009264277127252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 138001997692998) (lf 3162391) (lf 3162391))) (node (node (lf 12953329817) (lf 918833290231250996) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047604256) (lf 1008906379203444790) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269340878) (lf 1103486371437723656) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293511) (lf 7453178237092054122508) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 918828891043889196) (lf 999890383721447462) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1117018062114979940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 8412670166292385923136) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 134702523695130) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 963875882433953856) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 963864885371519020) (lf 12953460909) (lf 12953460909)) (node (lf 1695949) (lf 8486457149184428113996) (lf 1695949) (lf 1695949)) (node (lf 2007229) (lf 1130514568553513002) (lf 2007229) (lf 2007229))) (node (node (lf 50031738707987) (lf 119855827992666) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 7379535399074901999670) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120967253) (lf 1035945570495938646) (lf 8120967253) (lf 8120967253)) (node (lf 3162407) (lf 666607518621007880) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1026920780799967286) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 864793390150582330) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181459523) (lf 1130488178260787212) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 909828289194442764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989885118226438) (lf 864790088797028363) (lf 7305793463174249873470) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 8043600165833586163756) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1026926276613275712) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 1103489671583268896) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 9150620983040286703660) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 1130534360165761072) (lf 3227907) (lf 3227907))) (node (node (lf 12684845197) (lf 1035953265466703883) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 8265006136212335362102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 9150612004428334268512) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 7305676339897124077576) (lf 3375413) (lf 3375413))) (node (node (lf 125906229436579) (lf 981890282084319296) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 918836587021303866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1130512367516958732) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359091) (lf 999887084514967574) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 126452897726475) (lf 101165405372442) (lf 1106053)) (node (lf 12282290339) (lf 1035940074682630220) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311429) (lf 1026922976736215098) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 134700107366420) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758472325) (lf 1026920779659116598) (lf 13758472325) (lf 13758472325)) (node (lf 4228243495) (lf 7527172396562072010796) (lf 4228243495) (lf 4228243495)) (node (lf 5167996941) (lf 8265105225299742343240) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 134701181108260) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876933) (lf 112158642372619) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 7822338320538517733428) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364884) (lf 8412724220483030745172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260685) (lf 1103490773510832196) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 918828892184739884) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 9150539923744552026166) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 1103469878763061256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 891787499989942280) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 125354526933003) (lf 828755801064947750) (lf 2483134469)) (node (lf 12416589961) (lf 117657945751638) (lf 12416589961) (lf 12416589961)) (node (lf 127007083520195) (lf 900825487046672448) (lf 127007083520195) (lf 127007083520195)) (node (lf 827469) (lf 138001997414422) (lf 827469) (lf 827469))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 9150503889449974857772) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695947) (lf 1026930673317609544) (lf 1695947) (lf 1695947)) (node (lf 1153058410315284664) (lf 137999850209318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954912905) (lf 1035945571099918422) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297269) (lf 9150548929844295155764) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060220809414) (lf 981902374967394390) (lf 122060220809414) (lf 122060220809414)) (node (lf 3293463) (lf 138002266128458) (lf 3293463) (lf 3293463))) (node (node (lf 15101075617) (lf 1026919681288339508) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421881) (lf 1026920779055136822) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818464) (lf 1103490769484300296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424597) (lf 828753600296828940) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 1008900883591462956) (lf 855785096081817648) (lf 73735)) (node (lf 102816082665643) (lf 136349643374698) (lf 102816082665643) (lf 102816082665643)) (node (lf 4899528713) (lf 8412679173491640680512) (lf 4899528713) (lf 4899528713)) (node (lf 17248936113) (lf 1130512368456482842) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 11879456909) (lf 11879456909)) (node (lf 1450129) (lf 981879283881033772) (lf 1450129) (lf 1450129)) (node (lf 15101173961) (lf 8265105227498765598796) (lf 15101173961) (lf 15101173961)) (node (lf 1720444884563640414) (lf 1130534359763107882) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897410068490) (lf 119855223881739) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 8043618185729653817398) (lf 16711622809) (lf 16711622809)) (node (lf 1549291054145634376) (lf 9150593986731289870426) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3309863) (lf 74773770190856) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 100065759707190) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 7896107285733515526202) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130494775330652172) (lf 15504007363) (lf 15504007363)) (node (lf 3408231) (lf 8191246158425383026700) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13490135177) (lf 963869285364187188) (lf 999903577860980798) (lf 13490135177)) (node (lf 97318390292621) (lf 7084387488397454164012) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979639883) (lf 7822338331533634011208) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 134700912672800) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 109960223342664) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 8264961099116549947444) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1026932873683042380) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 138001864130628) (lf 3293443) (lf 3293443))) (node (node (lf 14832378005) (lf 1117018059967332363) (lf 14832378005) (lf 14832378005)) (node (lf 12685107381) (lf 7822320307239519846454) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 1117015861346893920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 792708308187611144) (lf 3522869) (lf 3522869))) (node (node (lf 12148056197) (lf 1116998270905679936) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 8412670162993851039802) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 137998105378828) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 108863999754262) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 100065759780918) (lf 8191246166121964421146) (lf 1204359)) (node (lf 15503646887) (lf 1008922874964869204) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 9150620990736868098106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 137999446966294) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 1116992772206690358) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 8412616112101741101100) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 1130500274633703462) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136316053) (lf 1026937269984591883) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 8412634130898297126964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 8486529211176512684116) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 1130525565414785092) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 1008900884732313644) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 8486466144289054965814) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424664121374) (lf 1103473177297993736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178821) (lf 891789696731103244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 136349643497592) (lf 891813892429758502) (lf 9463472261)) (node (lf 101166882275464) (lf 119856969007194) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023044291) (lf 8265060184905422045248) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324327) (lf 134706147213334) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 102261695397899) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430800) (lf 8412670155297269645356) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893198023) (lf 9150620998433449492552) (lf 13893198023) (lf 13893198023)) (node (lf 2056379) (lf 1130500274902138922) (lf 2056379) (lf 2056379))) (node (node (lf 828750302635262088) (lf 1117010364392734806) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639129) (lf 8412724202890844700724) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 9150593984532266614870) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244315) (lf 1130534363252768862) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 98966248079412) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 1116992771602710582) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 1103503963624030216) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227993) (lf 7010528436916257636364) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122439) (lf 1035922479140667403) (lf 909831590682116158) (lf 1122439)) (node (lf 102266259734699) (lf 7527082324569524437036) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729259970569) (lf 8412697187890150195264) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 137999044902938) (lf 974947) (lf 974947))) (node (node (lf 1187977) (lf 105560230330379) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 1008900881645305900) (lf 3959857203) (lf 3959857203)) (node (lf 1679505) (lf 9150548943038434689100) (lf 1679505) (lf 1679505)) (node (lf 17249018081) (lf 1103489672657010736) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073868947) (lf 1035951066443415563) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 837769593363054646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 1026940570264436826) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7305631303900850290696) (lf 3244331) (lf 3244331))) (node (node (lf 55528894341157) (lf 1008908581313708090) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 900822187169611834) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264549) (lf 1130500272888872972) (lf 57731139264549) (lf 57731139264549)) (node (lf 3228009) (lf 909804097522712588) (lf 3228009) (lf 3228009)))) (node (node (node (lf 352267) (lf 1035926877187244043) (lf 1071964470836527172) (lf 352267)) (node (lf 792728653582860428) (lf 8043618180232095678508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385855918090) (lf 918844282260521032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1130496975964553252) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 954875280248963148) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 7896071253637961613364) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 112158642618444) (lf 14698602707) (lf 14698602707)) (node (lf 3449251) (lf 138003608961118) (lf 3449251) (lf 3449251))) (node (node (lf 14832279693) (lf 126452897923174) (lf 14832279693) (lf 14832279693)) (node (lf 12953559213) (lf 900819988146356278) (lf 12953559213) (lf 12953559213)) (node (lf 1810651) (lf 125352782151780) (lf 1810651) (lf 1810651)) (node (lf 3473719) (lf 909828288926007304) (lf 3473719) (lf 3473719))) (node (node (lf 125906229502117) (lf 963880281621315656) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 8265105217603160948794) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 1103472078591655956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3449251) (lf 891817184522125334) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 108858631045142) (lf 548869)) (node (lf 30239724199971) (lf 1117002668952191048) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747322053) (lf 8486484160886587736122) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 1130500273425743892) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 837769590141796363) (lf 1071978764487688286) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 7379562415175108132908) (lf 3288719403) (lf 3288719403)) (node (lf 981897982156300482) (lf 8265096218100487585864) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007269) (lf 1130507971080994852) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645083369476) (lf 1026932871938015243) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 7822320306140008218676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 963886875604074580) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 1130511271360757822) (lf 3227913) (lf 3227913))) (node (node (lf 990895282450497676) (lf 8456585227) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564735) (lf 8412634131997808754742) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 1103458883646619656) (lf 1810645) (lf 1810645)) (node (lf 3506491) (lf 8191210127429340741640) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 112160387686476) (lf 855785095008075808) (lf 1597603)) (node (lf 11208532105) (lf 116558434123860) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 7527172407557188288576) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960491) (lf 138000520839190) (lf 7449960491) (lf 7449960491))) (node (node (lf 647179) (lf 864793387331960843) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 981894678385999944) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1103489671985922086) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 1117009263874179083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287311026) (lf 8412670159695316156468) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5839052823) (lf 1035944470984310868) (lf 5839052823) (lf 5839052823)) (node (lf 3195157) (lf 1103503967784779846) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516225552) (lf 94568201568300) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015844192430) (lf 981884781439172662) (lf 105015844192430) (lf 105015844192430)) (node (lf 1008928926708973774) (lf 1130500272620437512) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211591) (lf 828747003226963980) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 837764092583575559) (lf 8191210143922015158310) (lf 11074117765)) (node (lf 58826892337187) (lf 123155503890528) (lf 58826892337187) (lf 58826892337187)) (node (lf 8486466157489772093574) (lf 918839885556187200) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503516619794991923246) (lf 1103475377529241626) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 8043744281021662281772) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 7896161338824648720460) (lf 16040845519) (lf 16040845519)) (node (lf 2105565) (lf 1130511270018580522) (lf 2105565) (lf 2105565))) (node (node (lf 828750302635262088) (lf 1026940568519524363) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184565) (lf 1116991671688314932) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967255) (lf 1026938371241181270) (lf 8120967255) (lf 8120967255)) (node (lf 3244321) (lf 7305541231908302716936) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 954863186761908278) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 8043645209526441345082) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1130534357481406472) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 8781415867995595816972) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 94566456066059) (lf 108864000032838) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 1130500274231050272) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 954873081225707592) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 9150611975841031946284) (lf 12282405043) (lf 12282405043)) (node (lf 1008919579920498832) (lf 8412724216084984234060) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3187075) (lf 1130525564072607792) (lf 3187075) (lf 3187075))) (node (node (lf 14832378011) (lf 123154363039840) (lf 14832378011) (lf 14832378011)) (node (lf 105015911211163) (lf 7822284278442500816950) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 1117012562812010586) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244337) (lf 7305658325498614562824) (lf 3244337) (lf 3244337))) (node (node (lf 15369281699) (lf 900825488791502912) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 8265060181606887161914) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 1103489670241091596) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309935) (lf 891813891221798932) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 7453250302382673575962) (lf 548883)) (node (lf 10847144907794593103878) (lf 981896879154085964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 8412724206189379584058) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 1103490770289606676) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13758505101) (lf 954863185621057590) (lf 13758505101) (lf 13758505101)) (node (lf 3154468903) (lf 8043645201829859950636) (lf 3154468903) (lf 3154468903)) (node (lf 119860593516738) (lf 9150539933640156676168) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523817079) (lf 1103492970386636836) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925139) (lf 112157300195339) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 900818888634728500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 8412697198885266473044) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 134702925938750) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 837764098891923500) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 8265096208204882935862) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 134699301388296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326271) (lf 882780300735184904) (lf 3326271) (lf 3326271)))) (node (node (node (lf 2483101701) (lf 123155503964256) (lf 909815092638990368) (lf 2483101701)) (node (lf 12416589989) (lf 1035945572240769110) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821735768226848774) (lf 8412616123096857378880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 876645) (lf 138001460477974) (lf 876645) (lf 876645))) (node (node (lf 647199) (lf 981886982408585274) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 8412634126500250615852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989319) (lf 9150593976835685220424) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 1130514568285077542) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256777044238822162438) (lf 1008923973335646294) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 8412697199984778100822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211543) (lf 1103512763877933126) (lf 3211543) (lf 3211543))) (node (node (lf 15100813465) (lf 954862087250280500) (lf 15100813465) (lf 15100813465)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610177982670) (lf 1130507969201946632) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342663) (lf 8191048000041778364428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 963864884028997643) (lf 8781650069469870669862) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 125354527146084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 954868681233039424) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 138001058578458) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 963875879145439243) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 963864886713696300) (lf 11879686289) (lf 11879686289)) (node (lf 15101190345) (lf 954875278302806092) (lf 15101190345) (lf 15101190345)) (node (lf 1810621) (lf 1130525563669954602) (lf 1810621) (lf 1810621))) (node (node (lf 10404224882845061103626) (lf 119853881704459) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526425) (lf 7527109351664846848054) (lf 12953526425) (lf 12953526425)) (node (lf 8120868937) (lf 1117010363385987158) (lf 8120868937) (lf 8120868937)) (node (lf 3211559) (lf 101164196741128) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 1035927980054724662) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 9150449853951027707962) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 1130491476795719692) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 7305766414088694906892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10268778629) (lf 900818890580885556) (lf 882809987549134910) (lf 10268778629)) (node (lf 3288703013) (lf 8412535047308448284716) (lf 3288703013) (lf 3288703013)) (node (lf 58829174317131) (lf 1116998268758081600) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056439) (lf 1130512368859136032) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 1035937874518523976) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 1116987273641803820) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 1008918475173527628) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 134702926594110) (lf 3252619) (lf 3252619))) (node (node (lf 14832328845) (lf 125351439925259) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150619963546) (lf 8412580088802280210486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 1026943868799320160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 765686710423339016) (lf 3391797) (lf 3391797))) (node (node (lf 12148121765) (lf 1008911879848591424) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 7896161328929044070458) (lf 1613893) (lf 1613893)) (node (lf 134155788124324) (lf 1130514566540247052) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391859) (lf 101166210138134) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 94568201642028) (lf 7305766421785276301338) (lf 1204357)) (node (lf 15503515811) (lf 112160387448908) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 9150611983537613340730) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 137998642249748) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835717) (lf 1026920777309929483) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 5167947789) (lf 8412679177889687191624) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 1130534359360454692) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 963886877550231636) (lf 12147957909) (lf 12147957909)) (node (lf 65424633159703) (lf 7896125296833490157620) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1008922871877861460) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293453) (lf 1130512371275055172) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 954857689203769388) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 8043744286519220420662) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451407) (lf 1130491476527284232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440961) (lf 999873891047030792) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 126454038847590) (lf 828759099599880230) (lf 4630618117)) (node (lf 101166882275492) (lf 1008926173499752538) (lf 101166882275492) (lf 101166882275492)) (node (lf 118211393167559) (lf 7822338327135587500096) (lf 118211393167559) (lf 118211393167559)) (node (lf 827437) (lf 138002265882646) (lf 827437) (lf 827437))) (node (node (lf 1433745) (lf 1035930175722176523) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 918828890439909420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695943) (lf 9150611991234194735176) (lf 1695943) (lf 1695943)) (node (lf 136905708437688) (lf 1103512761730449446) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101715631349909) (lf 1035945568885194763) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526455) (lf 963869284760207412) (lf 12953526455) (lf 12953526455)) (node (lf 135254830145746) (lf 8412724221582542372950) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326231) (lf 1130534361910591562) (lf 3326231) (lf 3326231))) (node (node (lf 106113677861009) (lf 1035926880543096884) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421873) (lf 1035927976967716918) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321437) (lf 1130512367248523272) (lf 15101321437) (lf 15101321437)) (node (lf 3539285) (lf 7010510422517748121612) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 8191210149419573297200) (lf 188423)) (node (lf 102815948431523) (lf 10201579626) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259986953) (lf 963875880487796800) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958065) (lf 1103492969715548186) (lf 1958065) (lf 1958065))) (node (node (lf 1187981) (lf 1026926274868150283) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 9150566939844758159404) (lf 12953460881) (lf 12953460881)) (node (lf 1679561) (lf 8412679180088710447180) (lf 1679561) (lf 1679561)) (node (lf 1720444884563640382) (lf 138001058758704) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12550627475) (lf 1026943869403299936) (lf 12550627475) (lf 12550627475)) (node (lf 9150449853405433594008) (lf 8264979114614571089974) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1549304248285167688) (lf 1008926171754922074) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3326247) (lf 828747002958528520) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 864793393237590074) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103475376589717516) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 891789699013197836) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7379382255801213173892) (lf 1008905281637974068) (lf 8191246189211708604484) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 7896125307828606435400) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1130534359092019232) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 819754095341912116) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1035940071595622476) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 134703463465030) (lf 3318163) (lf 3318163))) (node (node (lf 12684894349) (lf 125352782102539) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 7896107283534492270646) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 9150621013826612281444) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 855785093397463048) (lf 3359031) (lf 3359031))) (node (node (lf 15369412773) (lf 105563317846080) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 954865382698156090) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1130534357749841932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375481) (lf 122058139484182) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 102264782405643) (lf 891797395594592282) (lf 1335431)) (node (lf 127005875364007) (lf 1026937273474383956) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 1035930177333149754) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 137999715434518) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 385041) (lf 1116992771199516683) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 14832738501) (lf 963880279876485192) (lf 14832738501) (lf 14832738501)) (node (lf 16712130791) (lf 134702523793446) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 1035944469373550603) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 918833287144243252) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151175) (lf 1026937270387376212) (lf 5839151175) (lf 5839151175)) (node (lf 3260687) (lf 134703328591940) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 1026915283241828396) (lf 1318945) (lf 1318945)) (node (lf 864796144299327662) (lf 963870382929657910) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 105785658223678075989245982) (lf 1130494775062216712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195205) (lf 909804095509020684) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 136349643374603) (lf 909828290939273254) (lf 10000343173)) (node (lf 101166882259080) (lf 1026943870544150624) (lf 101166882259080) (lf 101166882259080)) (node (lf 127008023109831) (lf 8412634137495366893632) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438324303) (lf 138004682096662) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695919) (lf 1116994971229945914) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 8486457131592242069548) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 1035937873914544200) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 138001058709546) (lf 2105595) (lf 2105595))) (node (node (lf 87971199090824) (lf 1117010363385823243) (lf 87971199090824) (lf 87971199090824)) (node (lf 16711622839) (lf 1008905279691817012) (lf 16711622839) (lf 16711622839)) (node (lf 6510272597) (lf 1008923972731666518) (lf 6510272597) (lf 6510272597)) (node (lf 3277083) (lf 134706147213416) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 837769596450062390) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171361) (lf 7379562422871689527354) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101304993) (lf 1130525561388253192) (lf 15101304993) (lf 15101304993)) (node (lf 3277145) (lf 7305676342096147333132) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 94565113888779) (lf 999903583229689918) (lf 1368199)) (node (lf 102266125508770) (lf 8043591158634331406380) (lf 102266125508770) (lf 102266125508770)) (node (lf 7047028745) (lf 981890278997311552) (lf 7047028745) (lf 7047028745)) (node (lf 811059) (lf 1130534358689366042) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1116998269764829248) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 9150593961442522431532) (lf 3557187619) (lf 3557187619)) (node (lf 1843401) (lf 8412697194487219961932) (lf 1843401) (lf 1843401)) (node (lf 17249018049) (lf 1130511270421233712) (lf 17249018049) (lf 17249018049))) (node (node (lf 119859250946194) (lf 123154362876000) (lf 119859250946194) (lf 119859250946194)) (node (lf 1414164371814629402) (lf 9150422830154240180278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 1035947768177016922) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 720650714149552136) (lf 3260715) (lf 3260715))) (node (node (lf 55528894275589) (lf 1026922979823222842) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 9150485882748046737466) (lf 14161584323) (lf 14161584323)) (node (lf 7047258181) (lf 134702523580428) (lf 7047258181) (lf 7047258181)) (node (lf 3309929) (lf 8781559983183671934988) (lf 3309929) (lf 3309929)))) (node (node (node (lf 614411) (lf 1116991672695062580) (lf 909835983359918150) (lf 614411)) (node (lf 846773498580123788) (lf 8264979109117012951084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99740291233317385788735498) (lf 9150503904843137646664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1103478676735262756) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 963882479503720524) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856932) (lf 8043645206227906461748) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134467) (lf 1117004866230616140) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 16443179112) (lf 3547567) (lf 3547567))) (node (node (lf 846764701211852940) (lf 126452293746699) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1581245) (lf 9150485880549023481910) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 1117018060370149476) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 999900281473581064) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565637) (lf 1008916277895102536) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 8412679170193105797178) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1103473178103300116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473785) (lf 999903577189629974) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p36366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c05486bd0d76459c2ca86b700fe157472f815f22ae039476a9173075245dc8bcc3a7066e3c0a8bbc0a9017e0a1414f8eed22d245b473b80c922eb058c6fb517380ae1af41d083a306220a1415481331d72425e39a81c3041a1bdc3aa46b78b2a162c84b86b70d7619e43378f3721e614f43178acca2df1d5405986f70e41455e35e86eb854a0972054c0a922ae397a054d1711cee028c04e816102c638646fb803301061c44375876522e239dc056809d0d7a02a41d183a9077a0adc776515f83860832054c0ad01521af435d80bf05520a948b78eb91daa3cf40e185af0b5614748b983a1062208343a986f30e66455c72f815f01ca04bc71f5157832638fa84bc6bd0d76425c1d0916122ae02fc14282a9053e0a9475c8eed1daa016403e915f22de3cf42d59173836a39dc8b8c18d1c7d45be0cd8e3ea2bf0ea435d86770cce45a473b90b51e7a459c8b680c9019a37dc6e3915f013617a625085e8a2db0adc059876322d7200c38c51698d76033c15b87630ed21b9c37987190e9202cc8b38f3d0b5616c40d35157a12e455a8b3c6bb095e12ac8b2cf3121e63cda8b1c6bd01760e9a8b0c6bd016e0e9a8afc6770cce010402185eca2b719dc337915ea12f1afc33b866f0cce425c8ad85e90d623d0455184531e6242dc8afc21d0c1945768aa8e5ea2b71afc35d86770cde199c2f486b108120ffc5778ad7156a12342388f36a2b326642a48992a2ab1af435d815ea12f456c75c86790cee19bc3338e3f0bd23d043069097216e14e284bc6bb212e14942938f3d1e62130c2d750979596186c2fb8a9908c23cc2564c68f212d1c0633c866f0886111426185368d6f0e1c57486b722aa4564573868f0dae202438087f71592456e18f8f0295932ba434786bb15a22b9433b866f159243cc79b86af08e22abc3068ae30c36135454e4ac99c7e19e433785391e62149c5645159a2aa1afc33786670d6a0d044cf46b78d762b445748adb0b1e3cf435b80bf0b55455635e91550741455e35e83a6a2ab3c0c1a7899ea2a71af48a8c2ad0745451e35f839b05a644f632d84bb0ca11dfe34484070b0a144a35bc6b7227a0e9a37fc6ff0efd44968928780a27b450c5738adb228e153489e8abca29f1a3c36c510fa21e1e028a6c30122971fe43b7c8070edd45163459144a293138c06046fd8ff61bf43cb83aea28f2b248a18ae70a8e2b6a8a2c2e70611450e36d91418d46443219dc6a30d0a1b7c19d86b4a23f1a1436d86b28df71a1436d86b08d6f1bec537911f0d522b6c8a08abd0a9a2b9c4cf868506821ada8a0d11f227b44ac4cf512f839200a288fc6bd15b62b242d685a9097e14fc55e84f70af2056c2ba51178e021e4a37dd11f15ce445c548912f15920e1c2c586faa2731a1427a91388df71bec3808809227944fe27685608df71a843b68793133e44ac55e834d14c60b6c18083b1033e03f428486fb0d8e443237dc379030605240ad8ad10ac21f0c37d880d227b2ba489dc6990db10d361bc8117069944e60918514a26f1c043c983b0a26b0ec418d91338f261dde4058776a25f445c188851d225e0e92898c68506aa1ad2897c0bf0b590d3634282e9069a0c22896c119030544ae34484f50b0e046428a511f8622445c88f9129817e0e9288fcadb0a8e2b242a68abd223e267a3b8c77107621bf43cb511f8d260e1c2c58ae90b561b6488f912790124496405876ca247161c3685117870e2b6c2c5839715d229bc34c86d910121c043b6911715ce267c88d84b90b56447c890c54d1579447e27e86890af2145407e811d14c6447616d8300a2372b6c88cc5471591445e36f90c506a6267a88ac6a122271b7c34283510d691fc63f886628f6b1ff43da51118f8e1f443c3510f90161fda886c6850d61442e37e877b0635442633187c50ffa1fc2883c6bd06da0dbc17a825a85af1ff43b842c585ae0b1406051058b12023c0d98184a14319dc33490a0a2070dfc36851018546096a87fc6710cd21b7435850fd8d0e17a287dc699071e0c6287cc017004a106a87bc36d21d2071c87ac2a504b514ee1f1853aa1e712f41f1848ea1e31a2c1a1837b060d1ae636e86b8800300140008289041e43be15c90ed8e9a43ae401876286e31af41bb8370a1d31af41b850d7a1ae1ada873c37d0da1439603084430d4a1102871c05d01b204d403b50e18f56437e3f28732a1bb0dd41748306a1b702f401441c98392072c34150d980c212f422050d78d4216a286ac0610d621a7c3508448a1a7131c06050d18ce219f429b50cf8972169a866c6df0d71432e34f86b6a193163c2da50c78ab642d485e50c58d0a1ae2861c6bd184514ee25e84868a6b14ec3398534a18317042df86d0a17f16e42db86d0a17b36ec2ae8dbea1771a2c0fb85eea17314dc29a86a5216d42b61ee90aca16f12dc030846107b6110a85ac5bb216712e42d550b180ba12dc2328442a15f017406e846700ed42b624c84b5090d42ae25b8465088142a610081ed0051429e33c866b214b16241c286d0a14719e433590a186fe427e2c486d0a13b0a9c12e509b839a09623e9c8070fa542662c086d0a12f1abc36b87f7212b202c404509389f213ec014509185c20e241ae508f839a0a8c110508d8b1a13c42af508ba116151c2a48c2ca11730ac2a88c52a11342245bb8551173142262a3854916f1) (ReplayFast.packedGroup 6 0x492e170839106bd20264058809229d492639388050e09491e724862b1cb142f685e8d92959f1aec5788ad9159e2adc29684711e4948de35d90b4a3730ac435e9177055a0e9c91b91b90cf619bc19452458cee19bc921c6110ca1490625d80c0a47f0a1c1448e98a47b0ac411e523b898e16aa8dcc2b122ee0ab435e9153074e451e10e9146a32b015c7678ecb2372066c8ca5219895e12ac90c523981e2455291bd235055a482635e9208a46b0ac48bb52339ce2063471b520f85ba483a8fdd1fb1c36062c70e52319cca0634711522f80b21c7c3a980b30c86084a911c8030eb147d691191f51bb148b635d8ecd21e63b2a8bdc2a50d7a09741308263037a45ea915c6bb09164814248802b010948a63fa8750a44f04ac7115225819a03246c4522384da099c73e52218e8e487e3fa8706a43b01648f9521b8d7612b425892199d5e43cc755521780ae02cc8d68132a42b1aec28e852d0b5e3ac2909c0b324231c64373c6e70ec60af2907c2ff224a0d7a906c80b0f01482e2fa85fb1e5948261d19207866e0e9a902c6bb21e6122c24d8deca407033c0668d96a4030bfc8ffd14b0d5d47f60198083236746cc38851fb831a064c72051f9849e47de3ad91b3a3660ae28fac2651ba5438e01f90e2a3e700b403251f1a29a1aba8f7c0cf237947b635e867b0cde461c19483a6a3d73abc2fd8f24a3d3201438851e78622457a8f2c6bb1c8a39642fd90f31ca9478e03e805903864734127874f23c320143ad51aba3561d428efc1b5079d477602c91cca3b7062c059808523971c64401870e8e4712d48e546f9895a12c479246f78f5e02cc37c8722800f1d343aa86e70dee1c0c3d680068ddf1bbc8ecc71d0165475e05987190e3a1b9c37787030f52001e0038068a3ab1fd43d451d384ee09728e8d1a90571473e0de8260a39b070c10751cb8d7645728e4c3d70a5a10c28e3c337046d47160118260a387058c7334eeb8bea3baa8e0c6bb095a12c48dfcee521e63b8a8dec0b30e321b9c3b182b8a37743cc79451b981ca03b48aa8e48a36f39548798e58a36b0194001812aa36720143b251b1896a03028d7c7f50e6146b639891ab8fea1c728d4c6f70ed5469e8d28e5b0336386a8d2c193032e38e2003c0070855468e03d807d1c91468674282651d7d467e401872ca337015c01780cb232f01948b5c0b322d61c0a8cac52d02651cfe3f2873ea2ef1afc32d46f38d7a4652054c6c30d7a02a43799171055245dc13d9195839a09828c2c461083945f635e83b9063e0e828b8c6f31d2e3ae40df80590152098c36186bd22fa027405691711cee0ef4776827b054a0e9c1d190ed86220ea4876517d815245f4776829f0d7a0b1c1d1517d8de63a5c75c81bf0152098c36186bd056209ec15282610046455472f807b22fa45ec0678e77230e3c0a8bec6bd054a098400f9195094e03028bdc28900b21af4059916d0e3a0ea437783a10ea20c441064ac7958e1d32379d17b0622465c05482791dda467c6e380cd00aa1bcc73b82771daa0a1c35e917d07460aa40b88eb91c32457c01691890e9945f6379917ca2f71bcc73b86bd22f60e82379c6f3233e371a379d197015209dc76a919b05523ae413c8eed050e1af48c286f3074146168cb80a904f23bb413b8ed503860a1c18891851c7d467e1198f02a1db0adc876820ca33b200c3a6519b833e465c05482790d861afc35e83a707460cdc1e75177853e1af48bb83a2a333201439d51978152465c14f86bd074602a48bb91978d861af413f8283054a46428cac0a90d861af405b83a30596035c13f9193850646460e38260a31f200c3d243bd8d7a0a7c1de83a2815302a4781518d8dce462e3a181a4a2ff1af41d180c10752129c0d180b322d61d0a8b1c67b0cde017c19491628153455c76a86bd0152461c73b917f1dda0ee41d08311063e38fc75c805703860a3c1178235041a3a5c6e3874d005e032c8c4c6e70e0601928c3c6bd07760e8a8bfd1571daa02a473b82870d7a0e8c379c3a90de502a635e8285053e3bb405483a107520eec73b86f3819e45c40d187490de61da415e40a9a2ae3b54054829f1dda099474b82671bee0aa475c81c3050a0c4471f82331b8e461473b816302e245fa8c2c059041a1d343738703019a45c48c2800300c9461602c812b230708348c0c7330fca1d4a8bfce5f01da064c02c8e190466371c01680cd22f304ac03291698e5a2b1e401870290cb1d1435bc8050e4d02a635d86b701521af41d182a9074219ec3378329067a266a429c4650a6502a636186bf0d7a02a41d3833710a6218e16983ce90a738fc05486bb0d6e214c33c866f216a038479e80c1096e3cc429e852d158d02a61d491571daa1aec35e86b714fa2b541258851015201f48b446b78152455c76a807d0d7a1adc4318a8515e2092c8bc83a910ca45a605f829f1dda45a48bece7722f70eec78151798d7a1adc1d182a9074219ec3378329067a269a432c6b710ca45de1dc8f0290cb1af443286c30d7e1aec33c866f074e0cdc1e790b501c23cf406084b71e6238fc29e852d159d45ce25c80c0a2bb126c24546b781521af435d8e3f0d6e3cf48bb83a3017e0a942d78ed50a3a45cc07280ed22b945de35b8f3d1c7e015c05486bb075245dc05f8285053e0a947768ed500fa45a485a8e76a2ef1af48bc46b79c7e)) (q (ReplayFast.packedGroup 6 0x200c3b28759222e098414282b8a22f379403c8edb1d860a1c12781c303823a9474382251de131c676d86c30d761afc35e83a90796057c0b1802301e237947058079019200cc0418711100a1d9415b8285050e098476146f38d861aec35f86bd222e1bcc63892090796057c0b1802304fe098489ec2a70cb51bce361867b0cde0cb419382190de6089419b827b24b1445e361867b0cde0ea492c90eb065a0c9c10c86f3222d43ae1d486bd21d5226e52b86bd1ca249bc44d83a921d72dc489e90c29137090c52b8e5124de31c43838e4b05161b0c35f9209078e226c72491a324b609ec72282330386364c12780cd0eb243ac15b489b8d7e1b0c3838a571ca249bc90483cb11360a8c1538e451cbe497492a8bbaa4bb1aec92e52098d7a4822937c89b14ae19ec337926784320cb292ec6d3216a396a92cc6bd15062bc41c58a929137295c383824324b2226c72252599ca21b0c35f86bd0de6496c92c8a8315e20e2c5498337078d49663619258a4b739443618c7124b309ec1128e4ea4132dc45e64c718d7a31c4541489b8e0e295c36186bf040a48241d483c707960cdc3838e4b14ae394414582430d76496c44d8bbb24b21d344018763056e030c06084bb216a397c3698e5aa4b7295c92a8e50a4b3016435e915f041a473c724520994ae3914728867b0cde1af470d832d062a2dc45ae4a578e0e295a88bc22504f543c61dc8e4e8e0f0b4c12187071173494c35e83a28e0f1c1c33d866f117208a419690f116e20b1c638caf1072229c25b8cb7107120e446384b7197760e2c5b850f18cee199c45c822f0bd619ec3378229065a3a1c788911721e217845d850f18e0e0ac417090f106bd445e16982c9152543c61d78af9a22e1e0245cc7070cf619bc19388b9058e2bc457c8a70917319ec33783270e0e22e45b88c7115f30e4477848b98cf619bc19387071de20e2c1c48bba8e0f1af41648a8284871af4383824324a6493a121c7070486430c333867b0cee1af445c8e511c9e08bc72185eb182a077457c90f106622f3489ec38f16b922e6861867b0cde1af445c832716ba0b4c92d8bcc91730ac4861867b0cde1af4114832d16ba22e41698bcc9173098c932838f075e38bc7618ea50f2a0a3c189876f24b11c1e12190c30cce19ec33b866f0d7a295c90492670e0e3b6c45c8bcd071e2d741968331044a2be474085eb03ba305245cc26324ca3af47138edb24ce1b0c35f86bd066e0f2c5ae925d062a089474e4707a4ce1af43838bcd069e2782383d267218619ec33786bf0d7a1c1c1c78b5d065a087410c913c8e0f0ad4159826324ca1af445e88b91d8649bc1328ea51d0e070c11982531b5e1d7492b87f50e0e0192933d0c30d8619ec33786bf0d7a0f1c1938bcd16ba496e1c78ef0a413393c725824314ae394435e90c304c61aec92d80b7017e4824721826504da39246e6825f054e006472f809b0da6396c26c85aaa413090c52b8e4b0d7a098c11282331b2603349358e451ca2392c14586bd117a22e486192091c91496e14586bd048622f445c90c304c60974724826524b6390c6c98225019a3914904c1c3228f094c3ae875b0fea20143a8876522be0e3c15e4a57a4a646e49048ed6848719ec33786bd0486494c52b9146a49f0b4c1d14af78d2e164436c4a5784861c9e92992088487499c52b924f0f02202c3c982431db61c9c1178e87075e2bda393ca571de1090e9338a571ca238bc13192651d86090c927878110161db413282671bca05a470580e70e4e49a616e82fea4cf295c927878110161db4131831105c249a493392651d86090c92c8ea51de249be11282291d0e099476d52598622499c13192651d8601f4778925904ca09ac76d8de5046a36bc06a8e2f0d761af40af8163003a0094735818d2336129c060848f054249b678584ad1e25499635e9264a4b33bc413186bd1d0e0bfc119822f1b5e3b6c92c8de504ce3b0c935c1c704bd496606692571c5e05a470580e7243a492492c52678d7a499a934c31114ae1af47289267a4a60e9a932c25f24c7008c8aa524f94ae493a92fc0f102bd1b9e8af86e70e992c0e22e803100d12bde33386770bd62c0c5b88bb103ba2bda581c33706622c0c0ee8c68a4ab0c5470d4a57870e49541c8838914ae31c292ec2410782058c8fa8ddd04d63a0252bc6c30d7e49841a78a56a4ab0e1c33d866f24aa0e2c92e9263044a0cb492f52638d8619ec33786bf24c54976361867b0cde1afc92e9263864e2dc4930c2d3078d497692e925f96e20d3c4e8525d8cce19dc19b85eb0c6e31a292ac6670cf619dc3378bbb064e0cb411285eb0c6e35f2927c35f06c20b9417082dd04861c9e3939255249e364c727925b846a08cc72582651c8549567288daf24aa379471781631cd606340b48e0b00ae04ac396873310061f94392875324b2457c01c8ea5044e3a1a92ac26b04ce3a1c1188eda8e4f4954728925b1cd6058c6f280c50e4d496e0658727a4ae015403287030e0a200c402874d0e4e457c75292591bca09ac1338e8704463b6a92cc1690206382a92bc02b005a37940b48e0aa4ab1af4929924f0746393c57bc33706862bda927d2530d861b0435e9239237248241d1924f010206241de8ed6a4a70ab4928c29f22ed493e16986c30d7e45dc6ee82ad02c6493690483cea28f0e9c1d191470651) (q (ReplayFast.packedGroup 6 0x17c402a8f171e524ab475881c3239a45bc3a884750fea1d741294f17819a12a4971476b87723bf23acc76b017e15740cb814b00f61aec3ac90f30916126426c84d7264a3c8478b845d1e593c8622b84511e414cae06680c51bb94c9e2ae819700f60154959922d1d8e031401584af264d1d6615382ab05420a1402a8ecd1dca3abc06681c30c9e3cd49948f25216e3c64018845d00d21c0c401875904d20932994c0cd095e17dc971532788a24bd2990c45123ad1dae2ae819700f6015435e93210976194432b85f1029a476c7858ecd1dca0e8c066828707520af43b3876b0fea1f343a88721239a02cc75784af255a3c928edc6bb23b54c9635e8be10b1e2f62991c3bd1dc94c862ae86bb09764c7c8edc48f0042476a98fc4bb0cae053498c80c100be0184922414d8d7a098400f814ca6333b9476683870d861afc35e80e101ae39c41e592e99bde09fc53ac26714e9476e35d931b0915053636186bd04ba098406081c7262d052e0a6814b23b602ec15693191e19476e71c86bd23b63c341d383a306220ea492a8e73230e3bf28edc6bd06b64c64767801f04c1052e0a5807b00aa476c974828505420ab415392dd1d864b5476d80c50056099c8e58082a5d312ec35d92e90916123c26e931d80420302974c4bb0ca217c432b91db0aba05340a5807b0d7a4c047858ee51e6a0e9c1d180cd06220ea492a8e7123da49bc9568ecd1e4a0a1c25792e2a3b7157435d86bd06b6476c00f8021017602f413092e8a6331b0c35e835b1d9e0a9c12e8261038e12ec98c531b89ba03028edc55d0d861af41ad91db25f20a9c12e8261038e4c5479284b72633030432b931781ae0a0a98ac6bd054e098401386bb0982123a989c651262317c48b751db86b615740a5807b00aa1aec21284af23b6038425d930f1d9a4acc24580c5005603042488085050a472a8edc4af084a157403d80550d7612ec9878ecd1cca4acc24580cb005612448ed930785164c1a987c4bb0cee19bc93782a724854c3695686571dc54c2e79e852d1c7d4c263918df0a5bb3c346f2855d25b94ace7678dd90aba4aca983c6571d794c1636992aaa6070d6c973c62b25ca4b9a980ce390aba38da97fce3f095a38da97ed22d095a3b5297bd2a925ed459635d9164a5f71aec7848f0d21e6157478552f9a45a157476752f79d860a4c78943958da60e5297ac0b30e32200c3818068a5e7124424552f180aa04b2977c243248e397a23fc62b08fd4aa614892a8a5db00c42288068a5d71b0c3608184a5d3123c766517da2fa3bf2973c2510c7211ea972c29106b6003c008815508ee094a971c45723af01548eb52e1a1e63cca37cc6f91e6212a479b52df8e3202ca96ec7231e1529d61d5835b14e94b6e957828b1d854b6605991bd0e32200c3b192a51d86099474352d7838645ba8dbc6bb095612bc8db521181660eac90852d58d7612ac2578f0b25a743cc78452d1a5a20a5c14c8ea4a5a33ae414a8f12a37746ec79952cf84c60ae2966c6bb1d863b34369855d1ac14a8e2fd92a288fb18ac23e52cb8d7a1b4c1ad862718454b263158c08a58f14dc224516fa2de083a23ec24f0c7211f294fc6bb095a12c494f48078c7645da3f7c8070fde198a950c2c904b9318635d86bd25420e241c78c0c96d71aec35e8b6b18c20e445e352bf80aa4afa1c9c35b07254b1690f8766a587098c95e52c180aa01b295fc02f00c94af60158082a577032c1449178a5733b549438e96a56f020c6ea52b580fa01e403f8dd925671c8c76652b180aa465a957c291050e3b6a8c4c05523114ab63048650a55718ac7994e01805600b46ea81691c01486635d9218a5530a6476a52a7a4de1afc32d86091d963b8c7378f0905220334952c3ab05794a8e228842aa2f301548da87cd0eaa0834006800522f146d602a870b0e6a46d28b3c4b322cd46ae8d58210a5431aec35e8ba907162d5294fce7121e639ba3c6c7e50f1946268c48718a53b3b6c18a8e26a5370a7c1d3529981da064c03e835b062a053c9409297a35e1cf23b0c721049a1f343b05295a52a397a943c1c7250d4a561ad8ed48f431fd43d05293838e09fa948c29b1d311ebe3c887aea51f1af413a825ca397472c059528d8e3602ca945cebd06b63b6a944c3ff21514a1e35e827304bd4a1602a80c50106019c941d21f0e254a06076812aa4ff16346b7527d853e0e8a93cc64d0cee19bc93c527ba2aa03c40c45279896e182a93bc38b075d49d636186bd24e70a0c140927185360982937c6bd23dd497691c813ca4b720343c1c8070f05495602a80cb031a068c09591af0e8d48261de8e4aa3f31d943cb51ef839a0a8c13046f58f9a1bd289bc03d0311295e21d853c91371a3c35747fb901a1f0e40387c28f0344dc3c047658ffa1fea383c72101651bce16e83008487090c3838a5711361bcc71787651cd6063402b8edb0d861b0435d86bd02be008c00e802501e206249048ec323f2495478991ef094e12b42478f0aa3df0a1c03e91eea4ab12ec06b80c0a3f33b6c761828700fa033c35d80bf091e3c2c92a82ab1d4a070c8fc52559db63b0c143807d019e445c78952099c5e063406780570d761af49328261013202fc14282a709163c4c785807f222f12b48de47658de63b6c35d86bd02be058c01180f11bca382c03c80c90066020c388870f100a) (ReplayFast.packedGroup 6 0x115402a86bb0d7a10a4034851d005600bc2d78df71d2e02fc8e951db8e3a1fd43a88ed524de3ae41c392d100aa4ae40df820d062a38fa3b5c19500f60154263928f24de0aac9568ecb23b61dac3d487f50e3a4c1c059528f898e065432b91d7234a3a64928ce2324570c548bc51db8e424c3c7654721884a12a439051d785160a5474e51b18d76131c2d7851d032a01ec8d28e99055e388a8d2c2a702991dae35d84c70b5e147402a876b07ae306e22a84288ed71094390d30f1d990abe0768315242d052e35d814b055e1dac8798f290e42306c3ac8f0d234a3c6679e8f19052612c403d8055038645f62fd916e8eb3306c03d81950eb1306e06293088eb33cf414986bb21e63ca4258805501661c64401870f18363b9c39184b50eb237c260dc6bb21e63cf479484b105260154059871d0fea1d4460d829d1d8d306e79e82931e52015475881c30bf6084c45dc3151c711c860a582af1e7a1aec3b590f31e5212c403d8ecf24de3ac414b85fb18361c8478681951175306e1578ecf0ed603348d8829b1dcd22ee45d86bb21e6475c79448bb8d7643cc7948451215a3c723b5c14b055e3cf403d86770cde1af4799876b0186032c06680c51ce63b9c6f883bd1e1a3c4c767862b06b622ec8be829d018212dc794860b1e7617cc60d517d819a3b9c0628df11e263b3c04f8f3d1d62070c129875d0fea1d448be85f51e7545f604f805523993cb67588f3d0cee19bc35e8f290c2a3c8e2fd8c1a9e270a6c947476b855e3ccc789876b1e193c66758917d22ed1dae0a582af22ee1af414f876b07451c8603d80550d7a49bc15291571d6209841d383a304c60a5c0de8311075208343aa874d0f9a200c390876301660adc0c58ee7077a39ca789c14b055e3cf4256807b00aa065414c80b30e36201439d875b0f663c4c93793031d9d3c4e0a582af1e7a12b403d819500aa0a64059871b100a1d6c7588f131d9e18ac1ad81c304a53c4e157814b1e7a12b403d819500aa0a640598f131dce0a6435e91bd04c6097c0e3826f1d253c4e38c88030e1e0abc03d86bd05364a3c12e92c31be11d661338f18855f052c3ac82af1e260a748bb4f19a5e63cb2377c02f00d10abe377875902963c6415791db018a4b7414f8f22a3b7052c3ac86ef1e320abc35d80bf091e0f741e8828522ce065c03d805501661c743fa87a924a2052c60f805525f63a949518f06855f09041c382c3055d3c663ac8f13896a476a763c6bb096a038c98e848e918717dc7a046ef82961af446186ef24de3b0c15483a7074645dc18883a9077a388c73280ed24a91bbe0a588c3183e1d648b3819700f61aec3778ec7017e0a14152829b091e4bec7528edb07ba17ec06693211e0d3b1e37787590d761af498c4c1f81523c4a377c8c30d761d64879814b22ce065c03d80551daa3a6476182971d8e46c43778c1e9d8f052c76a8e99052e1d6435d80bf091e0f749934c1f8e621af41d38311232a388a461c7590296459c0cb807b00aa1aec60f80bf050a123c1ee88c324de0a7497c8ec71d7a00c422880cd25e9230e3ac86bb183e02fc2478027050a1af478c829b04be230c791c7232655230e131814b0d761d64879848f07ba459c0cb807b00aa02cc38c88030e063c8c369872300f60154059871910061c3c35d848b092202249158dd50bf6230a791c0551e624bb47914f1982963b5478c80c52565307e3ac814b2362307c93792f924de459c03d819700aa4aa405987210f9a1f9c76a86d30c9617cc76951b18d7a030c06292b304c2007c8d84c1f82960e1c96886bb0eb2459c0cb807b00aa1af4059871910061c3c60f8f19263309840139147896a123a796c02b010d3c66369814b22ce01ec0cb838725a2015405987210f9a1f9c97c8e990bf6192a60fc07b0d761af476a825d04c2098c01381c7091a3a5c248849b005e021c6fb47598aba1d64992855d183e3b340a58f2c983f052c8b3807b032e1d6414280550aba0a6c77280cd01661c64401870324de3cdc1528f0b0da6230c2f891eb216e3c64018845b00d1230e05987210f9a1f9c32547598296157479b9167032e01ec02a86bd0eb23b341498c1f11863c2c1d3831124f202cc38e87f50e62451a93cc0cb019a4c8c73848c39d9a1af41ad86d3118603040719318983f052c2ae8f370eb23b341499167032e01ec02a932f0166032c0668e711dca0ef4785835b0da612dc79286bd24f23cd42f98c1ea65f052c2ae87591d9a065c02a86bd0e3a1fd4398932d1e160e9c1889146a65b1c843e687e71e6e0a4c8b386d3096e3c9479b864b0be63cd2965cf370cee19bc35e92ca8eb315743ac80cd018a3b949478deea64b494c78552cb8c2a47ac60f5147a5024c02796d2cb1e6d1d660a5855d1e6e459c0cb807b00aa1af493782611d5e06f414b80b30e3a1fd43a8820d06220e9c98083151e15052e03d80550d76052c3ac8f2d21e6130498a848f1e523b3c1ee8f1d006211443918df1018a430c14282a105563b9c758826703860934034921f0eb9430e26091da9e5b1d640a5807b00aa3ccc796828505420aac15682a71dce3ac47868ecf019a070c0ca93251e524cb423a914721854cb602a80b322de1c642f88803216e1c0c78e8b031e754c96254916f0bee3cea796c4bb0eb23ccc0a5807b0cae3b9c0a68f3b1d9e469414380cd0ca2)))) (q (q (ReplayFast.packedGroup 6 0x4cb60ca807b00aa02cc00886bb0d7a3cf48ed84b5265a0d6c99ac62918114cce3d39331900a1eca997c29b01814c9e06f80c0a64b1aec35e8f291e621b4c606895306b63b2c990c29b26414c8e02a80b30e32200c3818069000a45ba990c6bd263b0974167c2cf01814af68ed92a186b6054a2cfc6d30b3d39be05f80110d761af47948f310da630341ad92a11d95201e74c8f131ba910be2128429085e0f441eb916323d63cda0a5cde51e263b0a008c6bd0296004440380c30196033498492e5053e0e8c1dc84b91b9d201e0a586c30d7e1af44038e6f263a0aa41d183a7063e48dc1e74e6f900e4af407191d2900f4c847378806a6271d0c0d452fb81da4bc2737d2fb257a1af414f8e6ea5f74c8431d92fb00221aec784931321e649b2990c14b0022307c32b931d249b307c15686bd07461aec36186bf216a493298ec14b00224af435d85af0b5616c428e9309031638bc07692f1231b46343965313a5a2052c35d92bd0b5e1474008807b00aa38bc0768193262302cc8d6812ca6131aec98153079bda3c2a922c4252489490e33b866f050a490a981d0b51cd54bee212814b257a4bb2979c14923f54bb635d85af25cf19bc33c8538a40b0a7c76342118962109435d85af0a3a015410883d107ae458c8f58455085d458e35d848e9cdf0e8c1dc80e31b9f458c060421189620842377c28d052e3a72008c14b0d7619ec33786bd070e004406180cb019a031497292dd06b6373c25c91d3240a42d47388e6f1cc60184377832d1c3a39dc791c3150c562d726e7c14b0022032c0628dcf019a4b9496e835b01864af48e987231e45474e02f829d0181373e35d90b51b9d3c8e21286bb0cee19bc35e91d30c2a42d47388e771cc618ac79152e58d7642d473352dd8d7642d47328f131b9d37de76a8f131bed474e33b866f23a54a8e39d875b0f664a8a017c633049900460178010a54f0aac8614e978d7612fc2d584d9091500be35d8e9702950046017835b032a052c03d80550d76004425385af0a3a4a9c71b80ed025a4b5e39887f50e7a053a95bc2ab25594a9e0a5802f00221aec25385ab06b61af4236847509b22fa2910d0b50795306e1d58bcc8ddf19dc33782a10ca24adc30842538d76129c2d585b1032a015421284a90df2115485a931f1ce20a8477283ab00da48840d44011805e0a440ca814b00f6015435d80b30e361c7440287f50e761d6c3d987310022094c9518f2509861bbc71b4253802200bc148807b032a0154059871d0fea1cc438c88030ec60e1c0a586bb0c4e16bc28e92cf18361c0412982af1c6d306e1558651183648dc95352cf8d76189c2d7851d00aa38fc076812c98370a74158930c84a71aec0a586270b5616bc28e802f052201ec0ca805501661c743fa87510e621c6c402875b06b60e1c36186bf0d7a1c040e1825308e20abc71f8c1b216a13641e58bed17820e3c8af52c380aa4c4260dc2a118350abe0ca807b055d306e3138c1b1e62018495b4c1b80aa4c4a313c4c3098e3cc2008c02f052201ec0ca805501661c743fa87a90e3620141ad814b0d76306c95e85af0a3a1154214875b00f600443138252a57b12e40a552b9a3d64b5a951c35b0522065403d92e698374a8c60d8f3705564c7a951c02f052201ec0ca805501661c743fa875118363abc8e685f71e69474e1509242983700bc148807b032a0154059871d0fea1ea438d88050eb61cec0a592e5183500be0a5802f1dc71aec74bc1490d861b046f6c723216a0612017c19502961aec3b58e97005e12c437c84ad25fa018493792ff216a486c18a8e7125763b9414d92b6805f3a5c14c8195029601ec02a86bb01661c743fa87a90e6200bc9378ecd1bda3b2c26186ef1c4537b61eb8c1b8972084602a86bb183500be74b8299032a052c8e98ded005e052c0ca829900f60154059871d0fea1cc4108870180aa1aec75584c31c421bbe2d780ed0a3a04b2108c29900aa02cc38e87f50e621c644018763070e1aec35e8211017602fc2d7851d1dc64a8c37792cf04bd1bbe38e87f50ea21c64401870300aa009c0de81c7041e08342f883150e02387c22586eea547015494e81311c4d3b8e38e87f50ea21c6440187630532015435e8ee32546098c12f81bd041a0c5471a52a385320ae2108c6bd04ba098c10884c30299084638c88030ec60a6415c8ee2805f0a6403d819500aa02cc38e87f50ea210940178eaf23d6084473cc3151c6d00be03d805501661c743fa87a90d760f5c951802f017e306e2d7851d183500be38c88030e06015435e8261038e39e4017845500d14a8e1eb805501661c743fa87a90d761af42fd84310a3a16bc05f8261037a45ba6f6c07b00aa02cc0a586bd05364a1c789825d04c2098c00f81bd254637b495bc4c31d1b038c0604ded8e32200c387807b1d1a37b40178082a54701ec02a80b30e32200c38792a3005e4adc8bec05522f94a8e38c88030e1e01ec95e8dd2a3a70a6403d819500aa02cc38e87f50f521aec7668e9925463b2c26191d31c454a8e02a86bb07ae17ec218851d251f12e42d74e9782961dac1c386bb0cf619bc76a8f3724de3ae474b8475065a38fc85a90eb01da0c5492a8e769d2f3b549378eb9070e4b440ca807b00aa1aec05987190e3a200c3fa87030f523a5c79884c31c7e474e2d780ed062a147490b4e9787ae) (ReplayFast.packedGroup 6 0xeac5b551a78d7646ea790c6c30d7619ec33786bf183e3b5479e926f216a0f2c73b83ab16d627b4771c33d06491dae8e08eec8e4300141088ded1d861c84916846b09561dac7674721895e1c847718ece9bdb129c8d2414da34a3af2002c21122ee001435e82ad074e12ec328821d000a0ab410886bd1e4205341438ded07460ea431d838700f601549268eb1032e484a6f6cf21029a0a1c00286bd0dcf0ab41d3831107460ea423ec0550dcd053600286bd055a0e9c188821100aa12ec861814d1da611f495692ed1d96115c6f6447d9e42084400282ad0976053432885f10d7a0e9c188863b070e01ec0a480551d32493491f91a708f900168d587cb00f601547908211000a49bc96d80b30e36201439d82ab239e476c25d8651256e17c478492e31e21476e008807b2541473e155926f0976194495b85f11d964b8c76951bfa16e3c1a002c005235708448bb4b03837a097c13191bc800b1f2c108807b00aa46ac00292af01661c644018703237e3c2475281c3258642dc7838b031e2146fe03d805501661c6c402873b00224a82002c4bb042200148d28ec2800b1f2c25d8f2104220a2c8d2800508be3b4a3e5c19503164c243e551aba35608449578f21002201ec02a80b30e36201439d91bf25423a928dfc71d0fea1d4438c88030ec601548af91cd062217dc15e8c611e2146ae2128f2109764c3c9218ec3032a11540024f2184223c848bb414d854a0532790cf21070e084403d80550d7a18ec25d82ad029a0e9c3288ebd062217c48d5930d1d3a49341478ee7032e11f28d5c2ad0976194435e83a70cee19bc2128611063e3b5a790c21122ee084425d80110d761af47909171234a3af494593349e43084476d8195084a4c3c7908ebca32b0d6c18a8b54a2e31aec8df4f2180f6015410892af01661c6c402873b04820044945815501da389a002c07b00aa02cc38e87f50ea21c6c402873b0e32200c3b1870300223a647618069000600140aa820d07120af278ccee70a5a389a6f6c4251d9e3b3471183d7232a14b439b87af08512e9e76d87b31dd91bbe96886ef22e111fe91f828f1d390846108805f053a11fc2538e8c88ff11fc97983bd246e1f2a23fc211053a49bc02f86bd08fe37b41d383111d1a01ec02a86410eb20a4c059871d0fea1cc425b8ba69bdb11fc108829d24de017c0088e8d1a6312e425d86410eb22b4c3d98bd695a712dc78447b38d761af41ad86d318191d6625d84b71e61190625b8eca88ff084414e926f00221af42128759074e0c443d98657015211fc32092ed15a51ece3ac8211053a1af41d3831124de004425d80a908fe190425c8ad28c83109433786790b1614f4320447f84220a74937801100f601547118ec7052638dc059847f26621c6a320c07b0d7603b42968d311a6a190490b475984220a743ac805f1d191d66108926f00f601546f684bb25ee02cc3ac84b91e191d6638d88050f6612ec108926f09721d626f6c211053a49bc008807b00aa12ec97b80b30e3620143d98ded1d86307c763847f1e1537b603d805501661c6c402875b0e76004435d86bd1bda0d6c6048155001a00ba6f6c211053a49bc00886bb23b61b4c7638d650c4a3b325ebc6bb0d7a3ca47678f3d21e60d6c9648f328eb3004403d8f3d1d9e1d6423f8f32974f4a0471a447f87ae11fa569cf191d9d1f2e0ca81971e19084610887018d7a0a7c927459d853e1af41d183b9077a39a223ed1ab016510be147915e8423004435d821101c610bc253865724da1674969442f842201ec02a86bb085e3c3498484b90316195c2d792d10a3a02cc38e87f51c5e1cc497d442f8422038c752801100f6015435d8197085e195c9688c1f01661c6c402875b0f661674784806121e63c2c060829b1d86070c23e459d983e3a9435d86770cde1af421285fb0c2a25246af8c0701820a6c76182c104922b4a217c2111d4a01ec02a84b5096e12ec7858f0925a2307c1eb85fb01661c743fa87a90856115c788421180221aec33d866f032a0844253842f0b56195c2d8859d0b3e43cc19692ff18c21c0490d8315175218fc5d347018d764b3c85a872d1cee200c989459f8d76052436186c11bda1be22cec6bb094e16ac00881490d7a109425886f909163b1c85684d505363c8494a8bd6885f129c35d865722ce3cf425884ad25c24c92108c19500f601542ce84b90cae4b44059871d0fea1ea4398842f04221c042ce84b9032a01ec02a80110cae4b44059871910061d0c35d85ab0b6216bc28e867b0cde0abc85a832d1c3a31840d4442f8d7616bc28e8055259e1154217459d80221aec35e91cf0cae16747588eb90da6038c606895301820d6c948459d832a01ec02a91cf0cae4b44059871f0fca1f2c00886bb0d7a4cb487992bd0b3a0d6c6049305181916760309321032a0044369859f0b3a004435d866f0d7e44342a38d66a57b065403d805501661c6c402873b00224af2996d2d100221aec33b866f0d7a1854992932d0bf625246038d6106b64cde3699321a6423b3a996c71b100a1d6c008807b0d761af48ed835b038600bc60451cf89764b448e784b71cdd473e0ca807b00aa02cc38f87e50f96004433b866f084a18548e78eb11d72148c2cf51cf832a01ec02a80b30e3a1fd43a880bf00221aec35e932d0bf6301c6b0835b07221b4c76791cf0425)) (q (ReplayFast.packedGroup 6 0xcb4072829b194a16bc28e8c0d1a9a18ac7578e3703860c5409787330fca1d4c10985f51e6935367668e2303322b4a606c0551c7e3b5475c8199062a425c6064ca585361af40028243002225f4569922d234e3abc71b86d3062a2d8412482c114e52b4e35d86bd02be0394002824300aa01fc256862b1d32388c18a812b0e661f9438f80b30196031473281631bb125f600886bb0d7a057c07280551daa3cf4606807d22ce1ccc3f2871f12fa02ca457c0050d7a39543ac806105364c72391c6410d761c8c2d7842525cd1c8e33786570cee109430a92d10c82001402a86bb002222bc235848f004a0f441ee91551ca6397c72d91e508a212c4369842b12fe1ea43fa871d016603143918dcc915f19bc32b8677084a18549688641000a090c33d86790df222bc359832d0a7a0a6c4a4807d15a618ac8f58f331c6e1b4c6a64ad38d761af40af80e5002238fc9858eb9062a485c4bec0cb018a2b4a457c66f0cee109430a80051cbe391472d875901c61b4c2fd829b12fa0302359c6c30d821aec35e86b28eb300149774641800a090c05f8ca524de22bc3208758915f02fc05e865724de357c35d86bd02be008c45786770cde10943054d619c4649547324d5f800a090c72f8ec7248d329600284b9017e090c35d86bd194a1d646af815f00460984320c6410c563b1c25b8f249abf12dc72a4ca5817e3b1c6524d4d8a5a3532652c0050022195c96880bf04861aec33d866f0d7a32940af832d004603941308c0b019603144a48ad30c5639c40b18dee929319bc33b84250c2a3b3c4a68948994b129c05f800504861af472f8e451cb2491c03f8f1304c237340de80c522f9302e253800504860154605807d01661c743fa8731181a18ac7578ba71c6d303602a8e3f174e3ae2605c4a7017e01541298e991c4601fc18a80b3235a489a601c1991c7e38dc5ebc62b1c452e9e18a812a95a745d473b494d9daa17ec74c49499daa3a6471188c38da60c545dc48bb8a5a04b2457c67b0cde08841148326900f0a5474c47218bee3972359c15f003a03c406080d501be06222ced18f0e0511f600286bb0d7a39440588ec284a7001435d86bd1cb23b34058d1c502bd00460cc819d1c71001600280c30196033400880b11cce45dc0a6c2ad0976461c6e740b180220014065859c8023001406680cb002202c40a6825325ca2e9c7734253829a004405886bb0cee19bc129805f053a3b1c23e8c1f1d1a3c2c25b8ad30c563c4430585f31abd11f6008800504a60a74763814d01861aec35e835b1812474c25c847d0f664aaa23ec011000a02c406182530d7a1aec8e984b70cce19dc33786bf044608a42f58f410c161acc6028c070c2e302a129c14d0022001406280b101861aec1298de5183e1c8c785862b129a11bc25b821088df3a9460f86bb0cee19bc30a8f090bf6357a129c14d0482004400280b101961aec35e835b1812094c21290f308de1ecc3158bd7216a39c2237c6bb04a643cc35e8011029a0d6c0588c090c523cda129c6bd0d7600440a6835b0162303460486770cde1854603863d1d72230c798415391863ae20a6c011000a033405880cb0d7605349728edb1dda3af4773926f0da63a740a98eeb1ac1054e00280cd029a02c475e926f0cee19bc306414d8022001406280b1019619dc3378df725ba052c0a6805f24de0a747678ec71d1a12dc6988ed30c1617cc966414d800a031440380cb25ba02c46fb8011018605340a9932500c2084616180c082a71aec33b866f084a17ec30a8949266e35820a6c01101621aec33b866f096e185473785fb1ac2053436984571e75053635d84d1194902c600280cd0186004435d86bd0976195c0a68edb06b622bc06082ab1d3a02c494e8b54816312ec32b8005019a053476d835b0d7a004435d80c3115e03041558e9d013a027c0a94005842245dc1298005094e084435e863b055a0e8c1d3865107520c4423790c3043a0e1c058924d0e4211f490c8eb08e433b942558ee688df0ab431d83871bda430c76684ab249a3b3a129c0050422004436186bb0d7e1af4390825322ce1dac237835b1812303431f8f3d216a0f2c73b859f87562f1a237c00504a6459c35d926d1e1a43cc2cf42538e420014253825300be4adc15590c308de3c242548f0a88df129c86180110d761af41ad931f181211bc06084dd17c9094e3908005015e02c425380550d76094c45d92d51d4a3c3478485af0a3a38bc07692f10e5a1ccc40187e50e061d4c03291cd006217c48df48bb8422004436186bb0cf619bc35f91c118061af435d80110e420d6c0028eb11d2e22ec5aa4e9786b6004474b8eb098071c841ad86bd00221aec60680050b26300c90c82110d861afc8dd8b6b036a0f2a8ddc0111d2f02bc058815380f60154188915f0eaa1f343a0815284a746ec390800502921b0c36086bb095212bc12993071e19094e00284af09520844008835b23b63a5c12951db84821b0c35d86bd1e661c8c13f8df1239f099c53e51bb800a129c10891bb05564c3486184a91dc946ee1088edb000a004436186bb0cf619bc35f91bb22e212ac77391c1a16a0f2c630c32d16d731845b551bb800a084425484af1dca3a5c7734721800a084400886c30d7619ec33786bf0e42459c3b58f21096212b497e926f234e42d42cf83cb253e43cc1968f0b2357) (q (ReplayFast.packedGroup 6 0x1c91c82ad1d8d1c8e00386f924a61c8635d86bd02be0394011800700aa0e8c1d391ed04c20ea41888d6100fa02cc38c871d10061fd43a18731034604ac70e46f988fa001c1c380051c96396472286f9095612b49268e5a8df3001472c807f000e015435e80b322f61c743ac8e490fea0ab43a891e7074d11f6003867b0cde002e35e829f07460e9c1dc8328800f001435d86bd000e39440af80250e4600140038e2f1ca21aec23e8ca524ae090c03f800b1d4a49bc76186410c56307c37c92b1033606349818f0c8df3129c25492b71e11002e0038e2f0016066c0c6806da6123c32005c47d000e3b6c0028e2f1ca21aec35e815f01e2382c652921d0e06200c3968719051201fc0728055016604b425384ab0a3a16bc786400788fa1aec03690f3000e49bc32092a70df21aec87980050d7a1c840058e548e431aec35e800b000a015435d8e4b1c36468c72f80cd096202cc38e87f50f5212d48b183d107ba394c22884290a3a14b42d78e5a800f1aec03690f3000e1be600884bf1b9d001e23e91d70d7601b4879846b000e45c475580cd1d2d001e23e806d0d761af4003800b82be00948a34007a3ae01a4235800500aa397c7258e4523ca12c406684b522c60f7472984512646001c005820e80d31aec879800500aa130498a9163004a0f748aa8e531c9639547228e490062114406680690e06200c3a68721239901b6002824300da1dac9378c0300da1dac93787590d761af40af80f108fa32940028243115e4aa437c805500c61b0c35f87a522ca3844766802d00fa462405991670c7e3ccc85a83cb253e0eac09f89f68f4b01b43b5926f0eb21aec35e815f01e211f46528005048622bc954805500c61b0c35f807f0f4a02cc25584ad08ea3cf485a83cb1cee04fc1d589ec8f4b0014121926f00aa1c6440187030f4a18ac8f98e028f4b1c64401870300aa47cc70c476b8d76380423e806d25a21e946528df700da4b4423e87a5000a090c569824116061dac25584ad08ea3c82581d26500fe1aec35e815f01ca329402a80b30e3a1fd43988b0300fe3792581c0551c4e2e9c74e4ad38d761af40af80e515a630323d2c0051cbe1d647258e591c8a01fc25687a512fb066470d47a5819a001402a86bd01661c743fa87511c360c54581820c8df301b423e800504861e949378759194a300c95486f90d76109433786790972357a45dc3ab03451be63ac86bb0d7a057c07284250df20014121805512fa01fc059871d0fea1cc45eb88bb0c564c2c09648bb80aa22ec7674bd797ae38fa4bec0551d9a38dc799807d0a5a4c42457cee51d7a18ac77647a5884a1e9400884b91b9d1e9623e806d25a21e9435d86bd02be0394011866f194a109433c8c0b1abe01b4968847d0f4a329435d86bd02be008c0728c0b084a1be402a8e6701661c743fa87311a9a01b423e92d10f4a399c35d86bd02be039433d866f065a329421286f9115e25f49328de584c63792733c6790cde109429e86770c2a01fc79b8e371e6647ac29689369bcb01548de497d9dca4a747138f1900fe485a457c7a5194a1aec35e815f0046039460584250df20154457894912fa01f495c4c0b8d7a02fc1308c0a8f4b109437c80050d76397c72c8e450f4a17ec03f80051c9603349718e5c80db001435d86bd097601b46f2805f05564adc72a815f018203c47464de58d763794700c199031e004485a8e1c9bcb11f425d8e67194a1aec35e815f003a03c476382a701ca475c02a8de50b5e14747698e991c423abc03e812d0e661f9438f8e0101653b4e25d86bb1bca16ac23e806d1cce329435e815f003a00948eb8ed31d2e137c2214ed389761aec6f285af0a3a11f47338ca50d7a057c00e80f11d8e0a9c07291d700aa17c492891cd00fa070c3aa92c30f9a1cd47008e37062a04ca700c67b0cde0cb423e800504861b0c35d86bf08ea48845b54de588fa12ec7338ca50d761af40af801d01e23b1c15391d700aa379474c8e011d6201f490c91969bcb11f425d806d1cce329435d86bd02be00740788ec7054e00948eb92511d2e3bac7698de49dd719bc33c92c69da7070c03e80550be24b0c8e684ab0eaa38e43e6831523693b1e74680c09d2f48ac71a4e8d8d861b047464e67800a396400291a51c9218a4121406d89761b0c36086bb0d7a01b40af801d01e2399c15580c11d1b0384737c0d70311399e25d842500da373c23e8ca523ae491415388af1bef3abc6f2d22b1c6d373e35d866f0cf200446afc5390b5d329606580cd23864caa457c3d7095201fc8eb86bb0d7a057c072805501661c6438d871d100620143fa87030dd21cc43a888af194a353671092150259329635d86bd02be03c407280550386004c0168df9062a457a457c6bb0d7a057c0788e03243a3a62036c4bb08fa001435d8e4b1cb20a2c03f806d055619442f88e5d1e2e1e960c78011216a3902036c3d7095211f40028e4b019a22bc35d85af0a3a015422a84290f4a200c381806c915f0014722807f0516004472d93291cb9190695792db1d7911f600282430d761af432b86411ca2307c0af802508fa18ac391d1471e1511f6320847d05363b0a320c6570c821c8c937829d0d66357a391c641000a1aec35e8723115e43cc2478e55004a057a457c7230cae4b4432080050486015435d867b0cde1af4457815f0d66) (ReplayFast.packedGroup 6 0x1af41d587208ea7001435d86bd1b2e480c1d58bcd178e11d41578d908e5b002c02c80070dde4a6471347238d7a1c865e6847109b22f0238ec67b0cde1af423a8bcd065a43aa377c6bb097616ac2d886bf0d860f2c8eb86bd1d7a39941d580cf0df21bbc5e6847523611bbe0ca807b0cf619bc0d387490fca1c7c0598475065a2dc2373c0050d7a365c53a8d888b3f1c7c059400780b21afc361800b0796475c0ca807b0d7a167c97586e706b61bbc38e855d1ce60eac0678bcd08ea02cc38d88050e761d6c00382651d2608cc77e471d8d7e1b0c1e586f98cf619bc63046ef8cf619bc773855d18c11b9e04086bf0d860f2c33d866f1d7a399495986b3865a46aa2cfc0050d761af46d18da71b2e42f41ad859e8c4f1cec0b8831f1c2511fe361827f0d761af46ee8df10aba29f48fa823308df1b0c33d866f0d7e0c941e38b6a863f03a40a7421380b24a62034c0050d861b046e390bd1b7e1ecc0348da282971aec35e8b5d16aa11c45a7406d800a0552034cf130309002e0348005001501a635e80690536098400f824b00d20904109814b250e3a1c01a8ea500b2195c9368c1f1e1601ec96886bd053609840de8f0907ae17ec71780ed0326004c37488050e361e9c05991c9018e01b2109c6bd00d20a6c130801f0426092e07184b70181084e35e80690536098400f82530cf619bc19686570cee18541098eaf1c6e3cdc8f588c31e65084e35e80690536097432b866f0cf60cb4125847d0425092e33786770c2a1aec1258eb91d563ac475a855d0be62e92125c6790cde14f435d824b174a2e5c905930b1e61092e2ae8f3d2416092a129c0e322e5084e1638b6a8153472c043406980d21f2c4be8e5080d3468c002865725de094c03481550cf619bc19680630d761af41ad80a91d5e38dc79b8059038603b418a8b6116ba1b4c31e8f330426130c2d787550a3a1f3439a813281530d6c212867b0cde0cb435d86bd08de02a418f8c0917ae18ac18a8eb8863f10941ad831f08de1aec23e85af0a3a11fc75c8e2124364a8c02b80ed100a1cbc096447f862a08d471540a9898602a223ec55d26020c54758446f86b61aec35e888516aa2d742ae8bd70c5603b479e86270b5e147496b813280d30014034815582aa36ba034c66f0cae19dc30a825325de19ec19686bd06b601a47578e371e6e47ac18a8b5a80d3094c32b92ef00d212e4976431f800a1af46cf8d911e46371a129c65725de19ec337832d00c6001435d8da31d863b3474c8e231daa0164076831504a6109418f84c30b5e147409987330fca1d4c1188e7d037e083218fc6bb1d9e4be43698ba884a73b5433b866f1d9618544a6824b8c4a2eda0aac2351de1054e33d866f065a001435d86bd1b3e36446d790bd232901a61ad86bd00d218ac61186d31e5901a633786770c2a3cc479e855d00d102a625b80a91e163ccc79b835b0da64b2a054c0a91e1a3cf41ad862b1e5902a633786770c2a1574698806908de18ac60f40698d761af41ad87b302a6301a031c06305220a3c7524063900e3b0a005cd93046a393a003c24d001a070c0aa8eaf0aba3ac2002c6bd000e002c03182a907460e9c1d48311000a01a41de91fb049612fc3594069800a1bbc0314005800e46e40318007000a45dc154805f0d7a0e8c35f86c3074e0c7c1e781b10182131c0058e2703363b9a002c069000e018c35e82a9074e0c441d183a924de0ef435980050496131c0544069800e11fc031c0070d761af4034806302be009424780bf097e0e8c1d391ed07520c44125406380c601a6034847d04a645da002c00b000a090c918862b2465094e003847d070e1af431d82ad07460e9c8f683a906224934125c6bb0d7a057c072800b049649540cd8e72849738740c88e3880d311f4005809d015a001c00280550d7a3914725806922ae0a94130826307460e9c0de90ec80d30014005809d015a001c35e87590dce3922005c00b049601a412986efa54e45da129c0070016092c03486bd05520e9c18883a3075249bc35d83bd04a6057c39686b301ca13046b082930151094e0058007049611fc034424b800e1be49028ca480d3002c35d86bd08fa01a40af8025091e02fc25384c10dde1c82034c00b00c711f40028e451c960a2403491768017001c00282430d761af4005926f05520e8c1d383a90622018c93c86f902be329407283bd0cae358431580a880c7001c00586bd05520e9c18f83a324de1b0c35f825300c645dc1e781b10299018e35d86bd0e3a057c0728007074e0c441d183a9000a090c03183bd24ba35841258245059a263a38ec0050eb2392414386571c95094e003800b0d7a0aa41d3831f0746017c02a86c30d761afc391815f01ca1cb41e781b10182129c38e80b300fa01fc129471d800e1af415483a70622015438e87f50e6204ac00386bd05520e9c18f8e2a8e5b1aec35e815f01ca001c91c82a9074e0c441d183a924de017c02a83bd0d66358405c84a700fa45fc0598dfb005a4622391c007001611fe35e82a9074e0c7c0028e4e8017001c33d866f08fe1be40058ca48df303340658007000a4824720447f800e1aec33d866f0d7a1be414283a3074e0ea4188872302be47b4194802301ca0ee4130847f1ac11c8e35e8007050a0e8c0028e45051243c472546f988fa45dc39184a70d761af437c815f003a))))) (q (q (q (ReplayFast.packedGroup 6 0x15c03f86bb03461d1c3a487f50fca1cc438f812d0166147425384ab0b5e36fa0aac0051b46369c36181691b1209fc133862924b1052e073812a805f00140178229045636aa017c007000a19ec337832d005e055435d86bd02be008c377802502c2058c0a482430d82199c33b866f0cf21acc373823124ea17ac16986570c1a42d485885370a2a11bc37c84a502963cdc71b8def1d223ccc13586d3159d1be6012801708ce107a359c2350d651bbe35e9270855f0abc5b5415382a638aa373c0051b551ace0028dbb1b4618ac32b8dc6805f00140aa8007005e0b24932446d88da2daa017c6bf000e19ec337832d005e08d432b86c30792036c91c814108fe01740a482430cde19e403b84650a723be435d814b09aa16a4237862b1e0511fe01f86c30d8244da237c9491d95052e5b58bd708e2052c18a8e990c563ae2236c4711c56054c0a542af88e2052a0a9c3151d41052e0a58b6480d3015c02c8e20805f052412180050d7a36ec32b8dc70c56368c14d926304c1001e0028007005e364c1168e4e805f001c0028069005e001c93786c30d76054c157846d045a089c13d8ef9216a0d6c35d86bd1dae3bf42ae8a7d04ca3a12236c2af06b6054c017800724de0014236846f044a36aa237c0051b4e1b0c35d86bd1b3609ec237446d800a431a157c00724de00146d1822d1d7d054e003822b02a506a6013842082a700141148daa805f00bc003800500d336bc1168ef0805f1afc36180690796001c9378005005e36ec7728e711d9a054c1d5835b055e196c01e926f0d86002c236822704f500be0349177000e01a435f86c3079606a4017446d81ba1aec33786790136136423f41a9855612ec06e805f018100be93780050d761af46d18da71b2e00bc1ad81a90756002c5e68bc71b6e11c45e08dc309ae12845df844f1b6501a6034846d000d11fe29c85a888fb10ec29c446d853a017c1294069800e0014034822b1b5d01a60038657045601a2005c4c5256d001e35d847f216a11fc0038e5900fe002c8bb8e5108fa393c7228e4b0976396c8db8011000a364c8eb813b0466390c35980c91b9a00f423646b3837e01648b791bd0be20994359865088fb39147258e5b236e394400880051b26036402c805d23ae1b0c33386770cde1afc33c83a9078e04ec11985971c86394c2f6847d1b9a00f403b8e5d08ca178c72a85330c2217dc2918d408d670a9c724447f800e39640058e5123ae392c36186bf079639047288e45048619ec337847f08ea1aca23fc07f019e063c02c9210800f002c0038f0b08fe45dc0cf93091e1a157477880051b5e036402e86670cee1af409d82330b2e3c1c2f686e7054e4c3c1308465003201da373ce871db61b0c35d8ec304f6099456885e31e21165e02190ae88ff001c0058f0b22ee3bc476d8e6b1d4a016423f84c70b2d189e15386508b2f033c0c586bb0b5616bc2d8851d1c5e03b48c6812c88ff39ac0c5807b1e1a12ac25d91a5000a36bc76d80cf00b20a2411992d88297052c1c58b8c88fb09b4064916c88df099453e40078016001c8bb439380b2083a126c6c30d7a464c12e41a9800a1af46e38da31b2e18ac1ad8c1a800f002c36186bd000e0a9c12e8261003e071c14181a901a649020d4c00b000e1b0c15386bd04ba09840e38283003e098c6f691d7032a01ec12681a9000a367c6cb920300b20eac8b6424d800a369c0d4c0d1248100be361827f000a368c3738da6800f002c8eb819500f6001c7578ecd00b2070c1ad802f035200146dd803d06b63abc8eb8195049a20143c5839308da04ec77c446d81b2017403b84df03750e4e0ca83a91cf20e4a126c07b0e7605c418f8e1083533b3477286c30d761af413f8def04ce032453e824d150a1d6c402871b0166165c85a8f32805f3b341ad8eaf03863b948eb819500f61b0c35d86bf0d7a0f2c73883ab019e2f3415784c70b5616c40d487490fca1d7c01742af8d761af45e38bd10d821afc799858f0b862f220a9cecd1dca1b0c35e92e8800f002c36186bb000e42d407082af0df211fc0a9805d007a11b4237813b0ddd11b637c835b0d7642d48eb819500f61b0c35e855d1d62016431388050e361d3c3c5846d016611f415a8efd0eb2457a23ec6bb216a065423e839288db1aec85a86c10cce1af433c84a908ea11b47948be908ca12848718f1d0a32384c2858bf68c4f01ec31341538d7642d40a9447f86b6002c8eb819500f61b0c35d86bd04fe1c6423f8267019229f44238a830aba11d475880b303861d8238cc0050d761af485e91cf1b111be61ad80e10d7642d400286c30d7a19e46d38ee700ba1574237813b046609ec7408a7d04d6377401e809b02e201dc857877f1c0e3b7c2858bf0855f038435d90b523ae065400286c31b463af474c8ecf00ba0164255855d08de04ec157803d0ddf01dc119827b09ae026a157c0051b4601ec6ec80c901661c6438d8803100a1c3c39d80c900f60544119800323ea020a003c4bb0016475c0ca807b0d861aec35f86bd0796001c74c8e9d1cc60d6c1d580cf114a2f345e384750aba02cc75887190b56200c2d89312800f1afc361800b079612ec8eb807b0d761af402c80070b5616bc28e86ef06b6070c39687530df21c8438e82af0e460ad4734824d0eba1fd43a8820d0eb30e3c542823304f50abe1578e1c8e43) (ReplayFast.packedGroup 6 0x12dc22047e985fe1dbc3ca83ae802704b486f80128fcf12dc27347e587b6106a3f0c0270839040e90781028fbf0a242fa90ef07251f76096919f0e491f6628581048faf1ce48c547d1825a4a5c0a846498df219223e7c311242d1f360e482028f971a2c34283568f8f12dc01a47c1855a0e923dfc409214243f23dec2ad01811ece90f80648cc70c6437f866280c7035c03147b187b6107a3d4d1d10e151e96082854102591e8e1f083df0d051e7e3bb876c8f370a1c13281c123ee093a3ccc6db21891cee39d875c8f2303842734789819246cc041432b8d520c92191c3230cea0caa3bdc297245d1dd60c6919a8ed70a2c952476380f24a123b0c68521a91d7e34290d68eb71af487b414b831a052a125c06104951d660c692ba8eab0a3c8f14753800a42f2032c05500c901ae02a806a80cf0154033414f80f6053a106c0590419021e03c8086811701e4045424f80fa093a0a8c07b02a110b602d842c8857016c215408380f2020a23dc07f08f510a602d84288863016c218413380ae04ca096c057025904be02b812e8263015c098412b80ae04aa23cc07f08f1021603c8084811301e4044425180fa09420a9c68502a51d463fe87f08e9f1ff43eb474d8ffa1dea35cc7f50d711d2e3fa87dc8e931fd43de473b8fea1d2a394c7f50e511ce640192de8e67200c3d847318f361e62396c79b0f111c8e3cd87748e431f443e7471f8fa21f1a38ec7eb0fb11ba640586e88e371e443f447198f221f82388c7910f811c063c887a28df31f343f346f58f9a1f7a378c7e50f7d1bbe3f287488d6b201435a46ed900a1e7a331c7f30cc51ba63f6866280271bc400946b98dda004a35ac6e9002510be02c842e8303062c0c046b38d3e4432358c5872271199e34286b88c831a1486546298d0a43322f7c061215517ae34385ea86171a2c185430d8d160c32110c05f04410db635e836c8a2b1a2428a45718d7615c22b9c6bb0ae515d635d85748adf1aec2b7444380c2110a03bc05d00ed17b634385ee8bd31a1c2f6451b8d12146a28bc6890a2d144e34485128a331a2428c43098d160c22187c68b061d0c1e345830688ff1a1435a436f8d7a0dba1b5c6bd06d511160308444888f0184223444180c21102008c46b002111de34f86fa88eb1a2c86e447387c64362237c05f211d11b60028dbe889300146dd43cd800a36da1e2c0051b650c7e0028da6857700146cf42b7800a365a157c0051b21083e0028d92834700146e1418180f60c7a0bfc0cd243905560c086cf02fd054e35086b081530a2c06780a881cb065402c8315250102ce2dd90ce81530eac15d40638942026a01ac061089100be1e686c90789004638080068017200c39c4007806a3be400380351de1001e005800702c2058c03f81490cf619bc01a832704861afc01786c3078e068c5b5847508e2004493786411c56015c0cc8063044e47d47428e091bc200e406480a880c700bc01a8ed68023001c0a4867b0cde00d419382430d7e00bc36183c716d611d400581a30d761af40af80e502c601fc36086670cf201a40a991d7055e129485a859708ce004435a8537035e38ac09587330fca1c7c059806301923782031cee70a4a42245d0400b806a3bc4003802f006a1b9c03f81490cf619bc19382430d7e1b0c1e38b6b08ea018c93782270c82002c3208ed71cd2066402b80cf075646848b6400b80fe3874713846f0756002a031c0070cf619bc01a83270d7e00bc36183c70dce11dc0a4824308da11fc36186c10cce1aec33d86770d7a057c01180f103120c2404c85e9040500d60178007000a018c6dd8f0b1dca38dc116823323ae015c7578e91062a06fc10687550f9a1c5c0aa81631bde01e4064826d006a020a0aac007005e018c0028dbb045a3abc1198e91037e3c2c8eb8e3700ae0c54106874d10061d8c33d866f065a3b940a482430d861afc35e83cb1ce2033c1d58b4b056e092413192651d99018e0a482430d86199c33d866f00fe05541168233065a01a4107816302760a0c0b09265061a018c239862923ea1acc1d481b518e201fc35d81990dde45b425384ab08ea16ac758831514d91bbe33b86670bd603246ea8df51ba60c542cb8a6f0bc637a2359c6670cde1afc35883568c53018c361828300d219ec337832d00fe1aec74e8e071bba3a0475e929d007209ac0df820d14da1d5423887cd0e2e022a239ce271b9237e48fa80c923f9083e034815508ee38bc7528e6b1db63c44743818d019e45540df828900fe0524121802501ca03c470580390c5245bc10784730d6518a62f885f721623c2223bc6bf0d860f2c33d866f065a01fc0a4824316d611d423b806923ae11bc35d86bd02be039407886291cc639846fd8315037e00e410686b380261bd43aa46298d761af40af80f10332475c0348629019e4842314c0691d3a381c740929d037e460c0a5446f9c3a389c70f818f019e0eac8b6826304ca4994711415580fe052412180050d8619ec33786bf1b5e369c6c881a30516015c0cc83cb2406365c0aa83ab24ca49bc131832d22da11d48d541a380fe05840b180050d76369c6c892251b1236341458057033200cc0d180830e22201438d80b3095642d46df41a3800a098c13392651b45002e937805b11b638d40058bd682ab00146d392031b22365c0cc83ab02aa363407380051b22)) (q (ReplayFast.packedGroup 6 0xddc1b64ed387a611342144393837e0a5c1c94ecd807a034403b4ecba1b6110a763c0b9016e1942761c49d07ba121a75fc0e902a115a62b4815e9d7b0de484f4395833a0a641ca4eb987d61a0a75ac56b0a753ac614e8275039a096a3e8c19301da1f42757c385030a497c5aa4eab80ba06e409f4ea58d7a0dcc3684e9d89ea1aa43414e998dca439a3e3c7c708d13a5e27c841c86670ccc6f64e938b9e43f26e7c5eb21fa013c6e74e9185da044c1864e8d8052424c08885148abf163c2af4e87870a026413f440f87fe103c0144e85871e0ec2740d035207e18ac8224e7d85ae0bfa73cc40b08d139de1bd83069ce706e41e74e7188e24232734c58706fe39a2735c1f70bd539a63448d8c9ccf1a9423e4e658ff21dbc93447b788e2157a391c7230f6d398e27b85749cc31b6c7294e5da216203a72dc58f0ac1394e350847e9ca31d44407497f86fa25fa727c6a11c971b7c23f4e438092026a720c1d103a61a0a71fc3851ba938e6244848f0af6159a71bc07f09561ce206ac0d504ea026a71ac6950dad38be0208076901320243fb4e2b89fa368a5d0c4f51741389e3fd85609c471c443864e2180c214d270fc55d08f1387602581269c3718241104e198dba1b42709c0b7037538460c980ed029d22be062802b0b7622bc27347d980761f62705c2a50181382622d850b00ce49240824e0780ae4c42701c193029e4a5c0964e018d4237ee36e910c9bf317546fbc6a70d0537d614381c104ca093a215c4b10be610aa6f8c4c3088d37b61738383061137a61b382a5073d3796351833508fd378606a809a9bbb0b5c3cb4dc98b1202640c44c0d901a172c3f74bd78b06170a4bfc2c7079d25ee1a8862892bb045c184494b83de0c1a49bc11d068a0c2248fc57f0da123c62bf851291331a8c88f456789fa15c2211c40921f90b66211895d0b060b644bd86dd11e2252c342897f00f601fc0a9910d126e19bc35184f10b2a22642b387c90e5a2f5a211c2d912f6108c48f86db05b225ec0a9853f126d108e2c38c0d0846371e2058c078a26300e33e90fc92f30a941d248f1980e15f435d82d912f621763428ddc88470b644bd86db11e2108c6e38587123d108e4788dc9180621741c2842305b225ec34285130cf21b42211c9790846247c2088c0c90730264141442391e2378416c897b0dba20e220cc4190036108a6f0c54b12b9377636d86d09bab035c04d4dd3809212746e7c3dd0835373688686710bd5372648f883985b225ec2a089370d4244c441c4dc78a96160c4ae4dc38af213dc28a42d985b230326dfc5950acd36ee1c583609b6f07f418648b78af602640ad818685b30b6447888b70aa225726d3c6a90a79362637182d30cb50b6645b895d05b215342a3891f126e34c62058c0b89ea145a45bc4df116d051e03a814692db0b6c1c7831a916f22dc47848d98cfa17ac87e804f07be106a45bc2d90a9e152448f893710fb15fc3dac4f50a290d8e20885e885b303f46d3895d05b2252c46c887d0f6a22dc1b1878505ae1bca3dac5830d7a0de43da891f0d12168a3dac97f0d1e01ec03f856509da1f1416b87650f6a0c0c357850d03ae17841f785ed12d9242e354832691b3045c41c42d985b213dc27e891f0a8624da2d1c6e10da10b666d3895d0aee1aec07e82d90ae2302c4b686870dc205ac36842d98aee1aec4bf868f0b16168449b82d9101a1b642d188b70716236437291030d12150c48f45a392fe162c34782d9101a1b641c385770d7625fc1bc815b06da19b417786d111321b941c788d885b3168c2bb876f0f060d8c45b815b05b10d8e4bf807b00fa0d8c925836105ba22641c3838b10fa236419783830dca20560da83c885b320541bc82d906da43a415280c1036644140c2890b011a34c216cc2d905d236226d9c38706d9369e6d3854d123d36be2be8da29b571aa429b4da7823220e26d1c15b0ae1367e20590fc9b37174c0144d978b0e144a6c9c58f0ac5218e37188629b230a941d14d8d8dc61b426c4c30110f9358609085189abf174c2e880289a9b1a1c36842cf85820b3a698c63910b932961bb86d098e347e41d841b3836603025ebcbd70da13186091830c97af0dfc1bc8bd711b20e2445b4c1f8232145260dc1f7060d25e6485863112f130364b68c0b8c5e25e2603c38510ba300e319897897af01ec03e837906c222da5e8c2dd06c52f361538bc7838e096a5dbc2c7078d2ea62be86d0974f12e45d2c4e501812e8609185148acb13b42b24b97854a0d9c1d34b7180fe12b439c4b6b81a603025b0c57b0ae92d76070917296b700c4066845d00cd2d562c181889697167403347f581061fd40d24b038d06072401485d104052b4e0cc83150255181627e85770b4215ba301c6030c0a1a0a567c5d90d050f9e1f383e50d052b1e1c18306885f0c54073842f230204aa542c7a3083529d60bc81770cb129b625b844292fb13d4289494d837e4afc563820c92930b9c18348db80ce230e94180848cab1954368480b87460e941bc880a915f124404246598cb21b42452c29323b1221605f84e6908f1614368435b86b606540a7480b85de43a2403c38505011cee14f825283c30704127873b03c1201627a877e90070f4c21447fd834a02143fad1e90e891fce15690d28fe31ca438947a5a43e1ca48d787a500cd1fb616e835c8fd7) (q (ReplayFast.packedGroup 6 0x162c2d08935123215444924f4b8066041240bc7290e79060601080150afe205a0a5c05d00c23d440c680e700be3d9c05d8053034a1d1c3a291af2332052c56983111f0a0ed41cf835906ca06047ac4f259e4a001407e8f4a9e9b124c0424f4b9e9601740308f51027e14942a485411f2620f441585b90b6e443433985148fe300cc06387f09e9701740308f510b7614947c94f2580ba01847928f509e7743f4793c67d0a313c9629285450a9224d44b14e1184ce255e1358f73045e3d8a43ac06100be1a9430847538b1602f4030805d0042007433c866f0d760abc8b191550a7a14b43a9892c8eeb018433e86710a79144600e837902bd0c5e22a844d1ef100160028583000a112c05e80b50b12139a002c51108aa1444030805f000a117c82540058a220184002801188be401a002c0110a220184002831388be416a002c2890a220334002819b0eea162c7109179062e0c4c22f8525105a0d541a4893d23e221d23bad0650a23018402e85110eea00142c58e210896255c79281371c22018402e8f3a92af00142c587751e4e3884225805d1e96420c7a6845303461b4436e89569e9b112c7a5908300c201741e685a29e97018402e90dd1e93114c22c8f8a9e8b48d418f4f278d9205cc2e1477580c2017479343bf8dca1b441df85c28023018402e80110eea3c9e7a68f4a8eeb3fa4008c00500220184793904d0d92162c22580bd016a08bc0b985c309ce195c22a80610eb2126422f806100be4214819904b200e40b483f84b3052e1dd2793c6c90b163884030805d02e6170c7938f3b9ea23d7429285b3125d3c9e2c58e211c2301742918453125e16cc7af45119ef6114c7c040118a221b14008865892af001402e852308a624f44a08f55113642ac3fc8349067a1dbc43a911d11211d6622d845f20f1144622580610a22420c86b84550c27116c78a451180221b42072c525125d0016072845500090a3e14791dc800b0394030904d01ca117c4ab86130a2216ec2db86e1000a01848168f2b0eb21b447088f3b20e538460309007031a032c02f908720951d660309007031a032c02f904b06221d6482d8061200e017c8258657210a0a5c8bc45118dc2001422580611e4e116c83b8511209d2026404889a902f160420d40e592ae184c7c685b90b6e4354847806100ba432c40b84531b6a43647a390d500ba01846da90bf0b763d7486980e502d63d62072c0c700ba01847a8818d00be3d9c05d81a50e8e1d148d7919901ca38447c283590745205e22585b90b6e4354030805d102e3d2486b90d91e8e11347a24f4980ba420c86c8f48902f017c02e8f6900c2017486e8f9521aa112c84190bf0042005420d80790b7601740298f551ebe149c0c680c7102e195c7cc8297096217ec84b481780ba3dd41c290e71ede099c08c8816a1cf02ec00f825aa1bb018402e8f8f9f2a11347c750979c0e425c0078430a1b3005471f86d0a1af018402e8db5089a36c286ac0bd00c24bb2869c37f217d433602e8011063d432e26c8956a18f1a4c861d1ff2239420e01080150d121a1c20f4f8d8896018402e8f93089a3e3428886e1210514460108015093e144420d508380ba11b46de904fa09e170a78cc01d002a1a2c3448126802302f402e802122c60044224495b82b60bbc1b6495792ae115485e908f126a258c78c895b0c36430a78cc0bd210624bc2d68f18a17b423c49a90bd12c5255e847893512c642f44ab806100ba431c7c584592185431e22f90c292af423c49a896312ae42f62a7891892af423c49a8963217a10444ab861d2187423c49a89630c261524417892f023a3c8c43b89670d52226c44987f90ede447285ec44b216302f405a84e68c2742c402e80610c263d2a858c45500ba3d362298f4ca15f1ba43fb50ab8a4e20b284fc9570c5e257a84bc7ab23aa437c8ec80090259423e2d889350aa2152c2a28925107a44ac49e508d8b9e17aa844c67d0ce214e23bac07f0ee9421e14a922aa1071a947914ea58dc63a927f4c4551fd141ae3b783029fd30184309c45f1fd1183e30986710c1d419e2c287b4a0cb0184826504f82e61b42826c45f2093115483350098cb208f27fbc68f0da93fc637191029fdb0e2c8a74f5386f20e8a7a0c3d708f13cf600e8ebd02bd3cee05d83b507493cde3b782fe8fe302143f881049ddb0de47764f3586fe448a799c3550f313cc635183351dcd1fa616d87e89e5b3cb429f854b11d13cb64758541125d24d678989349e5320bc79288251e46152c4154f11817a01842d68f110b553c9641788250a8a20b2791c0611e4313d429c4f17817a1a842d649359e2e24d47908f2306aa3c64030900508aa02d40dd8fed01960184802805f1fe21ab496090090e1617dc37a86209e470d4449a4f21926a0d4478b8527126a3c7419f806100be412405d881d062a0e948384f1d86aa24d278cc06100ba3d4c2938f929e2f018429a893506aa20b249acf1300c214d402f90651fee4104293911f0d3e24d42fb906a9e2702f403085ad0b561a84788c4fd0a713c3605a837f03753c2e32b823c9e133c2482690490be6413a784cf09210217d48414f098bee17ec8434f07871e44ec781c3af1dfb1cc44094dc9870a3722776c57d02b6060a775c1d7056208e2773c05f1dcb0b9c1944edf8b9e184276dc193032a44d276bc2ef1dab) (ReplayFast.packedGroup 6 0x7cc2f6501f8a96153465b50058a96153466050038a9a14fc0a54feb83e617aa7f4c62f14a9239e00288e69f3b31347cac62f189d3e4e3178c9a9f23195c3064f8d80ea04fa7c5c54b0a9a14fc64e4f7f8a9614fc4fe4f7d8a8e286a7bcc0291eeb038c7b9c1f105053dc668a862f1a2d3dbe1c8924b1edb496c36b4f61964e18bc5944f4b800a23d431788ec9e8f152c2a68b109d5f15344dd4e9d841e3fc272fc5831d5d1fd606387f48783033c1e0442f833210ba72cc0e91e951d6622a87589cab1a2474e4e49835e2f5a722c29f264d380e0768e029b7f13c46df48b786f222da3b5c0cf0ed50536070814c8ec700ac3b1475f8cce1d7a715c57d1ec1386e2bc8f4692bb0e0c4ae405390fa014a2dec0330b7924de371897e8f9f0dec49b47538556386a30ac38f22750f362be8e2a857701ec35d807f1cb243cc72a807d1c9249bc72293151cbe19dc3378614841f1af400f80bb04c200748aa91a300ba0abc10780ed00c20f3401086bb017a123c22484a9219a017c15d82890ea611b42d7851d0326001c8f692030f9e0e9a792c2e91e493dae36e8e528667045c19942a38546426a7abcf571ece026a7b4cf591169368e2458489004e0fa46d1825e9ecf006400d8f6384b602fc2444f6182b615ca7aec15b1eb715c434090e89eb301ec03e8bd09eaf02dc05c825b004e12227aac4c7054e030230ac5fb0c2a0b627a7cd93129d3d1e0ad89569e870bbc1924f3d8d3e444a792c37506d53c7634083289e270f4c2164f0d8afe14522b4c0f90ad13aae02e80d10fe5255e27b857092331a0c3d188af8bae00a2309c3db0fd507360e691008b7303e42b6815e876b12fc2b585aa873f160c1c285a2862f0714110421384262464189c547122d084e2a68543125d081e2e38617038742bc3574011905e018429f854d105a20f47898534800b0044002845500ba114c7aa41818b1206220bfc5850a3104ae33586650a79021e0c680cf1c0d001600884550009014e0308535017a370c2d54005800a0044229852700a603f402f8087033e04ac0bf85bf0b763aac71088cd06aa24f42a789170a2a19cc340818107620e1c1968891071e25020c0c7970eca226c4a0417f889602f405a84e702fe24bc2a88355127905fe030853520ce162c85e412b80c220b429a858b0b760602043c52701fa112c030805d027e20b429a858b21aa06042dc887d0b42021c0108015210605fc0958f3d0835060641789350aa220f2095c0fd02a9021e22990dc80a701740088317000a01748328f4f01ce017c7b28da90dce0044225805302fe3d0c01981810922126424f8f7d09520f5c0958f5b010e1cbc10381931eae0594804408780f2017c02e8f650176014c00f91e90d6a070c0df8f6b1ec2096c1318273010e03247b84207a0ca01740028f4f0022039c293812c825700cc03c80e7031a16f406387130e1e46bc35c8739040e04aa0c0d0650022001407e844b017a02d402e8021002a139c20d887d030216ec0a18f7f0a4620b20c0c05d20ca3d3c008800501fa04f4855417f817a02d400a84a109ce38fc37081810da102760cd852d0259004604e8061209a0ed404e800500c2084c189844b073e420c1da8005013a0044030805d079a112c05e80b5002a255c2738e3f2181004600880cd01fa112c05e80b500c2017c0298f1d1e1a117c825907f051205fc381870523d222bc30990809e1b008400a8ec3893242b471bcdc30835184e0cd8e368023018400843c184da020a1cfc09d00c21d62109c61300c203f422580bd016a008400a82130eb2139c20d841d0b7e145433e8259845e17aa109c58900c201741e68659070a01841e0858900ba0f3405d805f003e196426c81651e1a0de419e8259073e117c825900720a2407c10990728c27112c03090830c2538ce22e8f14876b027403083b508be40b23d9c199210d0ed605d80610f6606340c5818f1fea3fac7fe8e33076a0d941d14e338f6606340308191200a38cc04e800500ba0f3485f8061019600b422580bd016a139c248900708ba400c03284a10e0a3e748f485bc8f673b0c22580bd016a1ecc2738491013a0014065802d00c2019438291e90b7a3c7622f8fd69d8702f405a844b0f66139c04e806112af12843ac47b3813a0014065802d12ae1ecc3a349578b6202743eec0cb03490276030805d000a3dec792809c838701f40e186b48b7b031c04243c38d520cb20a5ce2112790276225809d0a0e008400a806100ba142c7c5841b0922153c2a58f5101ce03f405d801f0b121f747a3803302960f0c7ac818703260de41c2812d04b21cbc7b691e9010a022c0648956829701740308f4701fa3d740c480c702950f0e02e80611b6a0f340b286d1078616f42c58e21105a06bc79645bd816a018402e8f930b7a06ec78e89628fbb112c01080150942106a04ec05d00c203f47b1809d1e8e1f747ac816f02c604fc41587b510591f7607e8f6300ba01847a880e7032604b439786b7233202747a380fd017a04140a8803b1f163b0c7c8855d1f261f7409f882b105a38462c387b48fbb01740308db5079a02f40bc81770da216f42d5409d80ba01847a880e7013a3d640c987dd1e950276019805d00c23d44073805f1ece00740af81050e4a1ca48cf871315a604b47c2809d06ce020c7088f6c9ec701846e189170a6a)))) (q (q (ReplayFast.packedGroup 6 0x471431791348fd30e3c3f45135a30e332c69091351a29457e158915e8f5b1be43d651b1835a06228c3ccf12392461a8d5d1cb1ab1461e8e291ab19e2157c8a39186a0ef174c83b5187a36215348c3455f99e2157c8df51cb8c6a33828d5d1ab19e2472636d8685237e3af635e8ebca35733c48e191aaa38b33c48e1c4d9237d4706027841ea37f12d424551ab99e2451c8d551bb8b123a928dcc63314bd46d631e86950da946ae8da91ab0a9a18bc8894ad78c662b5a8dbc631163146d62af91730a9a339a8d9c63119bd157e2af82c91d0d46c657786371af5451e86b9146a35b15345d551ab8c5e4622574c63315d133d6317863119e9469e33286690c1546962e582db0d361ba28d1c6331a5546866278a8b8c662a2a6cdc5ed0bd610546cd4abd957a43dc31b8d1e957b2af48cdc62f158112067b3826f075d023e1bc857b02ba12040ad8f5d0ae219f4340875b06da17a41528415011e096a8cbc67f0eb5465617786a70651464e2e281d70bd5463635086fa9eb719fc87e4cf199e23d6c8c651058d7a44128c6c4810af605740ad8f5d0ae21a041bc836d054a096c00c808f803e023c705510586f2056c8c6408f811e06148828186a31318cc57351138c662b6a532d11314ca18dc5a1515f833e0eca108c2d50421444e317863314c5441e348915e99e333c47ae4f6785b60bfa7b1c67522253d762be83791eb93ae61f48eb89b4718c43198ab494bb150c2a68d36890b077418141d18c6618c452e41cd9ec63d9c7ab81cd1b460de40ad8185017e121486d8571030e441c0e88673024e04dc0d69188a31b15c433586d0a3130ca41d250f78c5e18cc55e4cf19eb63d8c87b8ab3a31233c431b8635156533c6572863919e1462e577863919f54626318862f0c662aba8c3cd6b230718dc56e4f63804600947b150f79ece435c24490d521b52c7e5328639163d3d6e87b8f5aa2df0b6c8b74c378c6230da665c6310c5e332a8bfc2c904f545f6158827aa2f718c461e50eb859243aa8bccce71ad618d46754ce78c6218bc6735175a26235ea8b9c6310c5e33ca8b8c6310c5e30fa8b7c1d705fd459e86b848882bb14140ae8570a2cb12d4244515f8c2e1aba58ecb1d0c622d0a8abc635199d452e66586311a3d44c631a8cfaa2231a94305505b87c612f42444f5b86ee1af42be815b0ae23d6c335850507d2095c6c68ca509121b8405c90db0126061c82d8184a1ef0ddc2bd855f1eb943ae0f9827a9a77150c69d50d9800a23aa864c6870b45426e2c28499096a144c27c84f7091d329635e8ca4a11f424c289506586fa41927b9d0930a2614541ee811100512f462c28bd09ec328fc2a88a009dab04340144d2f8b2234ba6b0c3dd0a2534962c284131ac134462a885491a75343e00288f897a310442894985800a23da463c005118d23d600288f4927324e42c88984916f008c0128261017e123a3c2c14917a11986012801b024d157e45b866121a602641c290f3048211ac7b984d90f0a34947b090d90abe3b54687862f1f3a348c68a838b0d1e163c3f6925b0db1157e695855f1a213d8686c90eb219234a2692d0d91ec11e1645b866109b243cc3c28d2521b2153431790f69a4b436426c87850c5e43cc8758d251ad91e1684790f30f0a15342a185351a7539f62a68c648f0b3dcc73e838501323dcc3c2824108d644c48758c211ae60e2c84d91110fd944c68758d849cfb43ac63747858482302462f8d6505ba0e2c1ae8785226239f2847d0eb09b2423a058c0bf01613dce04c83850b120b3437184cd0506123c7b98025079606b470e913982be061a70cc6851c3144de27f80288cc322dc12a8660a26b154426b8c88a1ef13642a185351a6d43263178d209a4b14fc29a8d449a1f18bc6874661a1ee1334010848e8abf347c2c48f9d0abe136468b455f8b1e34946c9855f029219840c3818501fa067c18087730e424322692c7c50e3e1d94408889b0c2a185c5c991091a4944c60eb912585920a0a887c699071e1b5a885c6930d5d442610e860ea20b06ac093510381fa05240c3508fa11e2ca2880c0e1030943de266931a8387172c34881c2a1e344943f650ef8716226c88787eca1db44442b250eb8db6434c32d829b2631439e379914b11354376266848ea1a7130415390d2a1b3435413080bf091e435e1f583dd21f943560e981c70bd5434e1308027091d4136826880ea19b15342a78caca197449c36b50c188123a4a85ec5cb221142be3fc86aea15708cc11a82829a03163c2c88d00a14f151c2a88c82a13713b42af50978a021a0a847cb3f0a9a2d1a843c5011b4d420e88e8ddd07653dd633286d09ee73dd41c282a51ee53dd600f80bb04c13dce13080c1038e0b2e1658282916f12042418f73116d3b563178bf4916f22dc04c83850af61aec0c381850ae203d433590a71b1a1b8476a8f7520b704540dd4ed5870a3b5482d4f738906120445b8099070a056476a826120b60a6c7b94f7997a244949344ed5803e071c1678282916f02641c2857b0d7609540ad8257116e06142b880f50cd619cc34090a71ef2363476a86e11c1606ec02f83a5026e0ca283fc5cb0c7a18b283cc38b182d41de0e385e8a0cb0b1c141505b84c2414605d80289b1b0df46c6504f882a07fc2f4504d8eca226a7bcc0b501223de2825c38b241d21be002886ea067) (q (ReplayFast.packedGroup 6 0x2a2654484911e8d392e2a08a2a9513124447b8a8924390e9679883a49713151450d4a898a9618c49044629883642a42f443a5805248bc05d83a51e49080608f820106190d1e36f83472189073647b837905f6023c54486df24362e240ad857d039a392c87a924d0032008c31481269c9715f40ad83790d0219d417b85751c9612fc1a984890036049c0694b89971223dc17d808f15121b7c90d92531ec6054c31c921d0a7e2b327b1c631171323dc17d808f1512494c36f921b1712333c0a992588c530d4c3144b898dbe486c1bc8f63029211dc19d8ab7214e48745c486331cb613b434c82db217a2ac292ec049030d496629f8cda9513023c1bc86bd151230362be885c9513023c23b86bd06f2023c42e858924b2494c47b9143156e429c90e8b890c6218cc2c784ed05b61a645448ab1181a185292cd25324b2023a49cc9391269496647b83790d7a21742c49143156e429c90e9205171213b42c782db0d321854406876f0fde464c7b34979a1d225e41b652578d2a326292ac6730ae93d8e7b190d4a4a73d1c047925186f21af4913c58910b941de25f84888ae743a41b682a520ed07360ad857d039a15ca2ffc7ff0e3a17fa888c5cf22210bd686a919705ea0bdc207408f811e489c6d14217842e1842922c33d0651489e04792270a9a3d1a915c5cf0bd1444621d9110a44f23dc90e4b89971218e43188a7097132e243198a68a43b487431c8631158148766678633154d2c7e0e88b1e81a7060c0c380d3013541de83b825b23fb0064013841aa16b010c11c4df78d0e173c6fb50a7a43a18c43198aaa9cb713b472d4f47a44e47f270dc1f90bd932462e985d124892ebe20185e8965715342a789fe811f16243438ea5011d2b5e2c4801b012a105486e47759a361544648475b975e152c5bf455f95ae358a1b7c15702b6174c2e890db24aa4912047c08f06f21a1c2af8403082a1dd41b78e1b0bd61d6c3408b2b0b120de42508185216a42e270dc67f0ba643d25a0d0a718952cae1bc83cd09fa2cac33a86a912f243a2595c6bd0d063c4491b436f86f20db41b782f5245d1dd6047855f082a1024201815b02ae2cac3ba81e711ea49123bacd9b0eea17aa595c5ab017a386c86d4b119e8e2c445a0854b16553d1e9158f470aa22c1a915cb0b0a9e2c92853c55118512e3e5c7854f16f1296e5228a070a9628922afc379232e23dc0ad90b302ae162434386bd0abe129404a90fd0bda19f433f86710eea2c0a047ca5b11ee023c715c4b90b59023e0478e2a9a3312fc2d648f591ea0014319884a904b00144124caf80ba051252dca5b11ee10245dcccaf1f16429c5dc4caf9a3248ac657522fa4a2491268ccd031a321524643522b8a86153c64a4f298882183a70dc1e71b3532be65785411a79296e26b85a914b52ee66848545191d2cd634786930d222ee252dc8f70b120de42af84a5012a43f42f6867f0ce2174c2e8875b248a05a40b1805d027e3ca247bc6bd06f2161c42e922b082e102c202858706f2296c1748123061a07b4922800511d623dc3da854711d1296e70d922b0816104459a912b24a648bc52d8551137548be9178b20966b386c915840b08222cd492950d5a1ea43548744a5b8c72296a59ad2570aa2151459a525796222cee2a38b08966f26ac2a289b0965b2cb459d858d166d2cb62c8858f165949562d58774a4a72c6c3188b3ea4a302ec12d524f9366151c4d8524d86f243d40c18187003206c404d5249a46e0db2923c5470aa227f2922c379246e00a40ab90f4a48727fc2a48a2aa46f0bd417b8028a467060c0c380d30375437686e84a49eb70a6c12d4865820a21940d24e1b8b0e3d6c27b8e1b02b615d425f8513082248c61ee8488956f48c43188633156d48c6578863919f93d6e7ad858706f21af49158411081648c442e8da2a463462c318922f8a8e154463b912b13f1462e2a891fb225628126d1cda3231548462c39210a36304648d8522d8d4e08742e7860ca457161c603521d95aa18e46704f039e061b5a90bc5d30b9e3b2a8cbd0fd232e17b27add21d1eb6485c913c6330c622ab2912c6110c1a13142204f5b85f6135c86c8f5aa42f0bec4af8add242e3d6e2088f5b0b0e0de434386bd0822129404a90fd0bda19f4338875b02ae2c0a90ed21d244312fc2d5521d85f6358290dc6871d794866887838f1e053d761378f66839b15f47ae808f0399485e31c8ceaa39f0f742464d619ac2473c8df52158c6a2e22909ccdb0c6a350a6b0c55f239e3582908c1190a35482e31a8d6aa41318e45505205988618e454951fd99d618e456e51fb8a8e154464d51f78c6e2a4a8edc6bd23b534be2c78d2e9ac3161425a848f07d235828fac38f15ed47ce14e865aa3db08ac30751eb8d4e175c34151e78b2a163c69e50f5a1d243d41b651e58d1216147524f3b82323cea8f1d12b192d47762c28411180d476e1778e54a3af165469b51d38a9234da8e8c04d0839473e70d855ea39b174c0f385eaa38b13dc2bc8512a30f1a943414b878c622e1a89ac63119ad43de2bc84f719e3013c02585188abf33c48a3855e8f8b163c3e2880f1b2636ce8a781491b65157e8c390f71a3e157c31b8ac0a1ef33c48a390f7238a44d436d86850b1232928e4c35105a608da83bd07704b543de8c390f6a38b33c48df46fd8dfa1aba89accf1228e) (ReplayFast.packedGroup 6 0x1fb296ac6390c66310a84bc6a5212d451e3648188a1af451c86b907725a7236494592d1896a459a967c38b06bd4a260ac9288a59b0a6c12e4f29a49a3ca2965d27b0da14b269408ec70cb54b1e02790fca5870ba418452bf84923de293dd27b03092fce1ee802897a72f4c5ec854f17e52f4e2a68bd2a57b039c09652bb854a098295cc62b049d458e8b18006971f2e3c2a88b748ee31dc417f52b789b23752959c11702854ac61568650a55f130c221496d8d3225b25decc2507122ef2956c53517714aae1c583b0a553436c2734b798afa14140ac8b79254f41dc2ba4b798afa4a2c2b8848902b2436a3cfcf670f3e25b25bacb7516f215345bf5281a502196a878c24921e1491e660863118fd2dce3538aa30d052d7e5af8b72969b0e2c5a65243a48e490a5e9c55117a54a9605b83a2a5471aa484b4f7f8bd619fc2e885d3061a2b7e0878028952f2a6c2a68a9695870bac176802895470bc47bf40638092018a2a5caa315be152c56152a189fa4a2a94fd26d14b54a0625d84e6a2a71aa420d83db0a653dfe17980289d2312e42734e8d8cb634ce8a980069a5b27ec2a689fe979f161c27b857502d2370a5b9cbcf07222dca680c5911a6528de6808a369a1b0e8c1924c1d87161b6492d836092a73a4418682eb005122ce610863d183922ae4b389530b1a2502454c8a9116614fc4554929925214fc4a049f5a50227d2681c929131215344b34c678b0e3a322d1c5830b451dd66868d030ee930ce3548328972b045c1874b5387160e3c5a9475b8eb62e525a8c54d16a12d065a08c3318a2152c6334b419682153c2a68c2c9a1b3314696854b1ae9340e2a7854d19612f0e1c5835c93cb0e244f24a379a0616546864939927228dc2ca8a2a839b3dfc0e64a35947a163451a4b6797860e445b34b5f871e0e2c5af529d8e9a203a70cc5831c3103ce07980f50d054a6605c81baa52f06ac06052958b121292948c15f02a94a2e2be856ea1e349a41c590f09ccb399444d52898a0a15c2826d04d1fed4a1e1cc80c0a50b289c504854114694a0e4f489e70a8227aa940c9e90a8627aa93cc5430c62282a93ac01500420174030842108d149c65118543146149469288a22a45f48bc512526f89b2023a936c9970a9e264a930ca230a9e281250dc54f143549664cb854313312ae655c854f0a862a6255ccab90a922a5a929d2530a9e150c64d5253991a15246834c2998521524624525194621504502524d8d4a1832917ca070a8228ca90dc3db08892e962698ba4a41308f47178236a33708cc09f51978686218a566c3f71599460e407910ea23316841e64b439dfa1b5a566c3f518fd136e04783790b061af470c44cb89b6132c0604a298b0e1452047cacd011e2d0c5668a29011e44646bd854d0a8e347c6a1912b149544862a38a2ca2334464566808f224244ac319899ea243460c566808f0c66448288cd183159a023c3199118a313151c6825183811e2b345149188a22718d45554b198c6a2c626d9c6e3058a0f3a648c6a50d0622be2ea88ae842f175c10b4b2d8a8634fa566cb2d1922151c2a6862f0c6e2b344d1912b158124663528918965326e48958b288ac313b43fc87f70f8642546d98560a1eb1a242c38ea4a1ab0cdc85ec6e324c1429e1bc815b12f13e2e0f281f500513246514808f192237727b1c2db0d321d42798c34f10c5398e35492449c9713fc2ea91868ff7163c72d87fb2275389e3198c689bbb2b9c3198d7a9a331cec32d4aef8c6e2bba648c63714522bbe3178aee983718dc8cd4b898a8628aa391c6990d3a34fa286c7230a192d0e8898d6a965b18bc8c14ae98d2e13c42ca8e270db1060604a818094c7298c3198b4295af2ba46be4a898292060a514c08f24a22aca4c0c58712f9257e1aa911e92bb18548938f669273163c2c88a28924334642ba48fd9bba0c0247bc40724211b7e25f85a688e3161c0ad8e62874b0f9c01a41ed8a6e14e426185aa839b2e244fd408f8d7a0de40e6857d03da023a17ace4b13fd07b60e6815b06f20ba486a408f90ba023a0e6c3a509ae3d1c1d284d7039a1ab404783a511ee07b417a854d124107b647b8379039a1ab404782e904020e9417a90d5003e00840a4922f1e4a0e1c85381ed0a9a24a20f6c58f0a9a453c47e880d08e21f0c6c941d1869225720e6c3a5039a07440f68b3f12be0bd20f6c1d1074a073436f840924362b5c0f68981011d1b7e0e88da3074a23dc0e686db02a624e417a8b290a7e2cca0f6c6df03d90dbe1a2895c83a30e9426b81d083db0de48cb90fd0bda055c2e8836f192207b4596893483a3368c0e681d106f20ba460d42f586f20ba41008c9105ea43f454485ea997b12fc2454c1b8696306a544c157251115ce27f8682874b2a241d28573011e3cc44af8cbc9e632a241d28573011e32f4319885495132a241d28573011e23dc4738cbc95130e942b9808f151215344c0c98119792a261d28a88997b0de417490d502ae080464890fd0bd6100c8544a898a9a18cc2a58aa28ae715cc7a346298d6e1e9a2b9c8f7243a0e9480290a706f223dc1d2808f05d208042b9815702921af455b858f1cb61c7c40891b50a962a243148f8a9513153465e46298b9e1a1c35288750d0613fc31443a586f21af49138a8883db07b41d290a895133d1c47b921d1512152c54a863318f9))) (q (ReplayFast.packedGroup 6 0x6cc8e683b30dc2196c269851121fa19f42e885190ca204448284511876606cc37084d30cb602d40ea91cd080a194405d8c668767473434380b50b0e06cc47a92c90d7e075484983b30bda43f428c867f0ce2044458143b3816a23d428841d5882e386a0d9c0b50b0e06cc749908d0b9e101420b81e70446075491286730a2a044486d86571e51075632b924c83674c1c96681b30766174c0f3821505e207521d9c2d5260e0b4c16181b30fca390c05a858707661b8420b84050d0e26fc088850f21b63b2c8b38b9d02e605ac2e1857522a616ba5cec5a324f60ef61de8006937f4c1c16982c303661f941d980b51e1a19cc33e86810bd6088c1178d0c8fcb17b487e8223045e4bea1d9c1b3260e4b3416a80b509ce105c20280bd15460ecc05e8511880a105c63343b38ba6079c10a81d4836702d42c38c070fca08c411786e70d0e2e742d181f9016a161c37081e703ae0b4c20281b3022205cc2e1858b0766343c01443b3805221bc463800512ba222a0d9c0b5080a1f94118822f0dce1a1c5ce85a305aa07e404d86e103ce075c16182d305623c346e184fb0a22067c86d81b307661e543b7802910de00147b3888a8367231c0d9451182aa14444df4b9d8fca079c0fc82d5016a161c5ce90fd0cfa174428c811125512e763f281d705a643640f381f9016a101463347e585860b5416980b50bda17ac20b867d0ba608842d0835700ee08ea2d0c587183d02d634388d9016a386c74985ed21fa19fc33885d10b421f945ce86e10cb6134c32892b124cd29e696c8a78973b02d459ace9321fa174455cca6d21122ee23f2c6770fca29b4338867f03ae4ab4370865b1d8e134c32880bb05562c0c55b81af0212466c0a04ab786ae48223f2c37f0dc6168c96445a1816a43f4338867f0bda4c1c16982c3044608bc68685a105a60ac405a90fd0ba219dc2f681d71d261a1c98585830dc2168c3f280fd02e6170c536858b211249449179283250a2cd4783929124f218f45ce47e5816a43f498388d91c363a4c2f681d70ba20ac4169930b0dc2168416a809b058619c43f28ab724a248bc319926c956f29b42dd85328fcb160c15881550b8626fc0a48a6d0b1621bc4638985000a222c8448f07156d168605a85ed045e088c16182d321fa19c433f93071a1a02d42f6822f04620b4c15881d7261607160d78144816b43e405a86e121a2196c26981c50fca194495882190b42013455c81268b4302d4343930721a2435c37084d30cb607143f292b1000e168c1bf8651043242dc03190f911b22ae42cb823903ae16842dd8da724a248bc941928524da49e43038b2321e22fba303c54f13f916862c181550b86057c2d0860695730cf41914ab7a4a62ae434692bf17f51a362a78543193d181e6d192530c662ae20e2c0b50dc2434403184d30cb64c1c86b90f911b21a1c34691e70b2e1aac1d08357000e08f411f81c50556179c17c86510c0e1a0a355c37f036a2d52346c0b50dc2434403184e509a6196c31d93070b0643e446c868725de06bc36185c30b161aac07e804d0836009c2e882f90bd61a0c0eb868d156e4a4636a880d0ede0c0c58f46ab835e1b842c185c30d0e4bbc361929121f205540af80c10b42193c35552d38b16170a355c6ab028204fc119806f0bd619fc54250d1a522434405a5291802a008420d50d185861b844df84d3036526fe2c182530b8524660d78ba70b8522161c589be816b43e498388d9016a22143f2891925921b2486880b900c642dc3c8818502be4b4c71591538d5214e2868c885123202d446c8e4322a61f9496486c90d7e1a1c98485eb0cfe19c45428043009a08fc0c4833d25ed2466442930705aa390c48c47e5a11a173c10e931103f21f9248cc2d511b2454c16182d505a643e446c86870bd619dc33f8671150a00540268919067a2ee41d1890a9233030448c9290910b02d434390d1261222140eb81f908360f6c956cb1116821dd45c7895d0b164ab2442c687261242342f586770cfe19c42e98a8525920124021804d0d9208fc11c818906ae08840d58884a6130dfc37192810362035c96550d185620b4c98682d3056217ac5dc8b410eea2e3c783858b21a12466748928b096a139a05ac8d90d8e1b0448c930925024b2405a908d0b9e37dc10e931103f20f6c551515383f23a448a953118d4e18428a9d15317714c2616a89191d2223643f38da71771246698386c10d8e43e446c868726124a0496480b5211a07e40f382f912322ee2986c1d726172c445a087750fd22e3a984c2d51d221f9c95653078d0e4c1696f808ea1b321bc463800511f2222c86c8f2d871e257416d85b30ee12e3e5c7875a91cf3cb4473530389ee13ec0af53018ba607ac2f552ffa3de4be430652fd81ea061a97dc67f0ce2343297cc64f04c138760c4818501e2387297bd2990f214a4694c9290a3cf01340934d5585e6057a680d1e71a0235525decbbd18e54bce93d85a2a5e3098405b8884a5df1b840d792caa5db174c2f552498052055c92445738d5215ca975c10901f54ba608c81af0b8605542b48514a5cf193c30550cb8716432c93452e391ce00142a688ea82cb168497181650b8530a661492e58a86153c61552e38b42159a970d1bf000d4b7e35e83790b454b7608c8dc2a5b709941d752d98c7218cc5f44a79950618c453c52d784ca) (q (ReplayFast.packedGroup 6 0x225622d849311b522362d981910fb921e60168e0890ef23b43ca48718af2255a425c37f103b1a2489140bd83ae08ea008c0e500ba02f40088143103a20f44488934903b01740a1814b8a8e20b2008c01101ca0014030805d0a8e084c47488d308d10046072814b0022164429f8935107a24944c29211080e2072008c0bd127a24d444a8dc3122e0d54008414b9082052c1aa89888297206c4a040bd829602f408c8840829702f449480e4817b03940a580bd0b2224d485040bd803a00540a5812701ca008448b80bd0a9a257c43c40bd81ca02f42d689352005052e0a581191059052e0a58895103624d408c883c9037151c072414b8296206c27b91c501ca151c49a89850efe2076205884b1221206e49a84f7103a24f20a5c0e50b2213dc8e28005111a1dfc455402181ca19cc0a589350d4200842d088908043052c3508935112a19cc78b857d0ae205246d780e50d4621dc2d980210d5a23bc49488a924961e0c3ca92aa829703940a5854d004219cc40e881b119220868958820903b03942a382130b4220b240dc0e5029615343548e210b16227440e88bf10e6206c4389210903b223c895881c917f017c02e88f8913b340c89588408297008433a867301ca02f402e88ef10fe240c0cf85b3107a23fc09f8989029624f407e85ab0d52429c44e88bf0c2a241689386f29207008447786750ce602f44c488ff029624f42c585ab0d52429c44e88bf0c2a3bf495548ffa142168441e48f99e0e3bac4ae48ef81ca237c49a86a111c222862c888cc841f056c1bc836c80430084450820e91db1e0c47548a181ca151c00288e90ce6018402e82130efe23fc234800511d2102c45048eb85ba0d7a469c4071157102c47f88a18c6a24c2107c021041e25ec850893c912b039445585910b1e24b2448c8410b2220b2446c8e90b2223e2107c665041e1b8c79a48799312164449e487791221644450402190ee008435080bd130a201471089110b564714205884b8c6a25ca010c8770d4a02f4002802111de201471089090b564714205863512d50086339887710f2008442588598b0a144a425c87710f22164858402190b21a84332884b004200540a6841c9097001410784110b0a23b431b8d8d1095216635480bd100a388402985ab01fa4714205888d05b62164482914d220d21662bc8665041e18d431c8d8d10b122364468635112921e605e8e210b564714438c86f100a102c438863510f121de072887700ba23ac481814511a5240e1a788d291d706b4469c54d105521de3508877107a0174449c1ad027d21de02e801d002a049c0d6834f02892156001812c905f163c2b043058d52258a072c3051126039449786a900c2017c29c868118660cf4417430581ca24bc02f805d000a23ac481885509ae08e473c88d312ce21dc0fb830500a649d24b3c1d701ca24bc710858b12ba259a73cc34f105d240e02f805d047a21561648855000a23ac26b86391205258e1988ee681cb427c28e80e512c6018402e800511d639e4109519780be19fc3388328a1b70b7437450d980ba435e08c81429feb15e436840e59fea24d42c58e2101c93fd649a858b00c23fd429a8523125d3fd6417835500c23fd2868c2e107120c62866c6e3059a196a850c51d0426249429f8962878300cc1e0505181324a525cac38317293cee1bd919684030e0c1004e498dba3922794c57d25113b6e1ba92c29d97062c76d4e6b831a4af26e9c03f00ed252e1c0894a9a1f086c3064d0da1fa47342074c7187021b4260fc04d08352fee070924097df0ab407080c0973b31c43574b8f85424c9a47ec8fd25552d862e78e6a966b01d40a148e7a19a32342a88d16864f163c89d42cb811a0b2a0a6c687029a0e0c0fb85eb0cfa19dc33f86710ba2168c100830d021e048c90b853911ce3dfa0a6c0b5029a05661c2809903e644920a6c0b509b202d420a8589239a023c0a68159082214442f690fd03ae19f433f86710a32044401480bb07460c9c86c415982b22cd2581c5d1157329b48444159816a100c0ac85cf15712ade29c92af0a6d26fe5888b410eea25745c741598bd6075c0ac80b5011e05344df4327864e08941964a8595464a8a4dfcb1116821dd452d929f24c243c45e94159816a16240ac84111e75056647a80b5082a47344df90fd0cfa19fc2e88159137e2adc87e49bf816a10548e68403150a19f433f89bf02b300a4084815901f52ade338867d03da2ee2542c0b5082a473420180290bd605343438ab7150a14140ac849916c12a165dc81d716060424542850103d92c0e28086c301ee4a8c34184cd21ca4ab255bc0b5082a47342018029021216244df850502b22d846e98186937f26fc5dc4a858ce619d407d49bf816a10548e684030052140426685ab2171105620a8e1a829b1624343837f0dc6362485086d121fa128424c927b029a001a05ad1cd0d0e02d41c281f3059217b42f582830cee19fc33885d1009202342d18a852552007463347e58d4e087491245d381a2026a288c5d1080a43f21d9c37f036a218a0d9c5ed0bd6174420d40b5a39a1a1c98380b50366161c0ea83b31d26173c20285110dc2139495b92e90ba6319c02f806126222ada2e9c37f036a4bca288c3b3211a075c05a8e93080a173c0ea858703664734343930918ce017c030931121b10ece05a81d50b0e) (ReplayFast.packedGroup 6 0x19945efc66b0a712dfe6a586c51b6236d425b90b7018229663278a518586196a4a0c6870d1201cc6d884dd0831245e27280fd0d0e1a2426984d9083236c446dcd4b0d9a1b140d78b550182174c16181410cb608cc94a471981fa1a1c3428689191e32dc2858a0711261c6426c863518fd224e36586cd035639ba38cc6650cd61c643c9c4b911b51c6634286891a961b1438c80c105863a4432d82a719823a1c319854a8e33352c332866d0d9a1b1434286890cd614cc6d58b7f01820b0c32d864f054e0ab43ba90b706d63c141c88bde8dab187450f469b8d0a1a2c4dd40ff9a1e03fc38c83ad0d3619b436686c50586196c31d82a7055a0dac3c9858b0d0e1a14344868b144a26ec5288a4d14b2278c28485c70d2a1b5416e8e508f27199433585368e33138c23ecd4b08f91a6e343869b09be15343318617147d1a6e34386891442185c50f46638a9a290223ec4d101810eb6332866b08f903fe68786690cca452407f843b25cd03fe343868501fe0eb46bb84d70c6a33e21d6c6870d0a1a2426f84d70eae0eb431a8ccc875b153431a8ce881ff03f46878b35229201d42258685122e1c6407f84d70c6a2e2a07fc44b00ea452438c86850d1603fc26b8635164103fe07e807511261a6c2259149166a1c642e3866d0d9a1a1434482db0f2603fc6ce85f51b8a0a9c156866306d636b43b686e90a1231441c48bf881ff03f403a8893089600b403587090de2155c28480ff07591e4e36282ab23e50eb62258075229203f468787190b8e0eb416d869b089601d48a480fd1a1e2cd438c85c70cca19ac37487ef0eda1de43c989410e5e437c29c86b70e121f6403584611b611e4e10285f5062a1e4a331c6850d16198a3c9c6850d1638f4331c2a122de49e21d6c2db0d36199433586630a6e04fc2c5819f05b61a6c34282050dd21fbc1d6880d227631ca1d6c76d0f263d9c77583ac8e33343c34386850d121a2c6908b4502021c6259ac33d16691c66343866d0d9a1b14342862305861c6432d870d054e0ab4155806b07860dac6bf8dad17660e4460b49178cca19ac30b92a9122e14e2954c6870d12135c8a549178d0e19b436686c50a16153426f82c308c2196c77982a7055a0cf4782836b122e35ba8a4cd0f22924a8e332866b086e12e429951499a1e45246a5c6650cd6018429c4d0f8d0a343c5198d4b0d0a1a1c6a284d70c6a337294fc2c3043208f26a5c685127a1a1c6a286cb0cd219943628689177232740d786190b86352c5d3821b0c9e1832687c6870d0a1a2494f854f1a1e2ee464b84d90c6a31da687d29f0a9a4a8c68784df1455343e0d786870cd2199469b80e50c2e06ac69c84d12522343c06052a38a9a03f426f8f8d17114a7e34386891a0a187464186890d0e341426b8635198d4a56153827aa523193c5fd4a358c9e196a49cc939146a291a7fcd0431ff20c548305289868642f28bec38921220ebc120917ca2471a241c29122a50b095c1b847e180321f82941c1fd21192a165428028971f131c5c75279846e08e403a83569ea3015402b805b1ea149d627a91529feb1a2435d8ff49fef163c7fb486581ce063443246cf8d9e09fa847c587211d174e01e85d2a4cf011c6ea5259a2c60f74003523189ea36aa90bc87d0afe479e0268512a3370e44170835ca2eb1d9c15c514d893601146ea4949866225228a2c2a717f542c62938e6aa14f0a9c1304447896e111a84fc337043a08da801c5850a353a1677e8e84834f069c37787689f4b00ac0414f3581da04b278bc4a90e713b9e07681509dab0dfc0c24e798afe170a704c4610c2536be01580669b1b12d49184ab185c20d7a557c07d00f63e92556c5e71cb92aa6013802505f21e8a01fc03f024d1d5e6b48d1d0a9a35da30fc4bd07c600d21c9c5f507261d5c38c861e954f0f7483b47ad8f5a191a4c4c05700b20c72484c37d058e09ea279d1af0d7213cc95e484d819a1ea403343e18b0e146a0d4c04f0352080a0eac1ad06fe3cc205ac0b51552363455a8547155a152426f8a94816b363455a80b50ce21a9455886170c362abc54a8daf21f902d60ea83e11b1a2ad454a861d016a2aba0eacd8d156a38245588617155e137c55681d51a62153455341d5932a24242198d8d156a38245588617155e47344268989154e075476a49899b1a262455a49099b1a2ad47048ab10c2e2abc8e6884d132a01d42348909081d38267048ab29cbb013c1014e099b1a2ad47498daf881626245534d8d8f320d544ca4d0385860b5411480c112e7193430643e187c22ad436d83e1156a0d2c86243e1909a25cc5588617155e07dc2f5867f132a0d241f04c0d958600a4085830896c3183c232823c86eb0dd418649898a9a137c556497396c22aca4b5c5d5087a18424b3c11d0a2d0f860fb91cd217617ac18583e1009a042c0144963824637b24abc6910c7a1b524a0c319063a066409649319ca21b62497c6bb181924b64ce854d132d24a692c89a4922f303c1c88baa92070dec481491185a61b8c846865b0bda12ec3288ec7055608dc11c834f0086119c03b49098a0214e2197c32f2289240e197894891ff0df416686e307951e7e34c879e91f31a6472e913a91df45cc8ba48ed96ba236e25b853291a7095404748bf80aa4bd2455c19b0a4a4af2454c4af1da5041e39786b7020d227625483d70851)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe140c15109887644228a4c62f1ac93df61988ac68bab175421e860a971310ec76f4a45870207bc4a44a3383f60dd2510c4b522b9198e3318a20944b2e245228a250a7e28ca6aac2ef1aa92e267be8b8914393df62a68f7c9423282c508854d14312056372837f102936de27a8bd0821f0e04176810f1b6d31c63458c70a28f101c80150798816300c28b4d9f8ce2367a630c38318c1407e18d852522753fa63178c10924324842b842498492466a79bd0c102993cbe31b8ae09e4f00a48498eb78802145a4ebc587012a104c252481d86f21af440e49d583e64232442c88513aa0e3c1c889d69d5f0dfc1e54e858d8e451a6eac49b1baa006c8b24e43893a390a1bac2e906e939be2ad90f29893151c2a68c489ca30f6c2204d8d81c63632106c3150419363615092409a5b032c0334c6d85264ae260cce4104c1182630484c5006917be1f385ee97eb0f8c2f74651801a0832260c2a7098219425e5c4991b192f262b590f2834f02a41d5818f034d296e52d8b2b9a5a2cac2a88a1c977b2ef44cf863914252ef631b8bb58c6a2652303c2c90c0d2dbe631854d18992db683c8c6a96cf31341c58bf496bf2ed46368389183127964f28b6f07222f2a4f2c38f07162d624eac88513ca27da442c88513a92d5e5af8bbc96a32d9c1c58b57071e2d425b3cb670a9a2db41c88bc8956b18d455a492d925a26923cdc0cf0f3510ae1e9842a8263063429381309c7b013c2104dcf9b9e17d42fb8f2e9b9f3adc2f98ea898e7012463949c1801e10a2442c8851381352e06b84a31d212d5e1c5838f16ad316e06e8dd29803178c6444b4d871e2d325d1cc0117460e2462d4d198c722a92687c69724ad340e7c5830a999b373c20c4c7f804e107a5fdc21d04792fe6205897c96ff3a1430a4b758592196a47ec2dd11f92d0e11c908d044128ae2bb857492330df45db4917843a184433f832485f3009c01282f891b707bc5ca48938b0a104479383628907100424184a48e331af435d8c088c0f0e040f7827a8bcb0e2c5a192aa875b0364717436d8fa63cdc32f85e4825f039c09742fd8d2647fc7b342138bca197c17f4207a31e1eea037c36d00de084c17e88930a9a181c2a6854f0a12142c3438689040e236c1d687191a59236e2a7866309be280a103c687040e28fc34384df1401181e51584df0c0d16762ce889c91271a143438fe914991c6626c84191e3d1a6e31a8a1885fb1a6c34586851d5e153c17e89aa86db1c6410986870d0a1a2450f8a250aa227ec26b836c8e331a2438c821314391c6610984df0d0a1a245128687143e1a3631792608b4b0ab45fd43c3836a170a17ec4df1365081e2e386910d5e081c3fc82fd0fa617921b6c635141508660cc92bc84271b3410981b909be08620dcc1b91e61086610986cb0d8a1c6410c8213078603f42d281af09b2236c09f421991260864109866d0d9a0db436586c5035e056c2e184d30b5d086610986cb0d8a1a1410c868d127a2462346c68d1126245c19e806f1dfd245e3448c2900de2d4c7874219912601bc34482c30432250431d89170d1a2dd46148b5315912dd634386850c5e35124a0c6c50cb51a3634286891aa21a3468549178d0a1a249298d4e8433199433682191dc5224e44980051a9623a2449c3c311261fcc3628d189127084c36586c50e3306bc2e1421380de084c38c47938d262e7238cc6890d0a2ee41e186cd11263cc473a8b410e32352c3c980c08e331b141618ee90cb60eac38c4893912623b66a586650cd623b4060421380de0f0c26888930d0a1a24060847d042624f2449c6c50586196c15382ab055a3b447598f0f085e38ea38cc2ad1e1d1b5634586850d122c44343854b03ba110e690901f1ad90fb62a78718878703f444941019952407c64440ff8c5e239a037c0fd1a1e03fc08086d5112601bc48b8d4b0d0e19b436686c50d0a1a243c984e71282126c25083ed088610f406082c30cb60a9c15582ad0eea0f0c1b58b7517a60e44782850b1912185c64544438f26110a1f6c6690cd60fb422147938cca19ac3c9494192821994335844314b30f6c29c494189ce1b2c25289410906110e6a586650d8a19ac06082c30cb6193c221853892831b2c27384a50cca19ac4a083e314a342cc29949418d96437248bc6870d12153c30e87198aa2345236ac1011a1e03fc38c84590da91c660808d0f01fe01bc6a586cb0d0e1b1434486d50a16322430b8c8b0e32170c52c8ba68e33139426986c512811b5634386650d1219ac26c84191de61b542dd85368dab0cf41a780fd0d8a39b409f8e31046a39ac32d8edd0e6a1f048d4876b1e09040668780ff00de1a2436a8d2d1a1e03fc03786d50d12040428589fa8203343c07f806f0d121a1c26c84191de61b546a580fd0d1626ac50089fb0c2e040450187191b6201ac381919f122e39b47358e30922f352c33486650d8a4a44681865a8e331b2c33486cd1d9a08b40c4929124991b5634386890a9e1b52037cd4b0d0e1b1434286890e32114c22f845900de296c26984e509b2106478a8db100ee3b3400d8a6d122e25069488a510181245e07e86cd16a901be48b894100dd1d6e02187b080df352c07e86650d8a1a14344866b16fe01bc5fc8c7318fe14dc0a08e31067a08b411a875b1d4e196c18a87f31e0931fe09d8ef298e71a1c34487b097f3) (ReplayFast.packedGroup 6 0x231a445c05d1116231e0a28824911720940cf8005111622444c2805d0286231c466c1af25c5231e07e882100be017408e886f247a420a448c6671cc2039449a8891118e232602e92b2918f199c73080109143153426f80e48bff171c2ff482191c2231c07288a11042237a450c0e5231a228449a48219042153446448218a8e208446648c789be231a4b3c04d24b906de08e8345036e1f3e02e8142836f04743e786810a2a161436383451e1a0dec9958967036d303665a8633153906de1698f31036e4a024b3d207181a0ff44b3532b85d61f3a57ac2e105ba2bd2603c40b221a1b1c60353298db637328c9c2dd0ede49a48c987eea64f0e1413d5325a3de09ea991c6e30cb54c866ad858f1ad93eb603c807f1f594c7e6b68d450a7e348298ec37706d52a1684985188ae715cc54250718a4a149c838531b8a1600ec1fd53158d764c524b3d09312cd4c5634185058a0a4c5298cc1af0b06457298ac50300514c4e2928f3480030a24066800110991ea606687a916b5475e8eb8d6ea61b163c2c68c9e908f1a244234a9b8a9e153454d530b89fa14da984d0e11e694bfe01680cb00c9281e9218a069f7f01f403c8fbea5f70edc999889ca5cf4b9c980840e9bdb0cc46f64f8b8d0213e427d8f8b18c13ff629185251ff94bde33a867f0c192f4604c90dc956b2ad4679863915cd2ad631b8ab495df2bbc6ee40b58c6e18d405a436397a219f41b14877829221da97ac6950b1e1b626d9cdb307614bc612083608f030e243c08ab0a46313d4289927525e248c2979c07502894bc61ed92aea5df13d43da927502360f6c2894be1969a2f828fcc38b23f121de43b83b0a3f30ec48fc889aa5cf4b9c87e52e98c5e26e2973cd5f03fe17b2967c1e303e200a2966c4f511e14b260cf92d2a5873fb492d8c1895630e245584be797c615345f352bf947e18bc5214e53867e394a95cc62f19f91f461c482e10fa21852116c22d06590a4614a829120693c8e0108f22920b24147f6504b83ae412a5afc28703c127964f28b5ea30300847884c19871623aa1aec6750cda19ec3408c18851f2ac41ae8f3523020a3a95bc67f0cea19ec3408e4125fd4ab61c88af6a5530e4489d522999523fd63178cac9e8334046b3411b821a046c0144d4b831648a2106c2950419120e2bc848296f3008c5bc42cb86fe0b2a0b2c58302c90ede2548f4086cb0edc1b243c38dca0f0a44cc6e31fe90d061a088988bab1a942ea45b78b6e352a46dc34911b52ab60e58aac9b5f03146d7496b8d4a25aa454c52311512abe03c8aaea42f13d490b4f7f87063dfa93dc1c725e11e9607387a4a4930de4924522f8d3e18325bcc01716f147ae361927aa25f160c97441658d9205927b9c5871ee50bd617a922ea20b0bc48f54ca18afa4412649cc93194e16446504ebf88c21f9a40bcebf102e396236fc56b0dbd012e025912ea453031c0d24f3583263cd28c2c13918b519468d792290ca22b4a7d2c2671f493c7602483dd093a10725a3c04308ce165c250806303e6107420c83df0b4110ae227842a967f19cc78e4b29824204444574b0f87b646121b2c36524f926e64dc8b47161e2cfc2a3854d16511dfe3bf86730df5495e3a6831885a30dfc16881b1079d218e43190cca48b071c8535241870a2172903c11b23ef103428b51978d2e0e2c93b8efd0db12a2607e8a88a26710ec29a4409881240ca1e1c58307853d4e2c08ca496670d54333491f8d12247a587c4df161e26e45a385490a9e2ca65948b329e43104474949b99e6626e25dbc37d0dc62eda78cc2a908de0daa63fcc7f04052fbe31791f6943b07cc846862721d5286e0be8c7090c712ec1be90bd17de218a17ac2f50a92286a17ac9fb0a8627f20e6c1cd05ea287206fc0df03752ea635d8ba892bf1a844af42a98552088274ec62f1541296627a87b50a26013452c841c9b6744cc18c490b872e0bbc4854147822e051a3e8c8f9101a1e0c3e892ce8def016c37b4cc5998a32c42a38c9e8f830b143718eae860b0ab43e08ba7098e0ab49208f53060a0dfc3e08db32476056c90347c1855a49047a9830506fe062492087c124763c8478c8e9c8f83018426387c11e4216bc844887525513c86030805f055a131c0ad83a70672465c98892b08f83137c4124305855a49047a984c70f820e8c1bc815b02ae06242d786a924ae00540308f21248a0c140935245a4820ab41d18f5302b6131c2d792570f821aa4177805f24894aa626392b0a52b06340d25257855a49047a983a302b62e9c91d4f53830a3b547a952418afa160c91d52018db62dd28ffc4090bd947ce30b86912401366e1f384408e93008c01391fd1b36107a2aac5550f761d248c78747085202bc05081a4840f12bc2d985230852081c2aa4c3587120e4461a487981d221e25a5c4511695387e2558e1ea26f012c023818696972d2c44e4c33842a30ca07ac0f5226d340e1a4857f023a145434084f909f6340a8cdc62725620daa6bec6350c6235f27fac37d1fe942a6282850321512da65a98b68a2df18e431a8ad09aeb34046ba46f7885612c437b4b9586922e5284cc6e12131247e370891e99c318d43178ce09467047c519512583e2449270dc4f509f21f92686cd0d239a357c2078e1aa24f3d9c893910ea2cb0e04561830c82ff104c0bf432f86f6240c025832ea2bb)) (q (ReplayFast.packedGroup 6 0xac41c383af1dfa453a5a6c543143d2c1e1798328800b044400249ff9c4e2a424ecc0f5230d241627f8b6a91fb0d3c5c0483d85d20d0c4a54833a23a26e2286c4ed0a1a1bca3e7c28f0f031f3c65b468d8c6e2a922eec37b25110f0e2da929b10290a3e1e1828f2452151c413862f23150a3e1e18833051d0f0e14783c309ca0b4c5df87f31b11159e3f9865a85c306bc5aa839f2132174c09e428f969a2f8414785670d1a1e041708c2d0a8e30ac89589e685c30b84349883d11fa046489585a11b8613a44828b0b137e177440449bf9926163c2ca8c94920b2fcc2d048fd8b0e281c3da80fd024627fc4d589050b6623f241ecca90a8e209e8f18a008f032f843468b4d051e159c1d086e10176279c3708a010f020d5c7789123104e13d443e92cd01fa42e42c589051355209e4d5899313fa07743cf852512b91e060918bf31e191a36147868d17b2151c5ea912b13b11a3637080bb13b1159e2b38cc5225628222b3c6e101762822147cbe1169a30d4413828f02022d0441e8c870a8e27ec641856710122dfc0cf868d0bc226fa346c1170d19159e2c585b30b1e1e0464281490afa159a41ec54d1fe91a361a48140851f209c5a68be1186a363414784d910790a3e6af85830dc216c4170828f160e27ec0d785c30b1623e47838b7f120a257406781df10c90a3e2c186e105c21a4c34681af0a86170c2c588090db223e430b880d101e1e0c3a6828f21a1357e370868d0706160c6af4d8d8b061b846178d8d161a28040d785c30b162414961895d1e0e03f40a4826f26322a726c6c5830dc20e0c5008d5f835e045c0c1814924961cb440992d3229d30d661a8cb89a1b0e14648c0990b12061261ac62f19852f865bd862f16f9177649885dd12b907a6091858703d12d0e5a1809919212efe37281b51d5d2e063728e7296c706bc0a04b4d969a2d8c5a68c35177d2d365f08389169a2e02681ce4104bd32be1a7886283f7448c04741e997e6145200fc3810a32007c27d84f903f607a40144c918b0e370c28a84fb22712d0e2c38dc30a2a146c27d84f902be3242519c3790b0e02640c3815714660dd40f48b42991f3d9c88e81d701fa323a00ec2e9003932464b3841c967734945a14b0b96762c2a647cdc922be014a412c38510492a1611d82370086036c03b45698cfa386a05dc587225e168408c81af07c2170c02484a10ad202ea002c0051509319e0028f5498c3001498a4505800a14122b9c0050ae5309e00292ee809700140254bf3800a3e2a5eec005259d046e002811a974f00149734b29800a2ca22d2c0050b49218e0028862842300141084ba5800a340a5c7c00522c92dce00290a88e9300143a440f5800a03d2457c005115d2dae0028c908f8300143e04b5d800a36323dec0050f792d0e0028f2695bf00145b94acd800a357a561c005211d2a8e002929094ef00148a24985800a2e3a4adc0051a19254e0029248927b001494b4935800a3dfa492c00517e523d6002928691d3001463348e1800a2b0a265c0050995237e0028ba4919b00144a948c9800a2a8a463c005246d22860028f72881f00142074891800a4cba447c0051c15222e0028e44859f0014167487f800a2daa43ac00516b91fce00287f28e77001439d4253800a094a162c0050589030600280c0805300140144873800a424a437d14316ed206e31a881a8e431c8463c4841875e09041588e86907b18d4613483983ae419241bd14316f520ce0ea8a5a905b3034415c6371d39209e5ed862f17b9209604c8280904300145d347738ee631e440dc62f18f91f3e3178cc08ee718d4390c63119690fa66478acd196d0f7e1bc838514ed017e12b85890132017c1ef83e90949017e0028379249200a41b392fc80bb100442c4011800a047c56f4005800a0b4c02e87730021017602f805d0e4208f23b9c00500be01741a1823c8e4300141a788248b6b1b941bf91de803f007c1864313824631843408514838b37ec3398f0c80c31a1c96f402186f2256a00fc6810a3100760f78c60800b071400e800509be008400f883c80431bec1a58020803b007400f806100ba071423488a11066102c41541c5803e20920a5c38925b64242072c2c900a5007600f882509ae007205dc1831c7e055200fc005067a039405d805d003e3d2c0a581f305922d0a0a5c0e511e9049e8388ffe81cb00141a4801189be0042029c38510710046010806100223c4429a4015a2d23cd2002c00509be005200ec635104d005600a801d1056039402981231e45039600e80e51122052c41e401d803a049c072801521b20c4c09390d901ca0054030805f0a6a32bc3e7858b033e03f408b8873004214e459f888f223a1dcc39085b4803b005444890d912490056448801d002a21fc464883c803b22840024015800a224400a80fd0f9e228441e4015802a00742a680e5024e150c416412780ba071200ec0151122141c02e893d107a05140d790a0802b224417d805d1c42005441e8145035e460200ace210b16018484482fb0a0e01742a680e5038a018402f801d002a049c4208fe71fca21d441b85fb0bee413205ec1230706145c3408308800b20844488985000a018402f888b06462cfc1c388c7104a233493a88e91036067c02f805d1e1a03f408e886f07621e543b780bd060523364128891118e23344c248c780ba) (q (ReplayFast.packedGroup 6 0x3a1c89281e308de017c474802516760d5c26e920893fb186c54a89fd23ba03fa4fec82d0c37186c30e80ff02361ab40a689fd017629224fec6ad029a320a241c38500a60a0c04981b2823701cc35680ff13fa2a8408d9283003a0a3a08dcaa113fa03fc344811b1ce6105e35e839e823727f407f8aa1082e1dcc07f8aa11d5e3a7420b82c90d12161c65283850132014c89281e311d2120c329811a882f161c98084170a2223a2757c0ff21ea3a7655089fd1ce701cc35689d5051d31f62d08a06954339cc4fe80ff1e422a5663e8a950c622a8263ec6330c7231f2739c9fd10592e560fb8b949b37114c7c245d59d9a08e2241c401090612942d48d60823739cc0f881e309ea0ddc16480730d5a17546af8bdd118e046c1ab8d9b083a146407889789b37366c2d24e7386ee0b2403986ad050644ac1ab8ecd047d39161c2917c8237046c3da4bf38aa23d1a4fec6ad029a03fc72280bb0a9213644fe86a509ea2fcc21e8538985b18ec6164e4581fe320e2a8861d190644ac51f4e278c6626e207fcc7b01fd34162a4854f1a09345637085c285c30d2434581d10706045c33d82e081ff03fc3568d151c42040268ac54f0aa2347c68a84d9199503fe30e80ff1c4313643b94e1b874e366e05b821b241135a61d083a70c9e3622326c64d1b1134762a78a1e915f22bc3064d1b8c9a10fc3074d19870a43aa640c5cf1dbe0f6c912494983ee2522575c2c70b6907e684691cd03f200a2280c8730a010f261e4873b0b8501ce03984df19012a7e1c185a28a03046c7864417802e105c2808aea922f32ec3198a9e8a03144434390fd0cfa19dc338891680e701cc64091cd12b6005c280840b10e6044428b4cf780ea0cf411f45018a021ab467b8a248a0301cc640895b004a135c354850116f207b267bc0731902256c03a833d0212050a66ac54d0a8633525fdcbfb1b35314e2059210843f1a9c327821f0c19312e68d85471a1531266248c530a86312a659cf470a9a4872640c07318f71ab40a64bff9a3232025b5c63113712d3683b8d6095d717b42f584171599280e0148acd0e43100c87e45a589ba133406040738b4a137c03987211406280430d8a4894b31364354857f14b11c8639080bb0b49280e2d2872100e602ec26f86170c3a280a05dc57f0d121b8408c81af01760f841bc8ca500c60622390c72109be1692548cb4d14591c865488aeb0c36169426c872095d701cc5488cb30a9e3472548c61d00e6185c2d284d90c6a31ea517c4d7156528563188a12904f18d43178cf68eaf18dc3178aea8b4b28542d28a3f142a169451787570c3632a419e807521ad169650a85a5149e28542d28a2f2256151c6a345a58b4a285489085a5145e1d5c30d8a150a3a209c4028a130c62292a2d2ca2f0eae186c50a833d1522169489581190a8e16846e183e1192e19cc27c8d2f081a01d45b5821511d11696548833d145e1d5c30d8a150b4a35a408c85471b862ffc64b85a91a5e0e2c03a905f253e0e8a6b4d12b145d2a4619e8a2f0eae186c50a85a5185e23dc61f80750c722a44164823f03c607c4655c8730b4128be3ab861b142a28bc6548cab147d28be50a8a2f0eae186c50a8cab0d5a0402645ca3f145f153450f4757942a1d5c0398d691492151c8958d408eaf285403986ad0ead285670d861700e6290470d8c8b1c42185c0398547145e201431a8a149c43386c30b80730cc5386e6558c8a9c1718bc6a44cab867a01d494f89d8991701cc30b861d140601cc30e86171956187430b80730a8e32642a6912b19150e5e2bb86d086e70dcc1cb90d48b4b3624705833705a61b8c2d2837f079d382e19b8d9b86fe42f26c6c37f2361354e27a853c998b475c6a94a35a3f632b2162c6e3058a28d40604bfb873627625f0c6890d061b0428a4b81887200a24ecc4d1198925ce8c48d1492d7095c13d4125873a0302089c125022520862c38be08c17325c2a18c888c0719f4298860a8873479c28a43298a9e26aa039c329043a180c37080730c1e10fc5fd40738c06193c410832900e610e43018d8d09b2498466586310a9e27e2301c439065201cc10e8b2b09ea180c926860f087e08446af8b808c070ca421c80731656363491d864d09ea1a2410e896b0d7625cc6e191051192276430190889b1b13d435385369abf1b1c32d4c2d8562196a5fdc2110cb52fce90b841d259925ce87b91c5042242d248bc04b0a3110e61948323843a442421c864f198901ce10e833d1cc60c8c039919525ee193c1d1432992e60ca461686ad043a160c48b82f50ad23c342898b2917e5245e2c186e1122e06bc2e184e509a61fcc5fd49fd93fa18745164bfb843a1a9c8ad92f70c1a183c3348d9a960f26bc2a189b092e70ca426f8c2c8873193421c860e86530cdc1698863213e0ca45fd4073866e0b4c5fd909f008208743538b07122e01cc457839b12e60302194c041066e08743538ee50652080a662c4e30181325662a8c858c5e315a616cc2d190a28c43178a2c990b30b42a392be9677046459d49ff97de27fa616c6ad185a2ee42b485a09907154430e91d2985b245c19e8075253e2fec1648c2c86530bc41944c35896e366a48bc33d043a1a9c771891725ee131432780c1042201cc5fd4c2d811e0e8a5f9c7e507b64c425f0c67d17032ca428a4113822600a25b5c23d1e86) (ReplayFast.packedGroup 6 0x1a4c00e84f50b0e07a428a89b9134f03f4861410f821e269c4e3854f1386103c31884d51389269e08789a7139236dc31889c49393043c4d389c90a92270c2a388f11395269e0878c0e932318bc5c349298c5e2eaa087c9eb021e1a4c00e89910d5e1fdc84a892913ce18cc93689a7221e18ec31e9111134124a64f5810f0d5a18cc49449eb821e279c4f58db7132b18cc318899493d727ac31989990c62151c4ca84d5133926460878633132127ae319915893cf043c319862f133d23c62058c0311e126a6317911d16010ca63178a14821f043c6838328882f18bc548410f865207a4595810f0c5e322a194c693003a26a435787f7212a279c20b8b07135e0ca44de8615221e162c31e9133136d105e00e89a90d261abc40087310ff21e0c3b783851ece323c0eb917d13d600744d489e70d261abc3fc876f10021cc4647862f142a1a1c20b89f513ef26bc2a689b293eb1a4c35788010e621fe43b786ad191e18c450849e78d26007435787f90ede1ab42c389e713ea18bc69389b493eb1a2488e80fd1e1a19e41cf49eb8c62276a4f3c9e71366493c2a884f51356144c20589e98c5e26d24f3c6930d5e1fe43b7911d01fa146c3da92430c5e102c18549a98d5a0d5c4d489e713d215344f783a1110a3bbc778839e93cf1ab41ab89e70d120e7c1d088851de126a64d482db0d26007435689eb13d227d42a689ef223227b44fb84ed1136070c3fc89f30fde17244ea89f093d71a242c38a9b13cf161c4f785510a8e279c4f58bf9198934be26f814c9a57455c68f440988120532693c587029a0dc45d3840b260207fc0024d078b061a2c0f7839f15360b2435d805307424b82540c63315012636319898c998b18bc4f84a9f8d162a7a087c10f174d3296317913496a32d445724a178c6a285a641cacd0bd5312e96c8a82981f18bc4e64bed888a0f942894895818a2252089c68102252c0e2e78b0283f71af40fd4a33824628ca301c6a50c052e8633692b696f303147d243138b0e0c4a012c02516f12e2636091ea8e4317443904b6180f63eb25acc4f91d6d2d2e34b901e89e703bc2794a1d870a287244ac03711291e9601687a491db00c45a5474980321d220d3c0cf034d038607088ec8a972a5c2a54b518296305254dc6e119492a5e54b8a9b0aa22aea59dc5491461297683d908108a23e5a4fed0731f121144837495b87ea0fcc50548e186920dec6b490bc919b42f416989fd1c3520f651886331331198e3568c8b0c6e24b20fac1f5009a0c3a089c2eb022605fc470461b907a023a185d121147d0bb62c38ba0821707dc17683490616042c4ad427984f23782207c9cb0a9a271a1bac54d0a862cba10bc37d058e23f20a3c40b2065017e1bb8978803f293c4e6838f13e1007602f8217028e00741c085870246007c20683fd03de23321b8c40b0bd9007602f8217003a051c26b84d106e2226486686e3237e212c958800686e3085c164801d028e017c03986ad070a2b1c1b88434858b0a24426421b843623a200ec21700be138c00e8375058a103a1bac38106e9103e02f82170d5a0074164814700e60e145638aa106e3078c4398a2902222f7410dc3fd158500760a386bd1cd2085c0a3801d042e017c26884e30435051e30d805f09be051c1b8821711b62b1c2078662943718bc69548d39a5e3312327cf2511a603020a3c371042e0e1402f814706eb0b240f782830c0e1a2c53891ef256e1194307830d261e194c50d414780be137c10b82c9070a0dc40f7828325060dd40b8814686e3085c1c2805f00e6193427183708c9b0b244ea81f3206643ac237846704710dc610b805f09be0dc46578663058a0dc602f84df06e22972282d2691ece2d6221ad27908de09ea1b8c05f09a210d410b805f09a22b1c26f82c9070a01cc3568a2500ea29bc1b8821b1542078c28285ad25150dc610b805f09be19343568a2500ea25cc2f882c9070a098c22580730b520dc41d08aa116a2193c82b905f1f0e08940009046965b153451bc5471a0d193e51b863519a91936625854d165910d621d80c10c9e19321b8c05f09a2085c10dc2c900e61ab4060864f0436095432692f724f210d41b8815717b92b1e1c2809322492a86992927894bb2974550854d22952a866738d6a94e34c9411c4a5d8c2e209a4b9ca5d12e5085e02f8a71042e24d62c38dc6881f07dc49a42ed8cfe0bac176840f21f929c6517805e8f6f13b43db46638cc6185c6454a6fa0b62f2c23447579af218bc6c144219a4e15346b843178eae35e211fc2d3047e08f418b82ab26450c263438ff083cb311c1c48bec80230c240fa81e50021085e53784df00bd051e3568217028e289210bc6a50876085c538842109fe14e2210c1f5002210841198468828f0d240a34a71870629c4186811f01ea14e2538c6810a7129be30d8cb286130e0c563830f023e2382008c38300222384184464d8c1e086c4ec42c58c9a0b124fec2d3217a0e9c327821b16c11f067f48c0e817302dc05c81b1074e1f0230dc4d700bd0a3e1478a6f0c5e29c2147c6330c6e2ec208dc6a51711017e02f868b023601cc4fe861b0d5a4c140a6828e840324d42f5867f040127f603980ff8702181c0f782c908de0a0c11c823706923b3202fc61b01fe046c03986ad13fa053414787730d5a161c1c282c90d123a94039809900a6)))) (q (q (ReplayFast.packedGroup 6 0x10d64df8c93261a32c218dc7591f1d0c3625c85c285c341247c042699a8a356c2ca8d7e849f02fc1d341e98d7615f46a641ab8a9228b208ed2cd17961812087c119138d042e27b887107ba15d2030c2c9043a1754141405f80be1364085405f80c2017c08586ad021e34bc5d8410f80c2017c90a410b80be01845d6810f021644ac2a68b928217018402f8b9f0a8e2eb2030c10b00c2044e3568d2e8217017c03084d913210186085843500c1042e089805f0c5e042a089c06123ba018402f89290a8e15443178b9b100a2dea030c05f00c218c4089406180be018435686330c62349c5344113970615345c2410ba35a2e42030c99100bf044c0878b950356136402f810b1372044c2ed801d03d20474625811300c206aa0f4c10b00be48120d5c1ab11ee044a0d5c1ab00be042c4dc8693003a1abc3fc876f1ece075c16d91f101fa044c2ed824f023a07a4625411d8d261abc3fc876f1ece2004398878302960472127cf6703ae2a4c96a81e9a3fe224c47341ab8216023a089c1e9021e0b8434981ab003a1abc40087310ff21e0c085805f011e044c60a8ae50712424413483ae8227043c02f810b03d2044c31b8c1b0a9a2b72089c11702262aca0f4c1ab0216017c4dc81e9048749bc55941e9803a0bf434986af10021cc43fc878316a21a4c00e86af0ff21e0c3fb877705b647c417e8039131218dc0ec885f15060e24558909121a21bf418d8ecb050e093c3aa875d0b8e13cc86d41ab821627fa08ec6930d5e200439887f90f060bf416d91f100720e248488b5f075d042e02f8693021e00741c2810b0d5e1fe4400876f0f061cc4284811d0b1202646478dc9030e26e40cf81ab035e0524186851115621e4c1c3838f03d2308c6e481af0356193c25b84b90a6907a630581e9099a193a0f4c54d18210476349801d0d5e1fe4087811d00be1dbc28493190292090c1c286ad1a5e247c26f8d2b0a9e1dca08ec833021e0474895805f003a0e1435688db13720bf40eb908d03d120ce087811d2256017c4198ceb0a9a333a419c05f2416043c08e912b00be1534695450981fa045c419411d823a017c2a68d3a823b017c08e85090c1728dc68b45098d5a349a08ec6930216007435787f7212a017c08e8ceb19fa47d466d411d8c6a35f46a191f51ad5042e02f86ad023a017c087810b225639f4627410b80be1ab462b810b023b34bc634863509b2310a085c05f0a8e319202fc5090216017c08e8db709b2135c3198a968a13017c08e86ad08110476087810b00be1364895811d0c5e18cc55e854d15b5047602f811d003a042c08786930d5e200439887f90ede44ac26c8c8f0c5e236c593854d16790c360fe830d0a1219fc5d7450983fa0c345c7867f209d10d63568374823b017c356811d06eb135c0a6411d821e042c02f912b09b218bc5b7405f823a0dd400e805f021e1b8434986af0fee42540d785830b86162c30a8cf486eb45c408ec6ad029a137c02fc10b021e017c6598bf306ea04745598d3115290dd600e8ab3163e2a5417e81d706e1017e08788db021e042c8958693003a1abc3fc87f70ede10d402f83750c622c6c4ea911d19d214248d243758c62332202fc01d021e042c8958375086a1a4c35788010e621fe43c183850aa215343188b1518ea0bf40eb917d17ce2e9c17b815700bd10d6673854d19950dd6087810b225630dc2a6917a83d307cc30582c90869074616793170181070e5d3814c8217043c0e18b9503d2043c0e181d102160dd431784d507190dd65d2810b803a1ab41ba89a702162ee24d3c11d0822400a1bac3750c5e25ca1bac6930d5e1fdc84a811d228e269a0e8c37511ee070a089cb5902260742288c11d228e0e0c5198b4286eb2acc08788db038714440e189a909b247741ba49a98386144408789a909be18c458b8549160926a61ba89a918a62c2a4d4c5510a922cba48bccc90a8e331a0e1c01d05fa075c28886ad03860d8c26b864d89b22ee20e1c693003a1abc3fc876f223a03f4288810f0d5a19344d4801d05fa075c84686930d5e1fe43b7911d01fa32cc16d801d0b4241e427481c3122e15442a48d388c9b03f435683851a4e19344d4c9c502991936356864d1771182e0f98ac703651446087801d0a22182c3178b310a862c9a1bac3751646151c592460b8d261abc3fc876f0c5e44744b980fd138a0e36682860a82530e34094831a934f18bc4d38d370aa2325a4d3c549195247d465c4511821e02ec28889a70c5e18cc88d49a7958e0e1408c85a1168613ec4b588728a23043c08c86ad228e2acc2d084fb242210341fe8385059232ac5ee89a68a03144428049a7954225ae01382c917ba0ddc4b541e9821e26a45ca81e9021e26a400e8c7b134e1a4c4e286af01fa1fe43b7911d0a862bf24d3cb9513921a4c62989c5134e2bea4d4c9c3021e07a44d489c525c926a607e81170d26007435787f90ede26a24e1c01d021e07a44e189c5139302ec61449c7835e160c1c28189012637242d08e9707c127160d78f8c93871a4c07e8119022e430c57d41e983d2312247bcb95021d07a6349810f003a422c0f490ae90e313dc953887083d34b743e1862f11ee314c61f8c6318aa39c462e410f821e274408781e9144649842a684df148507a60f4810f11e328c49388b3b0a8e281452184d5142e23c452541e9821e) (ReplayFast.packedGroup 6 0x104c20084c50fca15a48ed8adf074649624b1c3370dc63c0442548d390b2135c2b44347868e234c6a3427184e21e224a5c1c7126e1b845e389499eb644f2187ca6d061d24de047926a92530e84003440f881e274a257d19f231e14b425789c101390d1e4698346824f3ff40934921a3fe03ea473c33711cd245e0398ac884fb2f7413e490580a603ea481c57f184d23de37187be91cf2fec0a64415a39a105450148e18c7a26e246dc6a71d2608746404573a1fa17ac0278572919b32e42c78ca28d370e14497448d9d72123230dc4a50435184e2c3812112ce145a252c12123ed10ce55281dd16250fa6239861309490bae2bc82ea869325ac01442eb89ee248208accd5122d03d63548b350212045401480f5086614e2049c2f1186501c640285852461014604981f100e210340908050836300bc02f400583c607c40028bdc805f00440174181965a0fa2017c01d005d02e602e88e8805f1a6c01782cd11b62332017c02f0d360dfc05c81ad03621b8c42390a31a4a365c20380770dce0eec00384b524b102e634d84d905d600bc34d808f100a44ac1bf81810dc602e41a48846830304840c042eb85d61a6c01791e506fe1a6c2c4802f0232060c30d930309421462175c6ad08ba18cc1c0402f8d360bac01782c711b73a1c1a7ca77219900be34d82eb0132162476a802f172e0b1c743402f8d360bac04c858906fe0b1c832802f069e3872466c0990b123b5416688ff172e3a1a45cc66f1ee90bae34d88b909ae0baa45cc4d90d3522ce3568a1091271bcc54488ea8d37075434d48719f7617ec7eb48338fc2397240ac70500d51f363fb8801212a1cc436b8c2d075d1dde3bc876f0bc23d9a2a5c5db0a951b0e19e92f2821715e408542958af221c2100c315052907f60fe820080bb13e402e43c99b3e301a1dec6bb21e60ef400384c30b561afc36086c30d7a0a7c1d183b907911d76008927889e7015c279475598fa2ee239ac38516851bde00887cc8ca3113c37b4295852a1942367d25f03111a6e3178a1688bb290c2a38a3086e31b8c0fd42eb8d5a0baa0f6c45d0c6e444a0f4c37f1751044e1c281e881f731ec1b8869b070a31ec08985b50d5a17ac2f692ed174e19f433f8671004a07b407d8a252112118c1648a7081f70e1493985eb0cfe19f407d8ba683db055c97581ed14491a6e63d8371022632ca07dc33d021203ec0b181408c9f344451a411b843a046a324cf470aa22a5230dc5871b19182e2be86bb0611181e16391768bbb12ec31345b59222017a1bdc6e106f51396324873487ff023488040d382be034a13cc7a304f10fd65668c6087030e044d2427983922b3a069d13701a5011e023827886970d2c67643e99a76345a1c1cd4f1ae614fc6944381933a151c4cc434b8a7e3372192c58917a1047e02492728023047c8a18010823f047c1c18011148a25245774227844e0c9403b42e7874e0fa20fbcb6d1afd07be3f087a30bb106e607a8536823f047c52281b8823f06e4173811f03ee3df208fc1b903de258c08f4325a54a0c9208fc1b9156601cc356811f06660fd208fc3331bda2a7c08f84e509aa0d2603b81a2866322e400341b98372017a154c1ab140107be0dc833100bd004600881f7040100460dc80110696017c1a483ff03de0e04164828301320aa22a5d173226111d68b98d7a88bb45bc66f43ff8372017c008834b15dd0c1e167823885d30ba44fe42eb8c6e152a008c38300210ba61748f8308ae41b2174c45d089e3e1207fc0ff07220e3c5e040ff969e0e2c5b240118022136417580110d160c1c33d85a280230044174894b011d004600880ff03de0b2430391ef046d03fe07f8a2f07fe42ea07fc4751296181c5d080fe88eb06e43cc814d072d110e4598c2487eb135c52d43f38c5e358a1e7c3cf17450fc600d802718c2122a1f6c6990dae495c40743cf96d20e445a98bc4820304041f68442874f0e9c69083f107ea33ca1d3c3f307ea33421cbc05f15dd0dee35d8396868718cc52a40db81b60a0a154c69b149906e61bd834303720aa21a1c61b05520ccc1a14347a4fe35721a1c2a9017a01d41a188e1047d0aa605e84d705520bae0f781f715650aa61a1837b120611d473b82eb05a6177411b88cd05510cee6808d751e8216346a8432f8cea1a0452b42ed87ce14e205ec37b0d160d0c1a38903065e02f40da85830dca16d440a839b2596132c13c40bd817a0d1c199833b05d90dbe06688ec868f0d0c1d980bd06860d1c33d836f1c9e0bb21a3c343068e1b8c63882cd126e2edc0ba81790d9e0a941d3434786860dec16986e3078e0f3c0d8808f049e1ef432d42af831a0aba176c2ed14b50c6e87985388627196c26e84cd0f790c3e3ac8f49063507d684b89050051041e0738107257904f693689a4817b04f41a180bd06f60c3c11881f5079e3a140a08ecc83eb06b41d6413d817a438c79d40bd868e02f208bc5870b12106205ec0bd0dc60dec09e814d022e048c189860b0a29045e08b82f4827b161c05e8589083207dc05e85870b1210641a190f906f607d464140bd822e0d0c05e83b30399045e0d681170279182e33c84f9009e211c20e43a79db60e9a302c6050bea17dc8344605a07a17cc8224345809a107a09ec345027917568188fb504d640d2288c0cd057a4b140324509a4a6353c69485411981)) (q (ReplayFast.packedGroup 6 0x3ed401b81751eca119481e8fef0a4e028404287130e1e46bc2578f3520820ed480540a18112112c09a8491002a126c7da8131207600dc0ba8f6508ca40f47f785270142031c76990230f56058486f89f482eb36bc06288c2826b005425a803502fa408c0ba8173138e04d40088661091105f6098903b011200540be8245207a11a43cc8fef0a4e06342068535076a402c79a872f23323b9c2ad8cbc881b00d40fc8088848b3ed40638037089611947b28daf0e0a47a424b808482fb0054098903b01123a7c750817d229a05c40bd816904c6408c36886592016062c8218653206e01ec82280cf051a1ea432884c883f301d451240159fde022400a851d0a4a149c820903d08ca3d9481f8131207600d444a8fb502fa05c40b48145144a1d7c92a911e802b3fbc81f813120760224225801508ca40f444e87a70f5647a486f8f35201605840b490231f6a00dc0638f4c802b3fbc81f8f65026240ec0188089089622547da817102d2408c80580151a5904c6044844b08ce11847b2903d1fde149c5e5903f0b3a22747da87ab21be05a44fa400fa31e467c214800f0259022601a8131177202240fc8b0321f907e609880350202022481d85df208504c6730803501e5022601a8089177203ce79981cc81131474079903d01123d9409884a109323ed4508903e826303cc81e8455006a037460f83dd207e284444e8fb50f5605c43779023111a3a44820408981e6013406e90e300ee408c7f785351d2200d400884910b160634079903d01fa128424c8fb5207e3ccc0ea80c716222d040448131223a1db484a86150ee9022625483d70e5e46bc99891e9081a11ec0448285048a098c084c25d206903ce01a804d0f620f6c74f8ea103f204242f380f3096e4392084c0dd0212374c11d41f9806a01343d883db082a106a078c04d0f6203c41ed81f914d9101e28e85250882130c820403581ba00d4203903b08fe1f9c7489041207a11342918535049111fe08c840708fe40fc2d391c5090d169e225903b07aa141c28e897d02fa3ed401b849307f21e74380918f0e1a22746d784c9a07a11947b244878b5224e4820447f806a12d420391c5090e009c00d88a0880f00d406e8ebf08fe119c785840688ff00d406e8ebf09ce12ec203d0430f32183c302810d803a267201ace9f1d421b2402e84c9207a12dc01a8407009a143c20890b721ca211c1c286f70476165c08682370cae22ba01ac4b700ba3a7c750903b10b24714339868109ea30d42f780351eca4304339847f09ea2cfc2d389c92045169e0599041067606c41a344c980ba141c4f3902313fa40ec42c91c5089a0f4c27a82071396410426485a6942311542ce49fd893240fc4f390230922141c7f789fd1407114c82149fd8a4e0f5c10392fb2082156c85949f59e6a402a4f3c9e70942101c24c8fb5207e438c7b28fef13d71154293859d8b3a36ba4f3d03b10b2471427a80b302c241048058fef0a4a4c2445446c982321b224e5c7eb207a11341248523219e41024e4c44b0922141c0188d2d0e0a1bb41fc83d5213640fa364c4d70b0a316c36489c79d3e3a8480449c582c2408a3eecd2d0e121bbc3ee49c388be410a06ec0dd01c608f24e0ce171c2a1b423c2c3ef20a10bf600e82fc830f061c120878491930e1444d91f907161fe4400819f0f061cc464883af056205249788e8690ef004459343f583e603ea0ffc073101107ae0f581ff07e90cae02992451d0d0ade464832a855f0abc15b44098b120e1442e8408908321dc07e86f30eda1dbc906879510821fb243bc58901320e146e48187033e21da475c38b013227043ca876f0f061bcc88188ea93834aac93b819f056232440298149209526fe12a827e93531b8c0f449a7866e25fa4cecd810c6218cc3178cf915da10246bb45598a4615624c8c0111371156622688a90f561bc42ac496b897203024b3c9b50c6a26b24b1c53f136517fe34885ff220d22963568073005e0d5a3a9c07d114918263a980270c110c16755830487670cdc1d94905a5ae1bf2437d22d00bd1f9634c8319253a44ea202c4f50d4226042028ab684931f941248c2b1f26325c0a6882110de2a6246dc2c703e62412124c249193d21be3198c9a8493092464c88db1f26325c0a68963224e21ba4b1c2491a1e075c4b18f030562259c64d863100a631da4b3c26f1531258e1c78b771f26325c8a1814c91b718f464d48d38e623912410c35110c51f960088b08849309247c98c96849b0934743424991b6173c7f58b770fca327c34c8c9b0c762a649838bd504920e447b647e580222c243f28c9d003a20847c98c97245a0bf45bb48219936075c84688208fcb326c3f288218c5e325a3f2cc9f1e7a30ac34f80111612173c4ea922d0c1a2a645bb820505b643ec3bc876f1ece075c0ee908d192d195685f85aa8ad307fc0f5802886970d2c668440d80b601fc25491d8807f06240c280f1007d0e8e00e80d383621a9c069411f809e047a069c58701a6144c0d8856909be484427a862f08b90976047825c81a706c410e83a31042183498883db0fca19e427b84fb0ad2143c206846311d2137c46985870d12195411c81e3011e034a469c5db070a2aca3f2c5db0d1206c4410821d26221f941ed841d15be118c0d147e5958e2aca1d1c1b11042258c10e8689043e234c988860d080e) (q (ReplayFast.packedGroup 6 0xe1c005903f00c61fcc4b5873b04c641147408285206e31b43a982511bea00340c581028017000c0568fb500ca00f4050800b20761274231842c80170284059900b018a41040cb80031fca03a43ec8725001639bc0a840a1818a410481e806500063f94059900b01d202842034065818a41040568fb508d63a7c7508f6500ca0334065903714ea408a062c0ad1f6a126c553903b097e000c7f280b3201603a43ec87250016122c2ad815103263fba059c0ad1f6a02cc820849b096a058c81184890b66000c7f283d107ba0f8c81d903d0a1611342918554816715ac51040ad80063f9401980b32046031c0569041018a402c2b590ad2076142c7f788650b620ed2062c0b30262408a059c0031fca03dc7b280c5020e40f422a8daf0166402c43c817d026a40ea059c0f71eca041c81e84551b5e1c2437887050dda1c0c8c7846b01f241040018fe50ad642b4059903b0a3a142c1e98ed31e26155c98d84b10c2e17fa083c46b01ee03e48208f65020e2f248054107818a000c7f28879032a40ea07bc10708ca03dc87941078006101c81e8fef089a410c81e83d300063f94285805b006601e406e80e70a4e042482081171da63c4c0578605257a041c0098c670e5e1cdc16f90350dda1c440e0931b23e6155a08bc50b00661e9c376849707f1042645590e1115102b623580f900063f9401980dd1d3e031c0c885b30ffa069424882450e8e40ec8ea88a9207a119405640f780063f9474f80dd015a126481d850b07c612f4872847301ee4c2a07ccf65018a019207bc55b00063f942b58fef2016064c40b40ad897a11cc29d84e702ca0dea032d03f00063f947b2802d01ba12d403280f709ce112c056806681ef000c7f2802d0922126c24c8fb52076116c0ba406589b2000c7f28f65005a0194056c703231e2f2c81d88a920b640f2044c0ad0112410a056c0f909b208ec54280bb008606cc20c408980063f94019804f206241140449037010203dc05640f988ce08ea07bc5d50536098c12e40ad80063f94019804f20624114044903705920b0c0568293021102b63b18f650022119c81880031fca00cc16982c90586097481a80ad0bb607845e58e80815b2a1c74f8ea1153a045c219865907be0e2c81c836510150226136828d0f11013e0018fe5006611a47b28231206e013c822828d04e1013e2348f65046240dc06480031fca00cc027870f0106098c133894b2069013e25d84691eca08c481b80c90b2e119c03c80dd1d3e3a84044804f0bce02b42738653082a126420180f901ee40fc7f786830626015c8729039207a0a2c0cc8f16815b12ec81b80dd018216c415382ad206a40e413381a7035e408a027c4bb08ce03740568653009d02b624f84e70afe1062027c46700063a7c75086d1009e1ed47048249207a148c8208dc30b5d013e0088467009e107c01383851cb9022600584bb08d23d9411890370192000c7f28033201603a4044826303c6020c38b91a9057202b4143814f206a0d6497c86268113000c7f2900b231e11a47b28231206e03240088467009e00cc040841b0922021438987290e9639642838c7f0bb6022220dc011155a12ec2cb8467009e000c06e883309ce079c28088d9083633341ed903f145640f444e851d0a464104059815488d3000c7f2803302ea18e43b1442d87ba38dc29d41958932416a0bec0031fca03a43818705001647a40a880dd032e06548209039097e223c445817c8853000c7f28e6b0e5e47a424a85bc881b000c97f8fe4880f091481d42a185420ab481b80f1207109161ee804308ce3b0a098c18b00063f940748fef02623d9406587a510f21cf481d8151026b156c8564131833e000c0a08fef1fca03a42cb903b0fb21c948cf90b11e6a40f428e8bf481e3033c45d40a1915218a43ec4089803a188a00ac0311a59000e7508e9f002a000c7da80dd008a02240018fb5002a05ec74f8ea1213102261cf809a800703c4805816b0142408c0018f65011240ec0268015018a16c406e8131026a40f422a8daf0e0a1c248f486ef034a22340c79041207212e4447873b02fb40d45bc9036826b11847048f6b029a2c3a098c02b018a3a7c7508491010a42fc38a90410dde2232078c0a12046000c7b280150b62352c3a3921f138636ba050c089207600540b0900b1fde064c2dd904126261cbc8cc8ee70ab61574856903e80070054044903b014216c4233859721c63fbc08c9023252a1d1c8d78003207a0f6c078840713e9000e044903b1fde00542d880a108ce438c81192950e8a47a43a391af031a165c08c85831d42149c0968f350006402c042816b0922432420c40eda08a0a3481b40a1818e408c0d785968113020400a85b101ba022406280c9018e3d9481b9023035e16ec87182312082133c23290432062224481e85e30baa156416780730b6a267a044cfef006e00542d880890a3a149c292903d208202840b09023252a1d148f480850922124c75a903e8143402c07681930986005401b80a1010a1c3c00581510ab616ba050c493207e137c2394089802a00dc05087ab0e2a0224042903d0922124c82d903e814300542d890df0dde3cd494a89c5201502261e9844d006e16c4454842d0852227482085f1015e12c481f85bb208a408c3fa8657206e099c2609034802b022422581312076005409a84910936) (ReplayFast.packedGroup 6 0x10c7f2903b0a1600ec005903f009e41041ea8f65005a005481183f90f3a1c04399870d1c3e36bc019900a809f011c021903b00763d9400780031fca14c40a185170a16116c4fd4047801e0054811808908820f940328047208216ec027406580860192023c0031fca00ec7b2802d00d60924005903f0956011c021903b07aa005481187030e6611e42ad8595086a06bc5044047801e0224220801b008640ec005903f01ba3a7c75084910926011c7da4089896e003a021c00f0086147470440858df2191a021c03b1eca003c06e8e9f1d42410c7f780431f6a117c0018fe501ce00ec7b28daf0e06467c0968219033640e4820873b0479010e2508049008d00ee0078465096e005481180030076382485b80430d4a02143d88b0315461832042d06710fa1e4201dc0031fca40ec285800b207e0f5401d800f08ca005481180dd010a06bc7f787e701ce1244082872b0e02410c22c83f8810b000c1f08fe52076142c0078465001640fc06e80771d9a38bc00d8fb514da124c320922b1416287c82886370279013e0018a2901e61d52019c1631f69003e81e8fef0a4e003c0018fe51fde039c005903f207a0f5c254805b002a408c03f804f0e5e4cc48f483b708f60224820855d2016058c7da8033010a032404586b5206e098c0de82471eb640d2044d03d001640fc7f7800f009e1cbc99883b70ab647a48cc8089002a408c04f900b013a06d491d409f802a408c0018fe502c626147da903700660324042409d81ba319c81a80031fca039c701835b06b2454481c4089a07a002c81f83d70952003c027872f266211ec3129044810f0d9c95d404f801640fc81e8fef001e013c1eb84a90862000c7f280e701ba027410c904120721fcc3029042809f000c7f280e7001640fc1eb84a901ba1e9c3d5933121be11ec097809d1e6a08641889041201640e43f98b971d01003e7f7800b207e40f4027903b09263ed40018fe501ce002c81f84a9002a408c0b1900b0326113429387d9001e1c92027cfef092240f400a902301ba013c7da80871eca119c04f90410336022204fc5bb1d21022629380031fca002c81f92bd0e6e1ebc501889c810f002c4f5903e809f00548118e9f1d4205e40bb8a7520122d1c11b40478fce38fc2d14015809e40ec0018fe50a1600541f080b3008e16cc2c5819f190e160c68a4015801640fc03f804f2076011c2558191010e00547b280031fca142c1ea844b08ca081c81e4087810e0a1402380890a4640f2044c0dd096e0302043cfef01560a14005903f009e40ec1ea80031fca00ec023819100fe039c7358013010e3d942148fb5011240dc1439035046e09dc4a54089837a08c481881c1206a09d412d4087a1be1c24206404f9fde000c7f28047014239ac8d78747010e027c94a85b1009e112c005903f01ba10a47da84a100c6139c16484bb01d9021e0238fef0142000c7f280e7001640fc255819100fe381c04380c70111028628e852d1c1240f2027c047032216cc02781a5018e033c044cfb5206e0b24031404f8e8a47a402784a100063f9402381910b6602847b2846700c6010c5a3800b208608dc5ae82cf01aa12dc74091ed0c0a32ea027cfb5009e000c7f2903101120f0405640a1805a1f72023c19f001640fc02384ad208a03c40018fe501423d940168d2d0e121bbc05784a701ba0a8406040a1833e002c81f8047095240f40018465014240ec0018fe50a16067c005903f1fde05040738ecd01ee3ed2078c00313863d940508065816640ea023c047208a019481c904101ba03e408180f118ce0a42081c0571fdd03e606780ac81e3011c82280652072063c005903f00fe1ce43a180f1015b195c81b404780ca40e40c7819f001640fc03f80031fca0a64023903b01f23ed401980c7020602b402a81068207000c7f280f91f6a031c03290390532063c005903f00fe040c7b2805523b21e947f741038896000c023903b033e0374021814100ed03e6023903b2082037474f8ea10206112c25c8063094203e2081c06520720a640c7800b207e01fc0018fe502063d9402a802d0196041e8b58d2c8207011c81d904101ba3a7c75084b900c6128423380f9870a42fc273404780ca40e414c818f001640fc03f80031fca0fbc28580151eca011c02d903d01660f8423288e481ef124c3f84047808e02ce22c9042808f002c81f807f00ca40e40c78299002a3d940018fe50a160fbc82080b3018e033c7da90372086011c3ce918f085640f423282310b6e40c42f6851b1801011e005903f07aa000c7f2850b00764c6c1fc85e30922011c81840b3801640fc03f818f053200547b283d500063f94285803b23b24a345b887290f4247843a183f90922124c7da803d0ba6098c07887d9206e003406a8c6d2069005602a845b019645ac00a4065a082037425c888f206a019481d80b31eca015422d80cb002a487c3f990450ea606347f740b3a082037405987f320890316074900a8167019482080dd0972223c39d90350526002c81f862b0c76000c7f2903b0a16410c22c80b3207a11946af851b191902ce21585f30f5901960cf800300ca02b67b280a18282165a032c9c30196000c7f2802d2082037425c888f1a5a1c148f480651f6a020c2ea804f809e410a032c7050d6e1c0c911921f0196000c7f2802d00aa037425c888f206a))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc819838082eb05e40ba88f109aa022c19441798c5e2cec098845d09aa285a0bbd271082e1ab40458a2482eb022c154416ba3a6040a0b2c6bd248235842be8cbc81c74b34071907d18b6116c7cc40e3940e296c27a885920fa281c52d84f50a0e14740b28f990062038c27387e7094e421440183d30f4e1bb440d83fa81c713d40718d5f0a25059662d8516815b050405689df13c203cc319898e82bb00441ab4141815a05044ef414f81ca075c109414b80e61aba0a0c14102b2263c31989e08283278c4ed80fb0c7207cc4c7413f8c6218bc00e86ad0b6204fc04783790296284c0a680f1174e0504505889b05ee20bc507414b827e0de42d8808f0d7a18bc00e8065081228e42c7889b209a1d94312854d0f8a287c177837100bd04fe00e813f0ede18cc317814b00221ab42d8814f133e03c4496414f8066056404c89df119249a441c89f0829718c4317801d1426276c00880fb0066075c7324141804a2e9a09fc68f003a42ba09ec13d09b22ed209ec6dd027a15fc1c288b91bf504f6342839f09b20e142ed813112b6106477a83c51d9a42aa098ca05026204d63178102826318cc318899302b227e2097c36301f504b61e4840482570e141ff4093867a024a094c339121501060208226822f13fc1764113870a0742084c69d0251041e039889a820720b40838c2f0206208465b4103820e30bc16686e302062f6c1bb8cb9196a007444d87f90f86207464481090cda044c08b8ca9177e0e6446f41138fee425465c914f0ac20e1c1078ca282131b8c40e8c8906ee2ea48dd810919461edc63c4109a5be045c6544107820e0ea4084805f196d04260838b7b02062f6c1bb86bd10ba32e400882c924022c3431d912703ae1dcc2518282820f04246179143020d0426081837317b5041e65c810317b632dc34780730d5e041c3fc87f7070e1f0c84a8ed7029204243708ca9196a32e43b98065194623342b186251fed04260818bdb020e0e1c76b814919721a3c03986af0ff21f0c1bb86bd0ee6042403288471952328c72d8c888207044c081883719720e440958c2f025e1db493481d7025a1de43c187ed04822424606412d825e1db493481d7025630bc65c83910d32040c16e812c825f04ac6178cb90622040c1ac9095025e09249568ca914020d4c1e1412f825630bc88a81028257040c095812f140104ae65c831106b22034409876f0f061cc4282909124ee075c0a5812a825f32e430a858b1c9232a4956918d049104b618c82052391040e65c8cb70d1e0d643e780730d5e1fe43c18e6503ae04b4617882d0dc6242412087ed070e040a096ccb9196e1a3c1ac87cf00e61abc40087310ff21e0c73281d7071643bc93b89050257090415893271539045e65c85910492162c1e688cc822700445864109820e32e41c58bdb070e0bbc416837906d6095465a8631099631e2083ccb903fe041c7108ca8820f162c2a388cd079a0922081c337123103e613985dd0cb503de86684bb143903ce0f9932881db03b44dc862f0c622cf40ac8b1a81e324d40a640ed9c4e298206ec4f50c3503561bb82c1137d03263e080d50192304a06ac0d5124207cc06e40e7866e218a06ac0c901aa2f4c60940dd94fe18cc60840d593ba03547998c1281ab2f642a489dd22562ff2064cf3313b9031636d8685214902ce4388fe2815f370479584511e3d02b631789e081572aa48e8403380664ba44da808b015a02cc97489b501160312019c9bd019226b40578033015626ec97489b50116493a055c9ad079202aa064c9b923ba27a2057c491015e26cc0458966815f26f40578b36818b463405640b3a5d226d44de8033029902be01989ab015e46344dd40afa5d215444da808b136500ce8c6803325d226d447b8b6b135902b64d78963136102ae31a89b4806700cc4dd409d86e600ba045c687013a0dec26c86e10226022c26f84d3029a459c70080ab145605ac6e68667038a08cc09f899524a102ae27b88d8814323d4092805e813f4b1c2f5409d813a1b840458bd6813b137c9478e010299025e4dc863d1691022e26f814d012e16fc370910d08ee134c87f86671c02137c2dd86870cde0efc12c865b0d464ac411990fd1c123ccc96f8885024e022c12440978dc2373469740918d2a3c0a045c08b08be1154839408b9b363e2202ec05d1701019626c8065011d02264a4825a80cb15ec1bb86bb01121b44032808b059219b41bb827f263a02442b340898d8a0264044408b84aa1692032c0650af605742b7866b0a06022404b8348811315ec1bb86bb0cb226fc2d2406580223582027c43b0d4a14f4095832f0cf219f40fa403f9d9a00fa023c15907e900ce4dc898d003a226c3fb90950ffe1c74347805f1372011c31789b513aa07cc07d8921136e26ac31e91b50bfa15242c58425006626c2023c5c90b9626d44ea89b6808716241c28099030e209200dc0270036080a01dc181070500ce8438414802b0e2c48b400b80162aec68b8f710c620564664400f871e3c0a005c6331a2d000e00780330006118481d40038066112c0018fe500763d94016881500063f94285803b1eca002c81f83d5006600b4225801520461bb435b83f909263ed40b180c50fb100ce01d8f65008640ec22d8047008640ec00780152046000c7f280dd1816142c4fd8033092206bc3f340338006) (ReplayFast.packedGroup 6 0x18bc4ba404b8116012a030c6331305012e03f807b012e012c4bd89510152249c2b2871f1022262c41f8061118202ac49f8129113e0c9c1c381ad11fe023a055c04b12f602a429f892680c301fc03d809712f6254405489270aca1f243968f5900c102a64bd898b012e012c4bd883f036e22044a8807b00fe364c3e4872d1eb20dc4460409792f61aec2be89830c5e0c244ba406180222202025c97b12c9011635e8928806b384427a8d97070a01042c3912b006a184c030804b022200a401b805d02ba017c0988097008a0f6c29c867512f1025e1d08b571eee117c8304061a1c601dc0688184809744ac020803709ea1aec33785390636001c8b08dd30a6e0ef43f98f44805300a435f8152805326042c387b5006e13d4350853907b604443588385006a184c0208689005201140258e41104a02ac846812c806b0b24708811100c2048c0b48121029244ac01b83850d12020c13f8283005237a40eb80a90d7e1b8436d815d006a0ed46b08096806b38440b4838505060444041827f00c200dc054804104c644ac36d815d0dc21afc0eb8de902420444014812302c205a40a48689012e0da47258f19006a02cc76392088167017c0ae80b301863fec18a89d28187017c4ce85f502ba3fe44e940b380b23fcc7e5905d20aa409c831818d00f2031c1449116812f017c12082f9214e2d5c725809720c502a68aa912280c3161c34488991d4a057a020c06100820172041d293050501868c680611302102c895803700be2932030d18d100a152c01b805e808b00a44639284808300dc35e88050d761b044be91cf000e0e8412784f51cce4ac43034037808a00dc0f180dc806f44ac022803700820176371912280831afc19b89a7075a1b9a01bc061008a047402e86a909ea1a240208147045e00dc13c86bf17123c74746403780820114085811d00c208bc01b86bd0d7e02e4039899d0cb60cac08b40378d12161c354805d021604740228061000a3ae4828811f0d12161c354805d008a00141f380370972354a01bc51d0d12161c354805d02160474022912b0082051c1c280051d7208bc11983e701b6414496691230ca613d428b822503c60c4413184e70186023409580df04fe038c1ac8471010e19543b982e914ba0e5414c86d309661e2c3c7878d23d21c6c3b4864b015202cc82c80370105051e0208061008a047402e86a909ea1a240a382790d7e08bc32d8bcb1a65051e02085872256011402e86a909ea1a2496685171c264a640b88005045e051c75c83eb049a0fc20a3d0510f210106022811d09ea161c67886890d52017489580410392018413c8ac2823f01cc4ce811788ea186492340dba05e3d7c815902d06de4092020c6bd00821b9a05ccf010466068a030c04503e2018434486a9008a13d40e480b909ea017434480611bf21aa4022811d083a161c28c81110095018693a86c109ea10f421f851309ea01143608cf1023a10748b186bb00c216ac27a80450d8233c433b805d0d522f840f181b880c3132c14f82a51d0d0116895804513020ff427a84a51c220444014821509ea01144c080611b4e10dc231830680c3018415f825280c313d40228061100a38444c083fd094a044401486890d522a9c1988e41264d0186030804500ba395406e81cf058e471a030c045100a13d435d86c10a26473c00382cb0736030421b9152808b01141c28060808b036c1c284f50d121aa408b804516b2047402e8e550bb239048bf4117808a13d406d817f070a051a06dc04509ea145c08e805d070a1f8408b86bd023e036a08bc6a90d1207bc72a4045808a045c02e81631caa0e1408e818300ba058c72a81170bae2ae20c1c0610bb1045e02e81630d521a2408b416382c613d4360851282c70e1408e805d0d5213d429c8dab07b6130c957841d02c61aec1de916304f60a9426585aa82c72ca472a41478d7a036a08ec05d023a39540a38b02823b19dc7f5410b8d52042c35f910c8217161c19f805d0d521a240c587a31caa1ed427a8439070a04444bd8029039639040e782b704f6201c14f816910150176085805d05e2048456140db8592036c538410b80ba302a06fc2c9031d017608e816305e20bcc02e802907b6100435484f501be05a40858a5081bf0bcc02e816305e224945e780de812f26742218f79012d037e06f83851aaa161c0c1411d8cf61a241cf405d81be0bbc02e811d1cbd017617882ef070a49cc179805d17ba0b241fe818e80bb13d42c2805c82c70bc41778385023d037e33d91230b821b8c36382f1184e0bbc1c2816302e2037a0b1c6c705e2309c17783852466058c06fc1bb01be02dc0c3418fa4f609fa022c045070a449206dcecd01b601da0c5c97d0d8e394a0c3c35d04fd05e626187608093107c024828282eb38f43e340bb82d605e405d81748303022c3b9417982d61ab40c0854302f2061c284863509aa333a0c3c62f02f305ac0c0854302f20e3468f84d519950606356817902d6060426f8508830318bc318838d09aa335a0bcc08b02d705ac0c086ad177218c426b811482d705d408c8179030e45e48a3816a830f15442a3824920f2151c2a88249228e061a0b5c64f0c5e05aa0c3c17d0a8e45e20becca5242505e60ba85a107c2314c208864909f613e42b4812e82ef040c2a8816a82eb23c40bc817702ea0c2c921840b0d5a)) (q (ReplayFast.packedGroup 6 0xbbc6fb87a318c22dcc5a681c720a5025e00480610752017c04482d90d5a025c2e2865d0cbe052c3fc87830f863cdc030807b00fe01f44bb8bc3116a01944a385651b7e24748ed8932812f002403083a900be022416c807f00fa18b4319863b014225dc42d80970ff2041a04bc09700c201ec03f807d0f061f0c6dd88b506ee01944a385651b26247448f89588143002403083a910dd022603f807d20fe25dc319863110ce056448a406180120284044801d00c2028c885889680c300240508061005e18bc052c107130d028e00480a1020e25dc044c009003a01840048047014a362403c807d0112499c5e68fc4811301846c484bb239a00243718047014601fc03e8721091e022482940a5801201fc03c801d01f617b424c80631fb9028e05080610012028c08380a50c1625da052c637066e218c43340a381420184004802f0c16225c349801d0d5e0022050c0610ff2028c05280110f06028405387830151029e04e800881431b8c004807b00fe01e403e80a700ca15f40ad8ea51b9632843368e571c8e12fc1078f57014209dc16540ab8c62241a052c7f900221f0c3c180a5014e02a63178086814f3da443d40a58012027435e86e300f601fc4a3856510962472051c0a30012011c98340a38ff2028c00486ad11cd028e34387c30f0601ec03f80a3118a1b8c04580c91b2607a445840a380223d6403d88692496220a043c9b91eb222f2030c0870116018446b408791aa0024411854d017644ac46540618c5e2372025caf924ed00a60328ab4801300244c18009009600a4430404b80120182014c62f12ea056431889128013012c0548009011e021c014833f00f601fc03c8ef91f9a029c80940878052002403d807f00f201141d0808701462314443838f20323f440b6816f0db635349138ab2814700a404383a1008a01ec03f80790146228c1c490191fa205b40b786db1a9a042a051c029010e0e84022807b00fe01e41c59019014e3f42043c07b00fe229c47188d511120e4492587870e5a1c7c4098d9322764ab4468858b2542233a014c07b0052162c04391430146229c444924b24b64aa2051c0112286021c014858b00f601f4051886b015621a2051c0090052162c043914301460e841da807b014a221c1c7901106aa207a052c07b00fa30747bc86950d32075c0ee82d9211a225a051c07b00fa02cc424408780520ed48a188c511c60e844518389108601ec1aa9010805301f40528087005201e47e1816f1d9e028a043c0090162021c42b8591231a213a043c087001202c42c886db0c66054c49d40b190ce18cc4c340a782de028a052c02900121a1403c9265054642746c880c30ada340c35086a30d3e187c16c80a5018e029c0588fb70bf63f3a058c6d311c623141c488a2814f3f4c7ec8fa10a5a0f3a052c009018615f493280a382da2172014c009005242740048029054601ec03c825d126e097c05b80bf004e074c71c922f05b2187c05280a3014e17ec6ea8fa28147097c0e986eb00f601e47d8901b0146390c06f85e90b22042a053c25f03a61bac03d80791f56405c72186d30bd2042a052d021201a17ec80e4029801200a2051c857010f18cc4b040299baa2aba004c0b101b600a403c807f00fa3f0404380091fa24a94447400980fe00a403c80db01ba3f7c062869b010e3e7c0718fdb0012029c05180a502221b4c28e88e3118a24541c481330c62139206ed18d01b601e403f8029010e45447e88f9f01c63f6c29280de818b01fc014807901b637bc06240b18d36021c06d802916c201fc03c807d01623f02014c0e3010e1a6c06d8029022e0e1403c807d1bb245447de922700fa01e45578f9b1f8614ec06e8fbf0a5a037a08bc0db010e0e1408b927d04fd045e03c80db00fa3f1c0718fc3155e3764043869b070a3ef4088922701b900a6043869b21a6364406180e3010e1a6c06d807b00fe01e47d78fb11f520444369802911c623144aa892b0712159445187c90e5a3e9c7ac83351105044636980df12d216344aa40e38d3642ca043c3850d7a489c34d8087231a16a2043c11100fe01e406d8fdb00fa3f0412b8b61010e3f44071811d022d0446088834d02c9047603f80790da612ec7ef411781b601e403f8b6100fa3f041b38fd10d7a1a6c1c285ab1fb6217416780e302ce3f247d983ab11a2163c46a4111905218c441d410b92ee18bc4c340df919e250c1c588ac81b7036c04c80df02160444483862f121d0446318863512dd042e36d809900f601fc03e81fd02ca403c13b8dcc81c72454318898681bf0e1449780db05761b6c891809900f601fc06f88c512aa245449585650f9218d439689771eb207f444140df870a24bc06d82bb0db6448c04c80df01c62404318894e81c71b6c03d807f1b26163c3e4871f0e5a204407188a71eb24aa44368de51111038e03d807f1b261c7c40887c90e5a163c03e8dbb0c2a450c44340df80f601fc03e88d5128a032400590ed1b75036e36d80da81bb14ec35085b90a79036e0b783850d0a025c36840a981520e1404b8e18818f3ee47f085fb1fa9030e45b815e812f01fc03c807d0d7a1aec15d80c31bb2025c6f740c38576498c35d86bd01324ad40438261000e02fc24540a9966602a2059c84501571a6460e40a9903218dc0458834809725ec0254097916e4552025c9830096) (q (ReplayFast.packedGroup 6 0x19a433286850d1204c420c83e9026604d422b814704561844092c01d024a26720a3cda104d63662098c081021202a400186cb0262051c1f4844d0265051e08486870d0a1a24173801d026b3a541358ed082673a2c1358ec882633a241358ec4825f25cc98f410985862762001c2d30d0e1a1400182c9072d000e001821d1a360842070c6870d12198a001c0e102121a14161823504963bfc77b8003021b17dc08640e182121a14070899d025e3acc161824b1e5617ec32b8f3e825f042434280e1133a0b0c12581258cae373a070c0e1003a3a541178efe81c3042409282d30586075c11d87cb062201cc7598dc10cae038479f8e75052e032c4a6412585a6049416486850d0e0e5a095c04d0f6104a66ce8db50bf63712092c1090cda398a084c22b04460a74164822905aa04941108da91dfe042422f84df01510496344802704224a8c26680a923fa0c3a084ce831dfe01cc23e86d48207163c09540eb871e1de43ca880d21f604241d78615221e0a5c067859901c502a60758477015103ae092810301d618bc65d40eb825203ac41080a881d702a4079810301d604b6317899081d704b40978129015203cc90081030c7618bc5be88f301d630c2097ccc3024a04d2096d143015104ae2768930825302a4079882c81d70e3c16d86950b8e38d4893880d101e204c0ef81d90bc21dbc3f7874d0e9e1cc42fe911d01d625b41d883d90a560634004412581e602a60548125029a040a092c125105618bc65681290a9a3232094c1b1006e151c1244127a3f2067c1c58892824b05343c04123927a4572069c54f01a5048600d8174823f18d408ac115069504761bf86cf1da901268e08048822734747b0887d035503ce079808b231a38aa079c0f30db6373411790c481e7450c36d865b097603cc0458f3308ee4634886867121fa42dc958897b0226049c41e4113811e221207cc0110041035e01080f71a320b240f991ef0eba053205fc0212602022c06b85ad017e098468c40d781e607cc01080d701ee346416491ef0eba00d424140d783e617b41c28021006e0b245388467090500860108d1903e6095425c81128043008406b868726020bbc35e85730cfa36aa06bc02101ee27540798d1905923fac0f9846f0cfa19c42e8875d14da14f2010cfeb004217449808ac712a5008607b80212252035c07c8017174e45040a640f98042035c04581fb0d7a10242e780bf06ee19fc566815721d203e44ec81b281af008436d84d1029900861bb867f0b9e19c433e8d610d7a4c0407b808b0d0e466c1d2811d0d8e1b6c2b782cf00420e7409289d901ae0a0c2f385131771008602f8f19004104762e783770cfe466c5ba411b8c7a005208bc06524423582012c6bb081200940e14111822e382c6a0815902222b2a08bccd90c623522088c6331a91042e83a85b32051041e8d0810b18a2041c5a080a11f39042e7ca8c4d189e03cc545410781163e72069c5510015004e05d801309b2042c08880731136041c009808b01a61dcc2a78a1a81a701cc06941118026022c039889b0206153c52c8d228217137c00941078026022c0a5869100e6226c3ab4013817601cc44d8013006e041c6db810b0aa22b8431c8cee8217041c009814b0d2201cc44d810b00e6004c0838db7006e226c08d8bfe8217294c6298cbe820f004c01b807302961a4444d81070aa2042c191831682171a3408141079e5e35ba009c07302961a4444d86ad0eea108421d8e670a6a13f491d86028013002400940e380121f5a06fc00909e5037600488be81b7002470340c78012167a062c0090e71030e0048706816f002435c40b380121dea058c009237902ae004916c815313640c040a78c6a30ea052c0111631028e3198d58814307cc490409f8146359c0508ca7014a0f246ae877f013d02968a48d5d0116028c6b38d131aae28f44af853f1a69028e0518ad90c663592051d1491aba05648a483f51ab9028651e80a11ace0d544af86671a6a15146ab40a1814235742a785510a92344c6ab8d35025e485c0f38500814328f405080a30682359a051c54f0aa215246898d571a6a024c48140a19e6606c46b3409f8c6a339204bc09704d609b475d40979cf6099c73f40898d8a1b341e587ca810f17c400e862080ff1a647b7407d811623ba03cc07d14aa18bc3188079149901f61a189a480f70264355407982b22862030c0fd0085008619d8f0913390026010800900c218d448740618c5e0082004c0210c5e008403c863712c2217c00480610752017c05d854d006e248a03cc00900c20ea402f80790ff2029203cc0110f861e0c2c0802100f601fc043863700ca217c4a78a9b0aca1a244914021804201e403d807d130e018400483a900be041c3fc87831b7622f43e1896f00fe022c0328f4f12c1008600480610752017c03c807b00fa261c08387f90f0636ec45e82ef0f8625bc343801d00fe03ec04589611b26253c0ad8021004a4c1480a832103d501e600480610752017c04487e30eca041c0a589770d2202ec16c8079001243046db88fb0a9e24aa044c08905b2025c0558079801201841d4805f0d4e007403f807900fa1a1c2e7908d043e028435e82ef013e12348298fdd04ee2f1a050c009003a01fc03e919125a2414a04fc6bb0b9e027c749908d0d0e002403083a900be1a9c00e807f00fa) (ReplayFast.packedGroup 6 0xc3668c6704f616ec070402b805601240168055015201ae2a4806e80ab003400086cb0d9a1b1402a8063027200744e0406380021b2c36686890d1600fa02ac00d0002015409c8f8c80ab00ac024c00d0002000c332866d060a08b4044402b8056012434480010cca1a14335853703f10126344803181a602a2015c6cb0d8a170a006c00d0056000403a80010cca1a14344866b144a119429c402d80ea0002015ceff015200ac2298ef6805702a40a5801b80021a1c344875a801b1a1c342868909be13640548eff08323bcc00e83a68003000400d86cb0cd6135c0068a6f0ae90036001801b09be1b1432d923b009100060068049000215ac8e186de801b19940068bde8003000400d804900061b1432d84e318cd000600686690cca04243088685000236d46ce810d1b810006366801b001a04240248087098e112c00186cb0d0e1b14344868b0056138c26f84d712d60a142d6851d047206a4131827f02d200c4426802d1bfe270403180008063000c040402b801a19a433281090c2200ac001868500623b84774810d1d3500c600d84df009238ac28e800d0212033402a8ea91d4e23b4756402b805a00c40158e0d02d2379a02ac01b09ae112c34382c504c62aca006c003001a369402484c30036199433686c50d0a1a2432d84df09c61ef46c78dad021236741968315081e08f410087670ed6365453b8137015e3682006c0490986006c22580030d8a138c230865b0f7a00347828edd1c6203343d992c11d4e1c2c15591a910ea1dac736400d8036000c02a8e250092130c27186c50cb61ef476c8031089601ac381919f233a042474d8ad3001a083202ac0310092130c00d84e300061b1432d87bd08960334033870b01820152084c0030d8a006c32d82ab09c625ac02440c180061b1400d865b0556138c02484c301810156018801b09be19943368685065a01547598ea3051614443d483a904c6042202ac0310036112c16280cd00aa38ec3d98f0e80ab46a40668289057a0ea4131866d0cca0cb400d84df0d0a0154084c08f003a2d5a02ac2630036135c001823924ce378c133894b1d81006e00d81150212136402a401b8152006c08441158cca1a243428bb90cd602a408485390037117c00d4109815204240ab8db082131a1c33286850d1219ac20c84d9177204a429c812b1b1502be2178d8a80ab02a4343868908321d62024c6870cca1a14344866b015e015405480490a661d6432684188093015405480af0d0e1a2402484d9083204ca024c055015202bc099805500061a1c366868907b60d148e08049009a03160948dfc810f000c4a040558cd6199402a85330d12137c26b86870d0a047a02ac0030d8a196c02a82ad13b10156332866b0a6e118426b84df024a1a1c3428689026201547168f050a4a04bc084811507ee0cf40d88d0880ab1994335853700061b1432d8461024a02bc02a8e311dba033408487b3067a18247534055815e1184098819d0cca19ac29b84d709be112c02a80030d0e1a143448031010e38ec7748525025e0454066828b07ee019c685800b0e06164c062408788c204c4332866b0a6e135c26f80030d0e1a1434480871c4a1494097811507ee342406ec0730361021e057803108c204c40ce86650cd614dc26b84df08961b2c34386890d1603341458b5b0f520374385826309561bd404381210c3e3a3c2b785e3068d04c6332866b0a6e1a2426f86870d0a3c6c79c85df025d047e08f812e82531a143448bb90a3a01ba092c6650cd614dc77d8e29015e1a14344812502122ee40a28143089605c46ef8daf0e06467c98981611c990496343868909be136420c80a908b63bca057c6cb0cca1b1434286890cd636f46c785370a4a04240378d8b024a2ee405785c2824b01bc6c581090d0e1a1434484df025e36a409b8d950b6634f419e81b082131a143448a2509be0bd2057c1371b51025e00180971bb637441328dd6809b02a434480d30da9006e25b86cb0d9a1b1405481331ca2006c28e804d00de2702040c06f1c09018e70785f71bfd006e343868908c21ec2001c65700c6000c11582291b51000e04081090006111c040801b021202a43438685015e373c164899d0c3a2b8a057c147015e018c00e8dc0815f0204031810900061a144ce84470251020633486650c1a469c001810900c61b2c34386850d1208ac1118dc51b82366400e808107d210641738db0810300740318003021211cc6dc86870d0a31cc7588db11b42178c3158d7a80c7018c08486cb000602bc1f48081059204d2057c68705922aca031c1090152018c22a8f2a80c7042422f80a88037042405480030d0e19a433286890d16098c031801b046247041119225088a02ba031c263000604c409280631c1204d46d881090152055e22c8dc0826b042400180631c1202a4099c45f08b63c7a031c125021202a40998063015f02bc09a8e331b6904d622784571b6104ce6f98deb08ae361a092c22b046a04cc33286690c221a140928efe826708ac08480030cd219947c88446826304c413181350266055a0a5c4591de504ce08480a9029604cc22c8f1482af04d4795814b8536042400187eb004e096a09ac109015204d422b845102663c7a09ac1351b82051e11a8efe826b042422980a882670a6c08486890e92096a098c081021202a400186cb0d0e)))) (q (q (ReplayFast.packedGroup 6 0x9a434b91970db20ac4406876f0f0649a45e181d7048209949938ae6805300a46bf804b1bb900a660b83a903ee02f4577400195de00040218c6b0d7635fc04f804a800335fc6a280290072000460b40398d2e010c6358011168a0d641c582dd00721b6440688130f061cc41af83b1033e02ca01cc011168a0b740218c6b07161a5c2be855b12e2162c2cd80c50ede1e0c18082ff17860d7c0748039038205240a885710e7a13a405b87ef0b9a35ea062c59b0b32010c635838b0b621a5c4b88795101a0ec41d786d7019e0a3407140299a8a010c6358011168a35b406380cd15ee16445d9880d05b62dfc3b78783033e447407e8eed182e02cc1af40018aee0004014404b91de030460b804b018e21045a2833314990306062808e80972ecc0258c1701822932025c011018e35b45a2804b0b1e0c9c783895d101a204c0eb826f0f06234c573404b8a3a031c1d4801b0fa215f427e858b0ae2012c47740c1976644ac690851d018e35b41ac80c122762dfc406880f033e1dbc3e1874d00222d144b6911d1c0603f489f8eed003503365268d6d018e351457b88130e6220343c1876f06662d141d783b1033e033460b8c190fda49a4059826500362b9c1c280d0819b35b40638d4515ee204c39883b1033e0de4066801b01a335145748149263e161c89640cd82b60bac98f40c795de0ea40fb80c5810623ba025cb450292012c60b80c501062b9a062c26315dd012e635804b1082483c1378ae6818316c42c5859126420f346a240bd908201f2025c04b183102ce60b876f0de615f407e814922ba2bba057c011168900ae01580a8814f143c1a240a5992a03cc0528c85029a3152052c0a51929018693486f303ae0182052cc5901422a343198c5681471ab4078400180022a6a04fc001073d0276000909881370004852409780024c12044c00125bd021e0008ebc8103000474c407b8002390203ac0010cb101be63d802e80d700d405481ab021e05da017c02f00bd010e00089a8805f0754021802f0152044c4e680fd003a431a022c001036a1b9403d90a524723432021c0bd005e298c05480bd05a60df42a8803311fa03b2015c2e108a6117c7bd401b803625ec015806b13d900ae0158043003600440798b3880570044021804500562bca022c001003601bc02286db214a010c052404580de0c4400d83a90d7a011490082c9065646fa037c0430c6e004452f4043808601ae799801a809b0b6c1c787708087027c021899b003628ec02681dd21e2136c056404d809a006a021c043141e056451c862f1475010e3188a3a8057450c00dc09f005601ac02f806f0c6601bc03a80870102010c60281590035010e040807500d6004c3fc876f011249a40eb80e501f6010a044c081002201d40378b3902b246da043c07500de0d64317801b0107026406a85a4810318bc0374075800201d49828a7c80eb00ac547806b00e647e400988010e6249dc06788510fee42547f68191002a0a34037863f016101be03a806f00d6004c40087310fee42543ff871d0ff21e0c3b7807306221a3c0158c5f18122b548fc9277002a3fb40c882b3056a12cc0088083137209949344075800201bc9824049a4d20b74024406f80de356403a858700de00ac8e5801100c6317c1c28c0911d626e2031c00109ae004496f811720a2275c200806280eb000403a8719073e01bc03580130ff21dbc3e980730102356400880871372045c3c2814e810f01ac064854d17e1020603791aa80eb01bc040801100e9020e1c58bc306c2197c17282e302a21d0439f86f90166031c323805b0c0102061c2806b00261fe43b7926903ae0394015806b0102029c62e408180261fe43c1876f00e61a3c1c581270d8e1f3203ac06f00d601cc0158b3915fe232458c406f808e01aa015c09f002200ac037807516723014040804380d600746ac889b21ce39943fc80fd03ae1e0c02191b2810300ac03a8ad10056028c03ac63700ea07544cd4075825a01ac017807300de027c03a81d71cca18bc6044075858e014c670406f80d60274000806f04c60d640158d592376006a037c001005646ec0f6402b811601ac04f801d11b6023c0158911029a075c47b8e6514f100ae03588db002200aa035c06b19c618c46b1406b87e6356c0ac855e80c7000404c83790d7a162403186590105018e19288e9083d01561c7876d0ede42543ca861525920ec2026c0f31471012640087310ff21e0c95592770f362f0a01ec0cf016100b60008f52805746e44dc401b8c622aac5f280f919bd006616d838f0d2636cc2d987e4801b033c001c191016100060438685005601e4016800d00021b2c36686c50152012409c80031382114c22c8e0f00363832001c00d0002013400186cd007a0a0c13d80d100321b2c362812918ce170a026c233000100f6000800d009204e402a803d01a2026c03184d90099018e26c80c480ab000400680490272006436586cd0311012603180198056003400080030d9a1a1406c813b046601dc76680190506269404b82a704b500ae024800d000200ac09d86cb0d9a1b1402a806f09be4614054806b138101be024800d000200ac119813b0006199436686850d1219ac51280e10a660a0c13d84c5054e21fa02ac0010d0e1994344868b0cd6229468e8a9110a602a2024c00d000200ac119813b01b2) (q (ReplayFast.packedGroup 6 0x184027803a80e71a5497a9193101901c600a806f005600b40038031002600444dc808f029a3cdc011842300c20e2c16e85c50d2a040a037c06f0116002a037c06f00460ddc35e809d00d501be00a800700620e2c035800590822642000c005000101ae002807c80d3001403c4061800a267202fc00511dd0176002855280a300142ab4049800a3342023c005171501160028b208087001467d403f800a311201bc00519d900c60028c6e805b0014694402b800a35ca013c00519fd008e0028c20803b00145f54019800a299a00ac0051b09001e00280150dc603dc003809b11dd00560028aef000a1b8c0a687bf1b45004e0028da2801f1864054400b95de001601680190016161c0078035070a02641f480051d0e0a04118822f00550016016800f0032001401380e4800b003c018802d00160014200841300460064474825700f6029c39a400f803a0064037802300261fe43b78011002a003c07e86f314c5003e00c8015004602a4007811300160064037833d02322d8a00ec01d005a1af40078379013900760118015006d003e00c800b005a01bc007807102d5003e00580bb006a00740eb808f22560064037821d005a001420984dd00ee08e41588023003201bc00988010e62003c00a803715ae49dc4ff40399e52006a018c01900de1aa405d4005800a002c6cb84f909ee00b42c3803121ba00b4005817b200500c6016800b0b0e00646cb867900de00c404a8873042a01d411c8237067a3b32018c00b1b2e161c01684f909ee4372017c4f70035001601684d90016161c017800509f2365a017c1d7003b008c00a801900de004c3fc876f0022023c00e402d80321ab40a6800b003200540358ab2804f01bc03980b88033002c00c8041017500660118a2e801f008c007801503aa0062011c0a30015007601b926914c9003e1d9800b0146003c0288ab2801f0174005c00b008e0072005c00b001e00544f88831149e008c4ef838b005a003c02f40238d7a002c00a8a4f003a292c09f809f147d00665278a3f027e292a007c0150016322c011801c80170074023800b001e00542a7854d0a8602a402184df1a6d003e0ea805e80170074023800b003a0054691891b005e003c62680190dc2009c016c0730d1e0074131891703fe2e7437e84b3032201a2013cb67005a452a00cc00b0061003e005801d042e00c2005c01d195e137c00e80a1002a3134005804312e5002e0058015003a02845c88061002a00740508d23003208141c7868f08961ab479681d7004e1e4c1c9800e804f018400a801d0142348c00c8f2d037e075c102838f0d1e098c35685b30342202478387df001d007600e8061007e0c442da81d705f9007600e80610106004c3fc876f009200e40eb8045060603f42a78026808b004c3fc876f0072075c0309269008a1ab404781408073012401f89210071012602491a315890126009803f00c21ab4044863311ce041c024809717ed022690e8045007e1ab456088e7020e023c79b8a7b02362afa041c08314d618cc5c94083810629cc3198bba81070114030803f0b6a075c732854d011e0322022c08b007f2af42a780a909be005435680450a86153469b8a3f007e0402022c015010615345d5804518c5020e00a854d03aa28fa024c7f90ede0122030c011002a018404584d916390186008806103aa27da030c01101da00cc2a3854d0022005435688771646053401f805e80a3135c03740379502305200ac635002a018401b8051070a00d41d1805d01ba311c61c8c4111361fdc84a8083123e30f42c889571885020e35d8c43003616544ab405d800e017200ac03725720ea402f808301ba226c40087310fee425401b806100a200d4131862f121a336c5f48fed255649dc00a859b0b3201a606780688107018402886bd06ee247c0308051006a00dc3178cdb0a8e33aa030c1b10022018404181d70c5e26e403980130ff20db4285906a810718bc01b915680c3020c05480d300c2004c3fc80830152153c083801100a200dc1c287830ede01cc2c180890c6a2c54669812717c5020e028808d09be00dc31a88b280c3039c028403780a2020c09681b100261fe43b780370f060184028403780a206c404980370175024e26b80a90a9e18bc5fb408d859233da028c0510c5e18dc0ea89a2810315bc00d405180a2176c040876f0362004c31b801117de18bc5328af100922a0a040c7f9002606c2034c28d016101462ed824280970c4407f81e4808b0c441d4805e801f0ea41888d23001e0ac43ae40438d8606b402f81af2256034c054803f812603d201cc54f0151009e59a80a8800f001c1638053004e218c35d83bb25c1009e1bf82c70d7e25fc39383ca800f1afc1bf8007046208cc1e382d10c0e12ec3de40078dce1aec013800714421afc163837f07960d3c13f40278d821aec35e826307520eec08e83b9044a0abc046809904ee0c7c034923f246a480c3f9846d237e02ac2558448804703dc0da86e50b0601141638bbf007200d401f8e7900a20c3410d84e1251e223c01180271b860a540b4827c807f2bac1a881b50dca269c022802f00f900e6575837f042e160c0da83510dca269c008804509be00bc20c803f05ce0f1404040298a8202a2000c079000207546354001815e000404480c0800300041d48d7f182e07dc16e80291a8a) (ReplayFast.packedGroup 6 0x16c402a800b1c56000408580430111000e001802b00e5000e00980470016008c00b80550222111c001807b001e00bc0008f8900ca41ca001c01100c603245cc8d3f01da2bd469b8723000e02442f290cb00fa000a011c01700aa161c01c850700de19cc28a8513006e000423390011f1240a402e80cb031a1eec01f919f10a9005e02a8017002b161c01c806f0ce6144c2308014802f015401c858700de19cc0348513004e0056000802320e5003e0178014801b24d400b863500e9002631d8077002600641478007800e00444704007801a003c2fd85f50012171c16d86950be200943698315000e1fbc3dc852f00e1001e01c808d09d2002c031800709e200c40259006804b0034012880d05b61de400e8b4b00c50096004800d0d2a0b6c2e387ef0ede447407e808d0016018c2788024801b003c02c80670012171c16d86430c8a1a541c7800d12da022c01e858b0f2a1fbc274852900b601ac29b400f80ce002416d86430c8a003c87d87770069003e02f800f00c200a4038400f8012017c00785c705b61a540058063008a18043ea87db0fde1bfc290831c80bf002431e84d70c6a017a003c06309e213ac03080070a3e1484803408d80c213ac03840678c6e002631e80090026019a038c01d00c5002603882db0d2a023c2fc8209011a25b404982d70ea23d9c88e81db012a3c1c294819b01de4af4004872f09de1adc082409580e2023c04982d71eb9024e34a86450c8601c42fc808d12da0e3c16d8797101e0ec41d7861503220ad413782ff0eda1ba429480ef01b502361c7808c811f0e3c16d90fb011b1de43a6876f0f2e120201ec3b1007a0eba038c63b00e1022e5bf803d1e0d01c6009802b00ee267a02dc63b00e100f60c6803c801b1bfc3a688130f2e1b641d8800d075d00d62e382db071e1a5401a83190fca06443be874d0e3a1e5c30083af00b600f2038c0130072018c015801100ee00cc516899903ba196c15887e8808300dc2c385150ce601c201bc0410b0e05cc01b402fa30a00ba020c6bf0cde01ba010c02f0082008431789d0810700e404d407d84160a341f640038b8e01f40ec81df019e020c0ee82db0d32000c02c805b13121df438e85e10c01000e067800300f9020e0c882db0d3212cc2c9910f101a203c3b787ef0e9a44744b680df0e8e4a5203ec5c7071e0b6c34c895d0c2a1f9447c893116fe07640ee81df101a082c0c680cf0ede447406f9174807700ec03e408189ae2832025c4731be2020200bc01701062e3200bc0170095001609e8004803f005c00f4089802e0f3a041c01701fd01f6920800480f70714002407982a6001203bd201000901d600b89e480e7005c44240718df60012037d10d000901ae350800480d31a7c0024067802e31a2031c0170149018600b810680bf005c6214055802e0e82028c01713e1013e00b89ee8093005c4f9404788ee0012020c3550009006e3fd801a807f019c711805080731b6c002402f8f320012003c005006200bc28983fd00161acc0bc861f000d00de42e800480573ccc00240278b0e002c90d8bec80430cfc002401da31a001200cd1430009005e4bd8004802b005402780631f0900567c1806520d9004e0798005802a0012003c02f00a9001600b8013002e001402f81fd017e00e40e14005800e005c0108019000a007200cc017003200140134019802e00dc00c831100be00440154037802e00140244019802e0064002806b006d006601f8019000a011c1998068807f010402f80610716001401f406180d213b40398061211a173c749821f03ae0fbc037814d241e1434268814901fa048a020c005008d005e1ba8016806b0b6c34c8db280174634020803500150106020918d029901068c684d70082004a037c0050b1200fc01380110032017c0388589003a0e2c01d8587009213b42c1803700e601bc03040058c620012038c021001603e404b4001802a11dc000406f93aa004a02ac0310101000600a80010df619bc26b80f30db63ccc8918bbc80031b6c0a980f300aa0c4400080111e66165c0378071145a293c00f803313e228fc16d85910fca257478382051dd501c600781110086290202ad14300a901be1a8823e80ab3ccc07989cd00aa1b6c00784d70df619bc89180b480ab450c79989ce804b00bc01885148003137c0008b33216e000433381c5230a38046fd86a31ea203f436e897b002215fc2d8808b006601bc012800f027a27cc52980550909009601982db149e28b44f8911d0ede0092037c9cd001e273a000c08b00c2003c00040678896019a02ec44b00b90146225805080cb1154054406388b602a2027c44d0151011621380a880871514054401b82b6006a01dc57d003500c62bc801a805b1aec00d402b81e6035a004c0570011006600286330c6218bc00c804502b20002012c38f0f2a03ac1d840238a4e4002010c0110042005a003c00501ee001a00bc0070009005600280f1000f18bc0004005800a03c400b40058056010c0028065004a018c00b4005804a001c018801500460e2c002402b8c6a0002012c01701e2002a00bc01700160dd40094017802e006c0038031002a15f41c2802500be019401188eb1321005e037802b005a005c02f84d72009005e4c8807126020054037802b005a13b4003803105f6008405f8023071605345d3801700e6))) (q (ReplayFast.packedGroup 3 0x14fc004801509be013a004c02b09be291a003c00100060034015800b144e000403085c70012449c00a81dd09e2001c4cb401580123d8c8c1400f807201e401586350101000e01c80130056000c03c8001143e28b429f84df147d000e000800b001a0b6c00980190056287c5278051003e00248939219221e0fb40eb82b1101a204c102876f0e6208e488e83b11d9a03f40cf8155029201fc056800306f22d5451f400d80420064009802b1399002e0158032800f00b401d40038292006a000c00100722072000c01900820004001800100aa0054000800b09ae24d40be400389ae0032000c03900de161c33985130006) (q (ReplayFast.packedGroup 2 0x1fa4893804d0c5e1e7c0c884b3051a033c02b8085018500160028001104d001600581dd03ae000c003838f0056001402a8009010601b4029400980022682003c02b0002294a002c039010d000e023800100560122000c003000e18dc0158005000200740e640078006003c00185c700160034015800709d6) (ReplayFast.packedGroup 0 0x110026011c00c802b0002292401080070016000c000800512ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36366 : (runProg 6 (evenMask 217) (s36366,get4 s36366 0) p36366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h69 h75 h78 h79 h84 h104 h108 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s36366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R (R Z7263 u75 75) u116 116),(R u1 Z3 1)⟩,⟨Z910,(R Z4843 u12 12),Z910,Z910⟩,⟨Z1743,(R Z5558 u127 127),Z1743,Z1743⟩,⟨Z2637,Z6120,Z2637,Z2637⟩⟩,⟨⟨Z247,Z4307,(R Z7830 u116 116),Z247⟩,⟨(R Z1127 u118 118),Z5229,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1899,(R Z5662 u127 127),Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z6360,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,Z4523,Z460,Z460⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5753,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,(R (R Z6564 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z700 78),(R Z4714 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u126 Z1544 126),(R Z5453 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z5864 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,(R (R Z6846 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3998 u12 12),Z7396,(R u65 Z27 65)⟩,⟨Z969,(R Z4863 u12 12),Z969,Z969⟩,⟨Z1763,(R Z5582 u117 117),Z1763,Z1763⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6184 u75 75),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4366 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5254 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1963 104),Z5680,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3047 121),(R Z6412 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4574 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1374,Z5371,Z1374,Z1374⟩,⟨(R u44 Z2193 44),Z5777,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3388,(R Z6624 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z778,(R Z4779 u12 12),Z778,Z778⟩,⟨(R (R Z1602 u79 79) u127 127),Z5479,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2428,Z5982,Z2428,Z2428⟩,⟨Z3635,(R Z6916 u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4046 u12 12) u127 127),(R Z7594 u28 28),(R u65 Z64 65)⟩,⟨Z1023,(R Z4884 u12 12),Z1023,Z1023⟩,⟨Z1813,Z5603,Z1813,Z1813⟩,⟨Z2840,Z6236,Z2840,Z2840⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4415,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u120 Z1212 120),(R Z5273 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2019 71),(R Z5703 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z6458,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4618 u127 127),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1430,Z5401,Z1430,Z1430⟩,⟨(R u44 Z2244 44),Z5802,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3447,(R Z6712 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z4800 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z5510,Z1649,Z1649⟩,⟨(R u104 Z2500 104),(R Z6022 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3732,Z6976,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5201,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z1845 104),(R Z5631 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2947 57),Z6296,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4466 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1248 57),(R Z5297 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2074 104),(R Z5728 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6506,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4659 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5430 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5831 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R Z6796 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4822 u12 12) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5531 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2573 54),(R Z6064 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3800,Z7035,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R (R Z7290 u75 75) u116 116),(R u1 Z12 1)⟩,⟨Z932,(R (R Z4848 u12 12) u127 127),Z932,Z932⟩,⟨Z1750,(R Z5562 u117 117),Z1750,Z1750⟩,⟨Z2658,(R Z6132 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z271 u14 14),Z4319,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1135 7),Z5236,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5666,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6370,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4534,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1337,Z5354,Z1337,Z1337⟩,⟨(R u44 Z2140 44),Z5759,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3355,Z6576,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z704 78),(R Z4730 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1554,(R Z5460 u117 117),Z1554,Z1554⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5956,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3596,(R Z6854 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4007 u12 12),(R Z7459 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),(R Z4868 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1787,Z5588,Z1787,Z1787⟩,⟨(R u54 Z2729 54),(R (R Z6194 u28 28) u75 75),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z311 7),Z4382,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1172 71),Z5259,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5687,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z6422,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z512,(R Z4586 u127 127),Z512,Z512⟩,⟨(R Z1391 u75 75),(R Z5378 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2202,(R Z5784 u117 117),Z2202,Z2202⟩,⟨Z3415,Z6644,Z3415,Z3415⟩⟩,⟨⟨(R Z783 u12 12),(R Z4786 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1606,(R Z5487 u127 127),Z1606,Z1606⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5990 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3645,Z6923,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4199,Z7615,(R u65 Z68 65)⟩,⟨Z1032,(R Z4889 u12 12),Z1032,Z1032⟩,⟨Z1817,Z5608,Z1817,Z1817⟩,⟨(R Z2849 u56 56),Z6248,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4430,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5279,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u104 Z2057 104),Z5710,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3203 126),Z6466,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z5417 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2250 44),(R Z5807 u117 117),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3472,(R Z6729 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z4804 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,Z5514,Z1655,Z1655⟩,⟨(R u57 Z2512 57),(R Z6036 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3741,Z6986,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4255,(R Z7753 u28 28),(R Z164 u20 20)⟩,⟨(R u54 Z1080 54),Z5211,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5639 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2951 121),(R Z6312 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4478,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5302 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z3319,(R Z6526 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z683 78),(R Z4671 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1490,Z5434,Z1490,Z1490⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨Z3548,(R Z6816 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z895,(R Z4828 u12 12),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5538 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6072,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3825,(R Z7156 u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R Z7353 u28 28),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R Z4852 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1755,(R Z5568 u117 117),Z1755,Z1755⟩,⟨(R Z2663 u116 116),Z6148,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,Z4334,Z289,Z289⟩,⟨(R u7 Z1143 7),Z5241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,(R Z5671 u127 127),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6380,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4546,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2180,(R Z5764 u117 117),Z2180,Z2180⟩,⟨Z3373,(R Z6596 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4771 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,Z5467,Z1566,Z1566⟩,⟨Z2407,(R Z5964 u75 75),Z2407,Z2407⟩,⟨Z3613,Z6863,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4025 u12 12),(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R (R Z4872 u12 12) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,(R Z5594 u117 117),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6202 u75 75),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4391,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z5692 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6440,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z518 u12 12),Z4598,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 Z1422 84),Z5384,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2226,(R Z5792 u117 117),Z2226,Z2226⟩,⟨Z3425,Z6652,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z798 78),(R Z4790 u12 12),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨Z3661,Z6931,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,Z4221,(R Z7671 u116 116),Z87⟩,⟨Z1047,(R Z4896 u12 12),Z1047,Z1047⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨(R (R Z2877 u117 117) u127 127),Z6260,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4439,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z5286,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5715,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6486 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4643,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1438 84),Z5421,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2259 44),(R Z5816 u127 127),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3501,(R Z6757 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4809 u12 12) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5520 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6046,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,Z7003,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4270,Z7779,(R u84 Z183 84)⟩,⟨(R u54 Z1092 54),(R Z5218 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1879,(R (R Z5649 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6328,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4495,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z5739 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z6536 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z689 78),Z4685,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,(R Z5439 u117 117),Z1498,Z1498⟩,⟨Z2344,(R Z5846 u127 127),Z2344,Z2344⟩,⟨Z3566,(R Z6829 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u84 Z902 84),(R Z4832 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,Z5543,Z1723,Z1723⟩,⟨Z2613,Z6092,Z2613,Z2613⟩,⟨Z3837,(R Z7224 u75 75),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3983 u12 12),Z7364,(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z4857 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1759,(R Z5576 u127 127),Z1759,Z1759⟩,⟨Z2669,Z6168,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z293 78),Z4351,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1149 7),Z5249,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1951 104),Z5675,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3031 57),Z6404,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4562,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1363 u28 28),Z5365,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2187,Z5772,Z2187,Z2187⟩,⟨Z3382,Z6608,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R Z4775 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,Z5474,Z1581,Z1581⟩,⟨Z2418,Z5974,Z2418,Z2418⟩,⟨Z3619,(R Z6883 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u12 12),(R Z7588 u28 28),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4877 u12 12),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1797,Z5599,Z1797,Z1797⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6224 u75 75),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4405 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5268,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5697 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6448,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z586,(R Z4606 u117 117),Z586,Z586⟩,⟨Z1426,Z5391,Z1426,Z1426⟩,⟨(R (R Z2239 u75 75) u108 108),Z5797,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3441,(R Z6702 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z803,(R (R Z4795 u12 12) u117 117),Z803,Z803⟩,⟨Z1637,(R Z5502 u127 127),Z1637,Z1637⟩,⟨(R u104 Z2488 104),Z6006,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3718,Z6968,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4230,(R Z7710 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z4903 u12 12) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u44 Z1832 44),Z5623,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6272,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4451,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5291 u127 127),Z1235,Z1235⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5720,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6498,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4651,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,Z5425,Z1447,Z1447⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5824 u117 117),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3517,Z6772,Z3517,Z3517⟩⟩,⟨⟨Z873,(R Z4814 u12 12),Z873,Z873⟩,⟨(R u1 Z1674 1),Z5525,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),Z6056,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,Z7021,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4290,(R Z7801 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨Z1893,Z5657,Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6352,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4510 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,(R Z5336 u117 117),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z5745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,(R Z6548 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z693 78),(R Z4695 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5447,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2380 126),(R Z5856 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,(R Z6840 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z906 84),(R Z4838 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z5549,Z1734,Z1734⟩,⟨Z2626,(R Z6104 u75 75),Z2626,Z2626⟩,⟨Z3859,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R Z7265 u75 75),(R u1 Z5 1)⟩,⟨Z915,(R Z4844 u12 12),Z915,Z915⟩,⟨Z1744,Z5559,Z1744,Z1744⟩,⟨Z2651,Z6124,Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),(R Z4311 u127 127),Z7831,(R Z268 u14 14)⟩,⟨(R Z1128 u118 118),(R Z5231 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1902,Z5663,Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z6362 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4526,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5348 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5754,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z6568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z701 78),(R Z4715 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5454,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z5865 u117 117) u127 127),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3591,Z6848,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3999 u12 12),(R Z7413 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R (R Z4864 u12 12) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1764,(R (R Z5583 u117 117) u127 127),Z1764,Z1764⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6188 u75 75),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4367 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1965 104),Z5681,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3048 121),Z6414,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4575 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1388 u75 75),Z5373,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u44 Z2194 44),(R Z5778 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3390,Z6628,Z3390,Z3390⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z4780 u12 12) u117 117),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5480 u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2429,Z5984,Z2429,Z2429⟩,⟨Z3641,Z6919,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4047 u12 12) u127 127),(R (R Z7595 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z4885 u12 12) u117 117),Z1025,Z1025⟩,⟨Z1814,(R Z5604 u117 117),Z1814,Z1814⟩,⟨Z2842,Z6240,Z2842,Z2842⟩⟩,⟨⟨Z334,(R Z4418 u127 127),Z334,Z334⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5275,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2021 71),(R (R Z5704 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),Z6460,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4619 u127 127),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u84 Z1431 84),(R Z5404 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2245 44),(R Z5803 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3469,(R Z6721 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),(R Z4801 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1651,Z5511,Z1651,Z1651⟩,⟨(R Z2503 u108 108),(R Z6024 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3735,Z6979,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4249 u127 127),(R Z7740 u28 28),Z141⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨Z1848,Z5632,Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6300,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4467 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1253 57),Z5298,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5730,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6508,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4666,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5431,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5833 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,Z6799,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z891 84),(R Z4824 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),Z5532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6066,Z2576,Z2576⟩,⟨Z3805,(R Z7036 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨Z935,(R Z4849 u12 12),Z935,Z935⟩,⟨Z1752,Z5564,Z1752,Z1752⟩,⟨(R Z2660 u116 116),Z6136,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z272 u14 14),Z4322,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1137 7),Z5237,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5667,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6374,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z469,Z4535,Z469,Z469⟩,⟨Z1338,Z5356,Z1338,Z1338⟩,⟨(R u44 Z2151 44),(R Z5760 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z4731 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z5462,Z1557,Z1557⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3608,Z6856,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u12 12),(R Z7466 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z4869 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1788,Z5589,Z1788,Z1788⟩,⟨Z2735,(R (R Z6196 u28 28) u75 75),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),Z4386,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5688,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u127 127),Z6424,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4587 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u75 75),Z5380,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2204,(R (R Z5785 u117 117) u127 127),Z2204,Z2204⟩,⟨Z3420,(R Z6646 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z795 78),(R Z4787 u12 12),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1614,Z5488,Z1614,Z1614⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5992 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3647,Z6925,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R Z7616 u116 116),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z4890 u12 12) u117 117),Z1038,Z1038⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R Z2850 u56 56),Z6252,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4431,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z5280,Z1222,Z1222⟩,⟨(R u104 Z2058 104),Z5711,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3205 126),Z6468,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z615,Z4631,Z615,Z615⟩,⟨(R u84 Z1435 84),Z5418,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2253 44),Z5809,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3491,Z6741,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z847 65),(R Z4806 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,Z5515,Z1656,Z1656⟩,⟨(R u57 Z2518 57),Z6038,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R Z6992 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4259,(R (R Z7766 u28 28) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6316,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4486,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),(R Z5303 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z5734 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R Z6528 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z684 78),Z4674,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1495,Z5435,Z1495,Z1495⟩,⟨Z2336,(R Z5839 u117 117),Z2336,Z2336⟩,⟨Z3550,(R Z6819 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z897,(R Z4829 u12 12),Z897,Z897⟩,⟨(R u65 Z1704 65),Z5540,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6074,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3830,(R Z7181 u75 75),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R Z7356 u28 28),(R u1 Z18 1)⟩,⟨Z943,(R Z4853 u12 12),Z943,Z943⟩,⟨Z1756,Z5570,Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6160,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4342,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1145 7),(R Z5243 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,Z5672,Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z6392,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,Z4547,Z476,Z476⟩,⟨Z1355,(R Z5362 u127 127),Z1355,Z1355⟩,⟨(R Z2183 u108 108),(R Z5767 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4772 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z5469 u117 117),Z1574,Z1574⟩,⟨Z2409,Z5968,Z2409,Z2409⟩,⟨Z3614,Z6866,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4026 u12 12),(R Z7550 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z4874 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1793,Z5596,Z1793,Z1793⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6206 u75 75),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4394,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5264 u117 117),Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u116 116),(R Z6442 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z519,Z4599,Z519,Z519⟩,⟨Z1423,(R Z5386 u117 117),Z1423,Z1423⟩,⟨(R Z2236 u108 108),Z5794,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3427,Z6664,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z799 78),(R Z4792 u12 12),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5497,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z6000,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3663,Z6940,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4222,(R Z7676 u116 116),Z88⟩,⟨Z1049,(R (R Z4897 u12 12) u127 127),Z1049,Z1049⟩,⟨(R u44 Z1826 44),Z5618,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6264,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4442,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5287,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5716 u127 127),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3231,(R Z6488 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z623 u14 14),(R Z4646 u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1439,Z5422,Z1439,Z1439⟩,⟨(R u44 Z2263 44),Z5817,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3503,(R Z6761 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R Z4811 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z5522,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6048,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7008,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4274,(R Z7780 u116 116),(R u84 Z184 84)⟩,⟨Z1103,(R Z5221 u127 127),Z1103,Z1103⟩,⟨Z1883,(R Z5652 u127 127),Z1883,Z1883⟩,⟨(R u121 Z2956 121),Z6340,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4497 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5319,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z5741,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3324,(R Z6538 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z690 78),Z4686,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 Z1530 126),Z5441,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2345,(R Z5848 u117 117),Z2345,Z2345⟩,⟨Z3569,Z6832,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z903 84),(R Z4833 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,Z5544,Z1724,Z1724⟩,⟨Z2619,(R Z6094 u116 116),Z2619,Z2619⟩,⟨Z3841,(R (R Z7248 u28 28) u75 75),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3986 u12 12),Z7369,(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z4859 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1760,(R Z5577 u117 117),Z1760,Z1760⟩,⟨Z2674,(R Z6172 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R Z296 u69 69),(R Z4354 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1954 104),(R Z5676 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3033 57),Z6406,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,Z4565,Z481,Z481⟩,⟨(R Z1364 u28 28),Z5366,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2188 u108 108),(R Z5773 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3384,Z6618,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z4776 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨Z2420,Z5976,Z2420,Z2420⟩,⟨Z3620,(R Z6905 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4035 u12 12) u117 117),(R Z7589 u28 28),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4879 u12 12) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1799,Z5600,Z1799,Z1799⟩,⟨Z2825,(R (R Z6226 u75 75) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4406 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),Z5270,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5698 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6450,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z589,(R Z4607 u117 117),Z589,Z589⟩,⟨Z1427,(R Z5396 u127 127),Z1427,Z1427⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z5798 u117 117),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3443,(R Z6704 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z809 u79 79),(R Z4797 u12 12),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1638,(R (R Z5505 u117 117) u127 127),Z1638,Z1638⟩,⟨(R u104 Z2489 104),Z6008,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3725,(R Z6969 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R Z7716 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5196,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u44 Z1833 44),(R Z5624 u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6284,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4453 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2071 104),(R Z5721 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6500,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4654,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,Z5426,Z1461,Z1461⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3519,(R Z6783 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z881,(R Z4815 u12 12),Z881,Z881⟩,⟨(R u65 Z1689 65),Z5526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3792,Z7024,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4291,(R Z7815 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),Z5225,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1894,Z5658,Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6354,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4511 u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1288,Z5342,Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R Z5748 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,(R Z6558 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z695 78),Z4703,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1539 126),Z5448,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),(R Z5858 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3575,(R Z6841 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z907,(R Z4839 u12 12),Z907,Z907⟩,⟨Z1736,(R Z5550 u127 127),Z1736,Z1736⟩,⟨Z2632,Z6112,Z2632,Z2632⟩,⟨Z3860,(R (R Z7256 u28 28) u75 75),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R Z7275 u75 75),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4845 u12 12) u117 117),Z917,Z917⟩,⟨Z1746,Z5560,Z1746,Z1746⟩,⟨Z2656,Z6126,Z2656,Z2656⟩⟩,⟨⟨(R Z269 u14 14),Z4313,(R Z7832 u116 116),(R Z269 u14 14)⟩,⟨Z1129,(R Z5234 u127 127),Z1129,Z1129⟩,⟨Z1908,Z5664,Z1908,Z1908⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4530,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1328,Z5352,Z1328,Z1328⟩,⟨(R u121 Z2128 121),Z5755,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4718 u117 117) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5457,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2391 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3593,Z6849,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u12 12),(R Z7442 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z4866 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨(R u54 Z2722 54),(R Z6190 u75 75),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z309 7),Z4369,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R Z5257 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u118 118),Z5682,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),Z6416,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z486,Z4582,Z486,Z486⟩,⟨Z1389,Z5375,Z1389,Z1389⟩,⟨(R u44 Z2196 44),(R Z5779 u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3412,Z6632,Z3412,Z3412⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z4782 u12 12),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5483,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2432,Z5986,Z2432,Z2432⟩,⟨Z3642,Z6920,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4195,(R Z7596 u28 28),(R u65 Z66 65)⟩,⟨Z1027,(R Z4887 u12 12),Z1027,Z1027⟩,⟨Z1815,Z5606,Z1815,Z1815⟩,⟨Z2843,Z6244,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z335 7),(R Z4419 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),(R Z5276 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2022 71),(R Z5707 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),Z6462,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4623,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1432,Z5406,Z1432,Z1432⟩,⟨(R u44 Z2247 44),Z5805,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3470,Z6723,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z4802 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,Z5512,Z1653,Z1653⟩,⟨Z2507,Z6026,Z2507,Z2507⟩,⟨Z3737,(R Z6980 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4250 u127 127),(R Z7751 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,(R Z5204 u117 117),Z1077,Z1077⟩,⟨(R u104 Z1851 104),(R Z5634 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2949 121),Z6304,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4473,Z387,Z387⟩,⟨(R u57 Z1254 57),(R Z5299 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5731 u127 127),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3306 126),Z6512,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z681 78),Z4667,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1476,Z5432,Z1476,Z1476⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5834 u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R Z6808 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4825 u12 12) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z5534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),Z6068,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3823,(R Z7097 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7329,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4850 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1753,(R Z5565 u127 127),Z1753,Z1753⟩,⟨(R Z2661 u116 116),Z6138,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z4326,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1139 7),Z5238,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5668 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3018,Z6376,Z3018,Z3018⟩⟩,⟨⟨Z470,(R Z4537 u117 117),Z470,Z470⟩,⟨Z1339,Z5357,Z1339,Z1339⟩,⟨(R (R Z2161 u46 46) u58 58),Z5761,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4768 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,(R Z5463 u127 127),Z1559,Z1559⟩,⟨Z2402,Z5960,Z2402,Z2402⟩,⟨Z3610,Z6860,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u12 12),(R Z7472 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z4870 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1789,Z5591,Z1789,Z1789⟩,⟨(R Z2745 u61 61),(R Z6198 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4387,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z5689 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6426,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4590,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1393 u75 75),Z5382,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2207,(R Z5788 u127 127),Z2207,Z2207⟩,⟨Z3422,(R Z6648 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z796 78),(R Z4788 u12 12),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5490 u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5994,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3649,Z6926,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R Z7630 u116 116),(R u65 Z70 65)⟩,⟨Z1044,(R Z4892 u12 12),Z1044,Z1044⟩,⟨(R u44 Z1820 44),Z5611,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2857 120),(R Z6254 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4434,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1223 120),(R Z5281 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5712,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 Z3206 126),Z6472,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z618,(R Z4634 u117 117),Z618,Z618⟩,⟨Z1436,Z5419,Z1436,Z1436⟩,⟨(R u44 Z2254 44),(R Z5810 u127 127),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3498,(R Z6746 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R Z4807 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,(R Z5517 u117 117),Z1657,Z1657⟩,⟨(R u57 Z2524 57),Z6040,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,(R Z6995 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4263,Z7769,(R (R Z166 u12 12) u20 20)⟩,⟨Z1088,Z5214,Z1088,Z1088⟩,⟨Z1873,(R Z5642 u127 127),Z1873,Z1873⟩,⟨(R u121 Z2953 121),Z6318,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5305,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6532,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z686 78),Z4675,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1496,Z5436,Z1496,Z1496⟩,⟨Z2339,Z5841,Z2339,Z2339⟩,⟨Z3563,Z6822,Z3563,Z3563⟩⟩,⟨⟨Z899,(R Z4830 u12 12),Z899,Z899⟩,⟨Z1706,(R Z5541 u127 127),Z1706,Z1706⟩,⟨(R Z2611 u118 118),Z6076,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3833,(R Z7199 u75 75),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R (R Z7360 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),(R Z4854 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1757,(R Z5573 u117 117),Z1757,Z1757⟩,⟨Z2665,(R Z6162 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z291 78),Z4346,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1146 7),Z5247,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1934 54),Z5673,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3029 57),(R Z6394 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4551 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1358,Z5363,Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5768,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3376,Z6602,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4773 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5471,Z1579,Z1579⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3615,(R Z6867 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4027 u12 12),(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R (R Z4875 u12 12) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1794,(R Z5597 u127 127),Z1794,Z1794⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6208 u75 75),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1196,Z5266,Z1196,Z1196⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5694 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z3120 u108 108),(R Z6444 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z583,Z4602,Z583,Z583⟩,⟨Z1424,Z5388,Z1424,Z1424⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5795 u127 127),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3428,(R Z6668 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z800 78),(R Z4793 u12 12),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1633,(R Z5498 u127 127),Z1633,Z1633⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6002,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3710,(R Z6961 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4226,(R Z7688 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z4899 u12 12) u117 117),Z1051,Z1051⟩,⟨(R u44 Z1827 44),Z5619,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2913 120),Z6268,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5288 u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u104 Z2067 104),Z5718,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6492,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z625,(R Z4647 u127 127),Z625,Z625⟩,⟨(R u84 Z1440 84),Z5423,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5821,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3505,(R (R Z6762 u75 75) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z859,(R (R Z4812 u12 12) u127 127),Z859,Z859⟩,⟨(R u1 Z1666 1),Z5523,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3786,Z7019,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4278,(R Z7794 u116 116),(R u84 Z187 84)⟩,⟨Z1105,Z5222,Z1105,Z1105⟩,⟨Z1885,Z5653,Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z6342 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5320,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),(R Z5742 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,(R Z6540 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z691 78),Z4687,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u126 Z1533 126),Z5444,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2346,(R Z5852 u127 127),Z2346,Z2346⟩,⟨Z3570,(R Z6837 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z904 84),(R Z4836 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z5545,Z1726,Z1726⟩,⟨Z2620,(R Z6096 u116 116),Z2620,Z2620⟩,⟨Z3854,(R (R Z7250 u28 28) u75 75),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3990 u12 12),Z7380,(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R Z4861 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1761,Z5579,Z1761,Z1761⟩,⟨Z2680,(R Z6176 u75 75),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),Z4362,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5678,Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6408,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z482,Z4567,Z482,Z482⟩,⟨(R Z1365 u28 28),Z5367,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,Z5774,Z2189,Z2189⟩,⟨Z3385,Z6620,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R Z4777 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,Z5476,Z1590,Z1590⟩,⟨Z2425,Z5978,Z2425,Z2425⟩,⟨Z3632,(R Z6910 u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u12 12),(R Z7590 u28 28),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4882 u12 12) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1805,Z5601,Z1805,Z1805⟩,⟨Z2836,(R Z6230 u75 75),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R Z4407 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5271,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2016 71),Z5700,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6452,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z593 u75 75),Z4614,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u84 Z1428 84),Z5397,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2241 u75 75),Z5800,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3445,Z6708,Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R Z4798 u12 12) u127 127),Z811,Z811⟩,⟨Z1640,(R Z5508 u127 127),Z1640,Z1640⟩,⟨Z2490,Z6018,Z2490,Z2490⟩,⟨Z3727,Z6973,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4235,(R Z7735 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5197,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1834,Z5626,Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R Z6288 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4455 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),(R Z5294 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5723,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 Z3302 126),Z6502,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z644,Z4655,Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5427 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,(R Z5827 u127 127),Z2310,Z2310⟩,⟨Z3521,Z6786,Z3521,Z3521⟩⟩,⟨⟨Z882,(R Z4819 u12 12),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5528 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2564,Z6060,Z2564,Z2564⟩,⟨Z3795,(R Z7025 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4295,(R Z7817 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),Z5227,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1895,(R Z5659 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6356,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4514,Z440,Z440⟩,⟨Z1296,Z5343,Z1296,Z1296⟩,⟨(R u121 Z2121 121),(R (R Z5749 u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3333,(R Z6560 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z696 78),(R Z4706 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u126 Z1541 126),(R Z5450 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5859 u117 117) u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3577,(R Z6842 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z908,(R Z4840 u12 12),Z908,Z908⟩,⟨Z1740,Z5552,Z1740,Z1740⟩,⟨Z2634,Z6114,Z2634,Z2634⟩,⟨Z3861,(R Z7258 u75 75),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R (R Z7276 u75 75) u116 116),(R u1 Z7 1)⟩,⟨Z928,(R Z4847 u12 12),Z928,Z928⟩,⟨Z1749,Z5561,Z1749,Z1749⟩,⟨Z2657,Z6128,Z2657,Z2657⟩⟩,⟨⟨Z270,Z4315,(R Z7852 u116 116),Z270⟩,⟨(R u7 Z1132 7),Z5235,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1919 u69 69),Z5665,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6368,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4531,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1336,Z5353,Z1336,Z1336⟩,⟨Z2136,(R Z5757 u117 117),Z2136,Z2136⟩,⟨Z3353,Z6572,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4719 u117 117) u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5954,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3595,Z6853,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4006 u12 12),(R Z7444 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R (R Z4867 u12 12) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨(R u54 Z2723 54),(R Z6192 u75 75),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z310 7),Z4371,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z5686 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z490,Z4583,Z490,Z490⟩,⟨(R Z1390 u75 75),Z5376,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u44 Z2198 44),(R Z5782 u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3413,Z6642,Z3413,Z3413⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4783 u12 12) u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5484 u117 117),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2449 u79 79),Z5988,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3644,(R Z6922 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4197,Z7602,(R u65 Z67 65)⟩,⟨Z1030,(R (R Z4888 u12 12) u127 127),Z1030,Z1030⟩,⟨Z1816,(R Z5607 u127 127),Z1816,Z1816⟩,⟨(R Z2848 u56 56),Z6246,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5277,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2023 71),Z5708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3202 126),Z6464,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4627,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1433,(R Z5413 u117 117),Z1433,Z1433⟩,⟨(R u44 Z2248 44),(R Z5806 u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3471,Z6724,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4803 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,Z5513,Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z6028,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,Z6981,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4251 u127 127),(R (R Z7752 u28 28) u116 116),(R Z163 u12 12)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨(R u104 Z1857 104),Z5636,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2950 121),Z6308,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4474,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5301,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2078 104),Z5732,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z682 78),(R Z4670 u127 127),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1487,Z5433,Z1487,Z1487⟩,⟨(R Z2321 u61 61),(R Z5837 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3547,Z6811,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z894 84),(R Z4826 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),Z5535,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6070,Z2596,Z2596⟩,⟨Z3824,(R Z7130 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7337,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z4851 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1754,Z5566,Z1754,Z1754⟩,⟨(R Z2662 u116 116),Z6142,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),Z4330,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1141 7),Z5239,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5670,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),Z6378,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4539 u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1340,(R Z5359 u117 117),Z1340,Z1340⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨Z3372,(R Z6594 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4770 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z5466,Z1560,Z1560⟩,⟨Z2404,(R Z5962 u75 75),Z2404,Z2404⟩,⟨Z3612,(R Z6861 u116 116),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4022 u12 12),(R Z7477 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R Z4871 u12 12),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1790,Z5592,Z1790,Z1790⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6200 u75 75),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4390,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,Z5262,Z1177,Z1177⟩,⟨(R u7 Z1995 7),Z5691,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6428,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4594,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1421,Z5383,Z1421,Z1421⟩,⟨Z2215,Z5790,Z2215,Z2215⟩,⟨Z3424,Z6650,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z797 78),(R Z4789 u12 12),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5996,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3651,Z6929,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4219,Z7631,(R u65 Z71 65)⟩,⟨Z1046,(R (R Z4893 u12 12) u127 127),Z1046,Z1046⟩,⟨Z1821,(R Z5613 u117 117),Z1821,Z1821⟩,⟨(R u120 Z2858 120),(R Z6256 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4435,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z5284 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u104 Z2061 104),(R Z5713 u117 117),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3209 126),Z6484,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4635 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1437 84),Z5420,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2256 44),(R Z5812 u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3500,(R (R Z6754 u28 28) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R Z4808 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1658,Z5519,Z1658,Z1658⟩,⟨(R u121 Z2535 121),Z6044,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,Z7002,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4266,(R Z7774 u116 116),(R u84 Z181 84)⟩,⟨(R u54 Z1089 54),Z5216,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1874,(R Z5648 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2954 121),Z6324,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4494,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1274 121),(R Z5308 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),(R Z5737 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,(R Z6534 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z687 78),(R Z4679 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1497,Z5437,Z1497,Z1497⟩,⟨Z2342,(R Z5842 u127 127),Z2342,Z2342⟩,⟨Z3564,(R Z6827 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z901 84),(R Z4831 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R (R Z2612 u116 116) u118 118),Z6080,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3835,(R (R Z7217 u28 28) u75 75),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3982 u12 12),Z7363,(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R (R Z4855 u12 12) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1758,Z5575,Z1758,Z1758⟩,⟨Z2668,(R Z6164 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z292,Z4347,Z292,Z292⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1943 54),Z5674,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3030 57),Z6400,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4554,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1361,Z5364,Z1361,Z1361⟩,⟨(R Z2186 u108 108),(R Z5770 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3378,Z6604,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4774 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z5473,Z1580,Z1580⟩,⟨Z2415,Z5972,Z2415,Z2415⟩,⟨Z3616,(R Z6881 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u12 12),(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4876 u12 12),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1796,Z5598,Z1796,Z1796⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6212 u75 75),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4403,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R Z5267 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5696,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6446,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z584,Z4603,Z584,Z584⟩,⟨(R u84 Z1425 84),(R Z5389 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5796,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3430,Z6672,Z3430,Z3430⟩⟩,⟨⟨Z801,(R Z4794 u12 12),Z801,Z801⟩,⟨Z1634,(R Z5499 u117 117),Z1634,Z1634⟩,⟨(R u104 Z2482 104),Z6004,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3715,Z6962,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,Z7702,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R (R Z4900 u12 12) u117 117) u127 127),Z1054,Z1054⟩,⟨Z1828,(R Z5621 u117 117),Z1828,Z1828⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6270,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4447,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 Z1228 120),Z5290,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5719,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6496 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4650,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1443,Z5424,Z1443,Z1443⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5822 u127 127),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3506,(R Z6769 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z864,(R Z4813 u12 12),Z864,Z864⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6054,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,(R Z7020 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z189,Z4286,Z7800,Z189⟩,⟨Z1108,Z5223,Z1108,Z1108⟩,⟨Z1888,Z5654,Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6348,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5323 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R Z5743 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,(R Z6542 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z692 78),(R Z4691 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 Z1535 126),Z5445,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z5855,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R Z6839 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4837 u12 12) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R Z5547 u117 117),Z1729,Z1729⟩,⟨Z2623,Z6100,Z2623,Z2623⟩,⟨Z3858,(R (R Z7254 u28 28) u75 75),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3995 u12 12),(R Z7381 u116 116),(R u65 Z26 65)⟩,⟨Z961,(R Z4862 u12 12),Z961,Z961⟩,⟨Z1762,(R Z5580 u127 127),Z1762,Z1762⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6180 u75 75),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4363,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1961 104),(R Z5679 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3046 121),(R Z6410 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4571,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1372,(R Z5369 u117 117),Z1372,Z1372⟩,⟨(R u44 Z2191 44),(R Z5775 u117 117),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3386,(R Z6622 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z4778 u12 12),Z758,Z758⟩,⟨(R Z1600 u79 79),(R Z5477 u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2427,Z5980,Z2427,Z2427⟩,⟨Z3633,(R Z6911 u75 75),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4043 u12 12),(R Z7591 u28 28),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4883 u12 12),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1808,Z5602,Z1808,Z1808⟩,⟨Z2839,(R Z6232 u75 75),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z332 71),Z4414,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),Z5272,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2018 71),(R Z5701 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),(R Z6456 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4615,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u84 Z1429 84),(R Z5399 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2243 44),(R Z5801 u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3446,(R Z6710 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z4799 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1644,Z5509,Z1644,Z1644⟩,⟨(R u104 Z2495 104),Z6020,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3729,Z6975,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4239 u117 117),(R Z7738 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5200,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u44 Z1838 44),(R Z5628 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2946 57),Z6292,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4462,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5296,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5726,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3303 126),Z6504,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4658 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5429,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5828 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,(R Z6791 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z884,(R Z4820 u12 12),Z884,Z884⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2572 54),(R Z6062 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3799,Z7026,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4306,(R Z7821 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),Z5228,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1897,Z5661,Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6358,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z450,Z4518,Z450,Z450⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5344,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z5752 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,(R (R Z6562 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z699 78),(R Z4707 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5452,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2386 126),(R Z5862 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,(R Z6845 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z909,(R Z4842 u12 12),Z909,Z909⟩,⟨Z1741,Z5553,Z1741,Z1741⟩,⟨Z2635,Z6118,Z2635,Z2635⟩,⟨Z3862,(R Z7262 u75 75),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36366 ok36366)
