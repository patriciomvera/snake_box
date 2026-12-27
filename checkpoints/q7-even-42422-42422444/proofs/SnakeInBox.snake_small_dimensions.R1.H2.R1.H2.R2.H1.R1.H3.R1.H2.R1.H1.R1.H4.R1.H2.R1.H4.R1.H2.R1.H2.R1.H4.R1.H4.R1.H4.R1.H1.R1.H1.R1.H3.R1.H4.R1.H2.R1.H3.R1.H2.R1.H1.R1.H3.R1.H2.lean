import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s22862 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 8486529189186280128556) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1387137825643986964) (lf 1035953265466703956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 141302345490649) (lf 972878684514615316) (lf 141302345490649) (lf 141302345490649)) (lf 3457387)) (node (node (lf 5570207763) (lf 963870381587251254) (lf 5570207763) (lf 5570207763)) (node (lf 6644342851) (lf 1130517864806744072) (lf 6644342851) (lf 6644342851)) (node (lf 9224444023324234498218) (lf 882806693443436586) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 126452897726522)) (node (node (lf 14899470490) (lf 1008911876090232890) (lf 14899470490) (lf 14899470490)) (node (lf 129756332376260) (lf 1130514570432561222) (lf 129756332376260) (lf 129756332376260)) (lf 2007269) (lf 8855247886883911794712)) (node (node (lf 828759099600830600) (lf 8634040102376557953088) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48934106603545) (lf 7231916385199915925512) (lf 48934106603545) (lf 48934106603545)) (lf 3490073) (lf 8412526040109193527340))) (node (node (node (lf 4630683653) (lf 98961684119604) (lf 4630683653) (lf 4630683653)) (node (lf 1107986675685277862) (lf 8855464093750886432854) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15369789635) (lf 891809487940616214) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 10268876947) (lf 8855301946572114755638) (lf 10268876947) (lf 10268876947)) (node (lf 15369543875) (lf 1130514567077117972) (lf 15369543875) (lf 15369543875)) (node (lf 7584211051) (lf 909834889216999492) (lf 7584211051) (lf 7584211051)) (lf 136348502523976)) (node (node (lf 8338730055520019054755) (lf 123151745450042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223433) (lf 7305541231908302716936) (lf 6510223433) (lf 6510223433)) (lf 16577781943) (lf 963853888912834584)) (node (node (lf 26941055131661) (lf 8855464081656258527296) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426767385) (lf 8191237149027105013768) (lf 66526426767385) (lf 66526426767385)) (lf 3375413) (lf 94563637608492))) (node (node (node (lf 83572078723204) (lf 8855301945472603127860) (lf 83572078723204) (lf 83572078723204)) (node (lf 16711622837) (lf 8486529217773582450784) (lf 16711622837) (lf 16711622837)) (node (lf 15369543845) (lf 936845484885409824) (lf 15369543845) (lf 15369543845)) (lf 819738704125280280)) (node (node (lf 18143619768329) (lf 1080963973643927606) (lf 18143619768329) (lf 18143619768329)) (node (lf 40136939708425) (lf 1130534358689366042) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713616) (lf 8191327254005001420868) (lf 202317723713616) (lf 202317723713616)) (lf 1117012563684425818)) (node (node (lf 12148121765) (lf 1053965465221333050) (lf 12148121765) (lf 12148121765)) (node (lf 14698569923) (lf 882780298318888968) (lf 14698569923) (lf 14698569923)) (lf 2105595) (lf 8855301930079440338968)) (node (node (lf 11879702699) (lf 1035945568885194824) (lf 11879702699) (lf 11879702699)) (node (lf 1126021967331868874) (lf 76967961608204) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342663) (lf 8633941012189639344172))) (node (node (node (lf 1695903) (lf 1116991671688134708) (lf 1695903) (lf 1695903)) (node (lf 532535) (lf 1130480481410842632) (lf 532535) (lf 532535)) (node (lf 2040039) (lf 1071975465952673824) (lf 2040039) (lf 2040039)) (lf 1026915282100977708)) (node (node (lf 155037179789339) (lf 8855446061760190873654) (lf 155037179789339) (lf 155037179789339)) (node (lf 15772278987) (lf 1130534359494672422) (lf 15772278987) (lf 15772278987)) (lf 2023669) (lf 7895981166252251250712)) (node (node (lf 15503515811) (lf 1026926274868215872) (lf 15503515811) (lf 15503515811)) (node (lf 65426780905495) (lf 1071931485487104008) (lf 65426780905495) (lf 65426780905495)) (lf 1157561459784024256) (lf 8265105198911463276568)) (node (node (lf 132504104607917) (lf 1117024657037197384) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245099727) (lf 891794094777696276) (lf 122610245099727) (lf 122610245099727)) (lf 3490145) (lf 1053936877918912556)))) (node (node (node (node (lf 1335429) (lf 7084369478396991160372) (lf 1335429) (lf 1335429)) (node (lf 101716973625493) (lf 1053968763756265556) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709958062288) (lf 7969876226739257507860) (lf 123709958062288) (lf 123709958062288)) (lf 3342703)) (node (node (lf 14161191059) (lf 1035927976698921014) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 1130534357481406472) (lf 14161584323) (lf 14161584323)) (node (lf 16175177963) (lf 936849889374634032) (lf 16175177963) (lf 16175177963)) (lf 136348770959418)) (node (node (lf 1335331) (lf 1080969471201902650) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 1130517869235929162) (lf 14027448523) (lf 14027448523)) (lf 8121147495) (lf 819738699897421848)) (node (node (lf 1342130966025822242) (lf 8412697187890150195264) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 66526426882121) (lf 8191147077034557440008) (lf 66526426882121) (lf 66526426882121)) (lf 3162407) (lf 819749695013699628))) (node (node (node (lf 13221568645) (lf 1035926877187293236) (lf 13221568645) (lf 13221568645)) (node (lf 12416639157) (lf 8486511200076538052698) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 111063023042582) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 12147925125) (lf 1008906378532159542) (lf 12147925125) (lf 12147925125)) (node (lf 47833655337027) (lf 16443179030) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507192090855) (lf 1071964475802632260) (lf 132507192090855) (lf 132507192090855)) (lf 126452897726548)) (node (node (lf 55528894275619) (lf 131948912214074) (lf 55528894275619) (lf 55528894275619)) (node (lf 131956429430990) (lf 666607513118081032) (lf 131956429430990) (lf 131956429430990)) (lf 206716307161176) (lf 1035911484024504344)) (node (node (lf 1351106279510458380) (lf 9150620994035402981440) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 136904298930329) (lf 7969885227341442498568) (lf 136904298930329) (lf 136904298930329)) (lf 3522869) (lf 1026915279751823404))) (node (node (node (lf 1663115) (lf 981883680853655604) (lf 1663115) (lf 1663115)) (node (lf 16711622809) (lf 8634112177562782056544) (lf 16711622809) (lf 16711622809)) (node (lf 13208400242012121219142) (lf 114361557975072) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 963853892201398296)) (node (node (lf 48930482233353) (lf 8486466144289054965814) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933703852101) (lf 134701985955872) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194321) (lf 8781623065464292442182) (lf 16175194321) (lf 16175194321)) (lf 1117015861950873696)) (node (node (lf 15369412773) (lf 1053967664244621370) (lf 15369412773) (lf 15369412773)) (node (lf 46734814781461) (lf 999873890375352328) (lf 46734814781461) (lf 46734814781461)) (lf 2105581) (lf 1035911484024619032)) (node (node (lf 16040452267) (lf 1053962166686400584) (lf 16040452267) (lf 16040452267)) (node (lf 794715) (lf 972854491231813644) (lf 794715) (lf 794715)) (lf 3293515) (lf 963864884029227052))) (node (node (node (lf 270349) (lf 8855419039062914973748) (lf 270349) (lf 270349)) (node (lf 175926222913568) (lf 1130488177992351752) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355549855972) (lf 882806693040783396) (lf 136355549855972) (lf 136355549855972)) (lf 1008905281637974068)) (node (node (lf 120407194820755) (lf 8855464076158700388406) (lf 120407194820755) (lf 120407194820755)) (node (lf 129207314800843) (lf 1130517867088445482) (lf 129207314800843) (lf 129207314800843)) (lf 2056439) (lf 8633850929201975492632)) (node (node (lf 11879637157) (lf 1116998268757803072) (lf 11879637157) (lf 11879637157)) (node (lf 122610110882003) (lf 7969732104954111623176) (lf 122610110882003) (lf 122610110882003)) (lf 3293443) (lf 8634058094784834912280)) (node (node (lf 3691421747) (lf 1080981565829988436) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926708908190) (lf 6272640663966070390804) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424613) (lf 8486466138791496826924)))) (node (node (node (node (lf 1597575) (lf 8043600170231632674868) (lf 1597575) (lf 1597575)) (node (lf 9002857885867424645268) (lf 1117021358502264916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859683) (lf 101165404733462) (lf 1859683) (lf 1859683)) (lf 3457393)) (node (node (lf 1220629) (lf 864791188845625398) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 1130496974353940492) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 7674728336952530599984) (lf 16175177957) (lf 16175177957)) (lf 1035933476472012864)) (node (node (lf 3422871587) (lf 119852807815226) (lf 3422871587) (lf 3422871587)) (node (lf 13893198023) (lf 5460866824533992112136) (lf 13893198023) (lf 13893198023)) (lf 974935) (lf 8412535036313332006936)) (node (node (lf 129204361715875) (lf 9150566950839874437184) (lf 129204361715875) (lf 129204361715875)) (node (lf 66526963769429) (lf 936849886690279432) (lf 66526963769429) (lf 66526963769429)) (lf 3326247) (lf 8264961094718503436332))) (node (node (node (lf 13221666949) (lf 864790089333997620) (lf 13221666949) (lf 13221666949)) (node (lf 136902151184567) (lf 8634103167064992415834) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 1071964470836232214) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 1252030384833749010) (lf 1080963973643829302) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 127008023044291) (lf 138004682096662) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411994799) (lf 1071965575314260038) (lf 131407411994799) (lf 131407411994799)) (lf 981902375571374166)) (node (node (lf 55528894275589) (lf 1008926169741606970) (lf 55528894275589) (lf 55528894275589)) (node (lf 5704933443) (lf 7231790284410349322248) (lf 5704933443) (lf 5704933443)) (lf 16712130777) (lf 864774696171208728)) (node (node (lf 103915460059277) (lf 117653516222536) (lf 103915460059277) (lf 103915460059277)) (node (lf 1117015867454570648) (lf 8191291192222633558024) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3473723) (lf 1116987273641410604))) (node (node (node (lf 1417357) (lf 1116991671688036404) (lf 1417357) (lf 1417357)) (node (lf 12953559221) (lf 9150639026026098540640) (lf 12953559221) (lf 12953559221)) (node (lf 16040911047) (lf 936856480001851424) (lf 16040911047) (lf 16040911047)) (lf 1035911486239457304)) (node (node (lf 119309428007061) (lf 8265123229802647207990) (lf 119309428007061) (lf 119309428007061)) (node (lf 12101460473106039095364) (lf 138001863180320) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 17248952529) (lf 1080992562489983082)) (node (node (lf 125906229436549) (lf 1080990361923141690) (lf 125906229436549) (lf 125906229436549)) (node (lf 5704818709) (lf 792708304429383688) (lf 5704818709) (lf 5704818709)) (lf 909407) (lf 963853888913047576)) (node (node (lf 7583703085) (lf 1053965465221333064) (lf 7583703085) (lf 7583703085)) (node (lf 6510338139) (lf 891813890684928012) (lf 6510338139) (lf 6510338139)) (lf 3490133) (lf 1053936877918814252))) (node (node (node (lf 401417) (lf 8634085131775761973300) (lf 401417) (lf 401417)) (node (lf 1153027620096901296) (lf 1130496974085505032) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1630363545429098538) (lf 828759099599880230) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008906381149601846)) (node (node (lf 12684845197) (lf 9150620988537844842550) (lf 12684845197) (lf 12684845197)) (node (lf 15906513099) (lf 138001058758704) (lf 15906513099) (lf 15906513099)) (lf 2056419) (lf 7084360455804573614104)) (node (node (lf 1368201) (lf 1026926274868314176) (lf 1368201) (lf 1368201)) (node (lf 1108007568621101266) (lf 7305658325498614562824) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3514795) (lf 8634103130781108699160)) (node (node (lf 12282405043) (lf 1053962166686400596) (lf 12282405043) (lf 12282405043)) (node (lf 6510338129) (lf 7231916391796985692180) (lf 6510338129) (lf 6510338129)) (lf 3359079) (lf 8412697176895033917484)))) (node (node (node (node (lf 1597603) (lf 8855256909476329340980) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 9150566962934502342742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 765702099425329174) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 46730922074117) (lf 8265006136212335362102) (lf 46730922074117) (lf 46730922074117)) (node (lf 55530236715075) (lf 1130517865075179532) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676909) (lf 8191246178216592326704) (lf 15906676909) (lf 15906676909)) (lf 9060384840)) (node (node (lf 15235063971) (lf 128649974579258) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 6272523563778688778248) (lf 16040714439) (lf 16040714439)) (lf 7986667575) (lf 9150404799263056248856)) (node (node (lf 1053936882281627786) (lf 8855446067257749012544) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66526426865689) (lf 7305793433487435923464) (lf 66526426865689) (lf 66526426865689)) (lf 3391789) (lf 8855256905078282829868))) (node (node (node (lf 1368199) (lf 8265006135112823734324) (lf 1368199) (lf 1368199)) (node (lf 12953526453) (lf 8855473103149164445786) (lf 12953526453) (lf 12953526453)) (node (lf 195719848296484) (lf 7969876230037792391194) (lf 195719848296484) (lf 195719848296484)) (lf 3441023)) (node (node (lf 1253401) (lf 1008906378532257846) (lf 1253401) (lf 1253401)) (node (lf 1035945575865442438) (lf 1130512368456482842) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080995317645164718) (lf 7674737355146901635140) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1117010364392734806)) (node (node (lf 15369281699) (lf 1080983764853276730) (lf 15369281699) (lf 15369281699)) (node (lf 5839151123) (lf 8191020976244990836744) (lf 5839151123) (lf 5839151123)) (lf 16711884985) (lf 8265006119719660945432)) (node (node (lf 8707655931444491223180) (lf 131948912214088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521051) (lf 6124985642184786214924) (lf 6107521051) (lf 6107521051)) (lf 3473729) (lf 8043645201829859950636))) (node (node (node (lf 1302663) (lf 1026919677798547508) (lf 1302663) (lf 1302663)) (node (lf 1548469) (lf 8855491123045232099428) (lf 1548469) (lf 1548469)) (node (lf 16711999717) (lf 972886377069330464) (lf 16711999717) (lf 16711999717)) (lf 864785695515344940)) (node (node (lf 118759605084296) (lf 9150566945342316298294) (lf 118759605084296) (lf 118759605084296)) (node (lf 1663051) (lf 138004682096672) (lf 1663051) (lf 1663051)) (lf 811091) (lf 774702702684110872)) (node (node (lf 161635054706722) (lf 1117024657037197370) (lf 161635054706722) (lf 161635054706722)) (node (lf 52232775720983) (lf 909801896485847048) (lf 52232775720983) (lf 52232775720983)) (lf 17249018049) (lf 1035911484024717336)) (node (node (lf 12953460911) (lf 1117018059967332424) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195735) (lf 882786895388655636) (lf 123710025195735) (lf 123710025195735)) (lf 3490135) (lf 981879282807242796))) (node (node (node (lf 663601) (lf 9150666023434607001652) (lf 663601) (lf 663601)) (node (lf 1153027620096901296) (lf 138001058430984) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407411962027) (lf 999900283486847014) (lf 131407411962027) (lf 131407411962027)) (lf 105562176487482)) (node (node (lf 12617728140) (lf 105557948629050) (lf 12617728140) (lf 12617728140)) (node (lf 15906513093) (lf 138002669437008) (lf 15906513093) (lf 15906513093)) (lf 1859763) (lf 8043591147639215128600)) (node (node (lf 1351817) (lf 1116998268757901376) (lf 1351817) (lf 1351817)) (node (lf 1777753) (lf 7305676339897124077576) (lf 1777753) (lf 1777753)) (lf 3211543) (lf 7084360466799689891884)) (node (node (lf 12282388627) (lf 1035951066443415636) (lf 12282388627) (lf 12282388627)) (node (lf 6510288929) (lf 8781442893991406600212) (lf 6510288929) (lf 6510288929)) (lf 3539303) (lf 8486511174787770613804))))) (node (node (node (node (node (lf 1106053) (lf 8855464070661142249516) (lf 1106053) (lf 1106053)) (node (lf 169328347742228) (lf 1053967664244621396) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490641) (lf 1071957876316946452) (lf 141302345490641) (lf 141302345490641)) (lf 3539307)) (node (node (lf 1812127763) (lf 981884780365168694) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 1103500665089097736) (lf 5033746499) (lf 5033746499)) (node (lf 9224444023324234301610) (lf 936849888971980842) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 131950455947322)) (node (node (lf 4362346521) (lf 1026926274868150330) (lf 4362346521) (lf 4362346521)) (node (lf 129756332376204) (lf 1130517868967493702) (lf 129756332376204) (lf 129756332376204)) (lf 2007221) (lf 9150395792063801491480)) (node (node (lf 1400875) (lf 8855401031261475225664) (lf 1400875) (lf 1400875)) (node (lf 53332287348809) (lf 7305703361494888349704) (lf 53332287348809) (lf 53332287348809)) (lf 3162395) (lf 8855247897879028072492))) (node (node (node (lf 9463472261) (lf 981883680853540916) (lf 9463472261) (lf 9463472261)) (node (lf 135252279746726) (lf 8634112172065223917654) (lf 135252279746726) (lf 135252279746726)) (node (lf 15369789603) (lf 972874282441244694) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 12147925139) (lf 9150449851752004452406) (lf 12147925139) (lf 12147925139)) (node (lf 15369543813) (lf 1130534358286712852) (lf 15369543813) (lf 15369543813)) (node (lf 7584211047) (lf 936856486981271620) (lf 7584211047) (lf 7584211047)) (lf 117656804573268)) (node (node (lf 1351717) (lf 125351037141050) (lf 1351717) (lf 1351717)) (node (lf 7583965257) (lf 7453115184498247565320) (lf 7583965257) (lf 7583965257)) (lf 16577650871) (lf 981868287690752024)) (node (node (lf 24741897609229) (lf 9150611986836148224064) (lf 24741897609229) (lf 24741897609229)) (node (lf 136904298930391) (lf 8781532959386884407304) (lf 136904298930391) (lf 136904298930391)) (lf 3391797) (lf 963864884029112364))) (node (node (node (lf 1155211) (lf 9150449850652492824628) (lf 1155211) (lf 1155211)) (node (lf 12953526425) (lf 8634103170363527299168) (lf 12953526425) (lf 12953526425)) (node (lf 9003074083391570215076) (lf 972874282441244704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 83571943882776)) (node (node (lf 48930482233367) (lf 1116992771199762486) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933703852103) (lf 137999715434528) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713584) (lf 8781623064364780814404) (lf 202317723713584) (lf 202317723713584)) (lf 1026943869403299936)) (node (node (lf 11611185285) (lf 1080987063388209210) (lf 11611185285) (lf 11611185285)) (node (lf 14698569875) (lf 891787497707847688) (lf 14698569875) (lf 14698569875)) (lf 2056429) (lf 83568521445400)) (node (node (lf 11879702695) (lf 1053959967663112264) (lf 11879702695) (lf 11879702695)) (node (lf 1126021967331868826) (lf 792710503452639244) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457353) (lf 8855301941074556616748))) (node (node (node (lf 1695919) (lf 8486466143189543338036) (lf 1695919) (lf 1695919)) (node (lf 483383) (lf 1103463281693196296) (lf 483383) (lf 483383)) (node (lf 1974501) (lf 6272640672762163413028) (lf 1974501) (lf 1974501)) (lf 1053936879865249836)) (node (node (lf 10671579283) (lf 9150593966940080570422) (lf 10671579283) (lf 10671579283)) (node (lf 14698504387) (lf 1130500274902138922) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 8264916047727113371672)) (node (node (lf 12282355879) (lf 1035933474257174592) (lf 12282355879) (lf 12282355879)) (node (lf 103367511432038939215151174) (lf 6272631650169745866760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139) (lf 8412679151501408124952)) (node (node (lf 16174817457) (lf 1008923970718318676) (lf 16174817457) (lf 16174817457)) (node (lf 122610245099679) (lf 936830091722489876) (lf 122610245099679) (lf 122610245099679)) (lf 3514795) (lf 1080958476085788716)))) (node (node (node (node (lf 1597573) (lf 819754093060210740) (lf 1597573) (lf 1597573)) (node (lf 9002857885867424759972) (lf 1080990361923141716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752589668568) (lf 7674737328758622568468) (lf 140752589668568) (lf 140752589668568)) (lf 3375473)) (node (node (lf 12013756563) (lf 1053942375476838454) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 15906726117) (lf 972878686393663536) (lf 15906726117) (lf 15906726117)) (lf 105562176553024)) (node (node (lf 2617548835) (lf 1116998268757737530) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 1130525565817438282) (lf 14027448519) (lf 14027448519)) (lf 8121147479) (lf 819738700702728216)) (node (node (lf 1342130966965346338) (lf 8486484164185122619456) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 48934106505241) (lf 882806691161735176) (lf 48934106505241) (lf 48934106505241)) (lf 3211559) (lf 819749695819005996))) (node (node (node (lf 10000375941) (lf 1053941275965210676) (lf 10000375941) (lf 10000375941)) (node (lf 136901614297269) (lf 8634085152666482901082) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442819) (lf 118759604551702) (lf 15772442819) (lf 15772442819)) (lf 3539321)) (node (node (lf 810731505810817156) (lf 1026920777310076982) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 56630687899719) (lf 134703328296982) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090831) (lf 936857586492899398) (lf 132507192090831) (lf 132507192090831)) (lf 128651921014868)) (node (node (lf 29140078338053) (lf 136347495596090) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728595) (lf 666607513789169672) (lf 1728595) (lf 1728595)) (lf 25233924214) (lf 1053925882802421784)) (node (node (lf 1351106279510409228) (lf 8855491103254022799424) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 136354476007638) (lf 8191246156226359771144) (lf 136354476007638) (lf 136354476007638)) (lf 3359031) (lf 1035922479140782124))) (node (node (node (lf 1155085) (lf 1008905279020531764) (lf 1155085) (lf 1155085)) (node (lf 9150449853405433594008) (lf 8855473106447699329120) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13208400242012121219110) (lf 118759604551712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 981868290710913048)) (node (node (lf 10330573011789929414664) (lf 8634040096878999814198) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535120437257) (lf 138000520839200) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 8191327260602071187536) (lf 16175194289) (lf 16175194289)) (lf 1053967666190827620)) (node (node (lf 15369281669) (lf 1080989262411497530) (lf 15369281669) (lf 15369281669)) (node (lf 5973385285) (lf 828747002958528520) (lf 5973385285) (lf 5973385285)) (lf 2105533) (lf 1053925882802536472)) (node (node (lf 16040452263) (lf 1080983764853276744) (lf 16040452263) (lf 16040452263)) (node (lf 745557) (lf 828752500785184780) (lf 745557) (lf 745557)) (lf 3342667) (lf 981879282807144492))) (node (node (node (lf 401421) (lf 9150566944242804670516) (lf 401421) (lf 401421)) (node (lf 106115557171377) (lf 134699301470216) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 891813892295540772) (lf 1925227) (lf 1925227)) (lf 100064618414134)) (node (node (lf 981871590588432522) (lf 9150611981338590085174) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129207314768067) (lf 1130525563669954602) (lf 129207314768067) (lf 129207314768067)) (lf 2023651) (lf 8855211858086892765208)) (node (node (lf 1368229) (lf 963875879145603136) (lf 1368229) (lf 1368229)) (node (lf 122610110881991) (lf 6494001586253917896712) (lf 122610110881991) (lf 122610110881991)) (lf 3318163) (lf 8412724187497681911832)) (node (node (lf 3959857203) (lf 1117010363385823316) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926440472734) (lf 6494001592850987663380) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457381) (lf 8855401020266358947884)))) (node (node (node (node (lf 1597579) (lf 8264961099116549947444) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 1117024657037197396) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 12348293142) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 29138736029715) (lf 864791189650931766) (lf 29138736029715) (lf 29138736029715)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 7969876242132420296752) (lf 1974509) (lf 1974509)) (lf 1053947874981527616)) (node (node (lf 6644097059) (lf 123151745351738) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 630578716099051528) (lf 14966972619) (lf 14966972619)) (lf 974903) (lf 8486322012608304431128)) (node (node (lf 783720904639398026) (lf 8412724209487914467392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53332287332377) (lf 972878683709308936) (lf 53332287332377) (lf 53332287332377)) (lf 3195179) (lf 8412535047308448284716))) (node (node (node (lf 13221798021) (lf 864790090139303988) (lf 13221798021) (lf 13221798021)) (node (lf 12416639129) (lf 8855464095949909688410) (lf 12416639129) (lf 12416639129)) (node (lf 195719848542276) (lf 936857579513495574) (lf 195719848542276) (lf 195719848542276)) (lf 3359103)) (node (node (lf 1252047977019793426) (lf 1116992771199664182) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 963883583311200390) (lf 137999044313114) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080995317913796814) (lf 972891881070067792) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008923973335646294)) (node (node (lf 10773348923200854310916) (lf 1026940568519524410) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5704933395) (lf 7305577260705321746440) (lf 5704933395) (lf 5704933395)) (lf 16712130745) (lf 864774696976515096)) (node (node (lf 103915728511117) (lf 123151745450056) (lf 103915728511117) (lf 103915728511117)) (node (lf 136354476007576) (lf 8781587002582412951560) (lf 136354476007576) (lf 136354476007576)) (lf 3350935) (lf 864785691287486508))) (node (node (node (lf 1302667) (lf 963869282075836468) (lf 1302667) (lf 1302667)) (node (lf 12953559213) (lf 9150666047623862812768) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 972885277557686304) (lf 16040911015) (lf 16040911015)) (lf 1080947482513244184)) (node (node (lf 101165338624136) (lf 8486484158687564480566) (lf 101165338624136) (lf 101165338624136)) (node (lf 12101460469257547055112) (lf 138002265882656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16174948529) (lf 1117024658043895920)) (node (node (lf 8412526040113556504708) (lf 1117019159478976570) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12544182333624451366932) (lf 101164196823048) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 210014640652382) (lf 981868287690965016)) (node (node (lf 7583834161) (lf 1080987063388209224) (lf 7583834161) (lf 7583834161)) (node (lf 6510338135) (lf 909828289194442764) (lf 6510338135) (lf 6510338135)) (lf 3539285) (lf 1080958476085690412))) (node (node (node (lf 663561) (lf 8855446060660679245876) (lf 663561) (lf 663561)) (node (lf 140750441906360) (lf 1103478674856214536) (lf 140750441906360) (lf 140750441906360)) (node (lf 1630363545428901930) (lf 7969786164642314584102) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035927978913873974)) (node (node (lf 12684796045) (lf 8855491097756464660534) (lf 12684796045) (lf 12684796045)) (node (lf 14027415693) (lf 1103490772168654896) (lf 14027415693) (lf 14027415693)) (lf 2056403) (lf 810731500642664472)) (node (node (lf 11879620745) (lf 1035933474257272896) (lf 11879620745) (lf 11879620745)) (node (lf 1108004270019068102) (lf 7674593206973476683784) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3383707) (lf 8855464059666025971736)) (node (node (lf 12148170915) (lf 1080983764853276756) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018385) (lf 7305703368091958116372) (lf 53332690018385) (lf 53332690018385)) (lf 3408231) (lf 8855419034664868462636)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150404814656219037748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101167352135846) (lf 8486511197877514797142) (lf 101167352135846) (lf 101167352135846)) (node (lf 7181459523) (lf 882796790993436694) (lf 7181459523) (lf 7181459523)) (lf 3424627)) (node (node (lf 46732801155093) (lf 8412580088802280210486) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042021443) (lf 1130525561656688652) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941677) (lf 7969930285327948841008) (lf 1941677) (lf 1941677)) (lf 117656804573256)) (node (node (lf 11476983971) (lf 131948912115770) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 6493884492663606050824) (lf 16040845519) (lf 16040845519)) (lf 16712130775) (lf 864774695634288664)) (node (node (lf 1053937981793255562) (lf 9150593972437638709312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769417) (lf 7453367386077380771848) (lf 66526963769417) (lf 66526963769417)) (lf 3440941) (lf 9150404810258172526636))) (node (node (node (lf 1630343) (lf 8412580087702768582708) (lf 1630343) (lf 1630343)) (node (lf 106115288703129) (lf 8855491117547673960538) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906676963) (lf 101166210138144) (lf 15906676963) (lf 15906676963)) (lf 3473791)) (node (node (lf 18143619768341) (lf 1026920777310175286) (lf 18143619768341) (lf 18143619768341)) (node (lf 8486466157489704943750) (lf 1130514567479771162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1076488969238724782) (lf 7969885260326791331908) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035947770123173978)) (node (node (lf 99517413499043) (lf 1117012562409111610) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698602707) (lf 74768938352648) (lf 14698602707) (lf 14698602707)) (lf 9445854497302812229816) (lf 8412580072309605793816)) (node (node (lf 8707709976289488486540) (lf 136347495596104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (lf 3522881) (lf 8265006130714777223212))) (node (node (node (lf 1433735) (lf 1035926877187506228) (lf 1433735) (lf 1433735)) (node (lf 1548461) (lf 9150639029324633423974) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 999907975236206624) (lf 1892581) (lf 1892581)) (lf 94567060275244)) (node (node (lf 972878684850651272) (lf 8412724203990356328502) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 181425458995266) (lf 1130496975964553252) (lf 181425458995266) (lf 181425458995266)) (lf 811059) (lf 7084324427007554584600)) (node (node (lf 1324114369164140578) (lf 105558754000960) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48934106488855) (lf 936823494652723208) (lf 48934106488855) (lf 48934106488855)) (lf 17248952545) (lf 1053925882802634776)) (node (node (lf 132504104607919) (lf 1053968763756265544) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025195727) (lf 891794094777614356) (lf 123710025195727) (lf 123710025195727)) (lf 3244383) (lf 1008900880974118956))) (node (node (node (lf 1204243) (lf 864791188308705334) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 1130512367248523272) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 7969876236634862157862) (lf 131407411765419) (lf 131407411765419)) (lf 9060286522)) (node (node (lf 103364428988556) (lf 105558753935418) (lf 103364428988556) (lf 103364428988556)) (node (lf 14027366541) (lf 134704671424600) (lf 14027366541) (lf 14027366541)) (lf 1728691) (lf 8264952076524132401176)) (node (node (lf 1515697) (lf 8043744292016778559552) (lf 1515697) (lf 1515697)) (node (lf 53332287348821) (lf 7674611221371986198536) (lf 53332287348821) (lf 53332287348821)) (lf 3277079) (lf 810742495758942252)) (node (node (lf 29140480991253) (lf 1053965465221333076) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223393) (lf 882806691967041556) (lf 6510223393) (lf 6510223393)) (lf 3359083) (lf 8634085127377715462188))))) (node (node (node (node (node (lf 1138821) (lf 8855473077860397006892) (lf 1138821) (lf 1138821)) (node (lf 101716973740181) (lf 1080989262411497556) (lf 101716973740181) (lf 101716973740181)) (node (lf 141302345441489) (lf 7305793440084505690132) (lf 141302345441489) (lf 141302345441489)) (lf 3285391)) (node (node (lf 10403094675) (lf 1008906378532044854) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1130522262853320712) (lf 13356277955) (lf 13356277955)) (node (lf 9224435015574619766954) (lf 1071957877793341482) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 131950724382778)) (node (node (lf 53330676293657) (lf 1035933474257109050) (lf 53330676293657) (lf 53330676293657)) (node (lf 129755929673868) (lf 1103503967784779846) (lf 129755929673868) (lf 129755929673868)) (lf 2023543) (lf 819738698957897752)) (node (node (lf 58827831877675) (lf 9150548936441364922432) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769431) (lf 7674638242969750470664) (lf 66526963769431) (lf 66526963769431)) (lf 3293467) (lf 819749694074175532))) (node (node (node (lf 10000343173) (lf 1008905279020417076) (lf 10000343173) (lf 10000343173)) (node (lf 135252212596902) (lf 8855473100950141190230) (lf 135252212596902) (lf 135252212596902)) (node (lf 15772475619) (lf 107764488110102) (lf 15772475619) (lf 15772475619)) (lf 3449251)) (node (node (lf 10268876933) (lf 100061195862070) (lf 10268876933) (lf 10268876933)) (node (lf 125357547602052) (lf 16844587030) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960551) (lf 972885284000301124) (lf 7449960551) (lf 7449960551)) (lf 119855827861588)) (node (node (lf 29140078338083) (lf 126450682986554) (lf 29140078338083) (lf 29140078338083)) (node (lf 15101206735) (lf 7674476113383164837896) (lf 15101206735) (lf 15101206735)) (lf 1117028512710705334) (lf 1008889885857628184)) (node (node (lf 26941055082509) (lf 8634112159970596012096) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622509721) (lf 7453376393276635529224) (lf 123709622509721) (lf 123709622509721)) (lf 3424565) (lf 981879282807029804))) (node (node (node (lf 1269899) (lf 98961684234292) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 8855464099248444571744) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 107764488110112) (lf 1892455) (lf 1892455)) (lf 83571943997464)) (node (node (lf 48929945346057) (lf 8265105215404137693238) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120453641) (lf 137999849668640) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723467824) (lf 7969930297422576746566) (lf 202317723467824) (lf 202317723467824)) (lf 1035951068658057312)) (node (node (lf 15369347237) (lf 1117015860944044090) (lf 15369347237) (lf 15369347237)) (node (lf 5704933445) (lf 936823494652641288) (lf 5704933445) (lf 5704933445)) (lf 2056381) (lf 963853888912949272)) (node (node (lf 16040468655) (lf 1080981565829988424) (lf 16040468655) (lf 16040468655)) (node (lf 1126021967331803290) (lf 101164465258508) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490121) (lf 9150449846254446313516))) (node (node (node (lf 927837191354269830) (lf 8265123228703135580212) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1581121) (lf 1130484879457419272) (lf 1581121) (lf 1581121)) (node (lf 2040037) (lf 828755800930730020) (lf 2040037) (lf 2040037)) (lf 1116987274648551468)) (node (node (lf 14698143899) (lf 8486529194683838267446) (lf 14698143899) (lf 14698143899)) (node (lf 15772246211) (lf 138001058709546) (lf 15772246211) (lf 15772246211)) (lf 2007251) (lf 8412490000317058220056)) (node (node (lf 15503646887) (lf 1053947873035092032) (lf 15503646887) (lf 15503646887)) (node (lf 103367511405016791359471638) (lf 6493992579054663139336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227907) (lf 8855401009271242670104)) (node (node (lf 1080969475564880044) (lf 1035945568885194836) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008928926708973774) (lf 972858889278324756) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375461) (lf 1116987273641623596)))) (node (node (node (node (lf 1204359) (lf 819754093865517108) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759956) (lf 1117019159478976596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140752589668560) (lf 7969885233938512265236) (lf 140752589668560) (lf 140752589668560)) (lf 3408241)) (node (node (lf 14161240211) (lf 1080963973643714614) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 137998104789004) (lf 13624729795) (lf 13624729795)) (node (lf 1941739) (lf 1071957878195994672) (lf 1941739) (lf 1941739)) (lf 105562176651328)) (node (node (lf 2885984291) (lf 5637734458) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 1130525566220091472) (lf 14966989007) (lf 14966989007)) (lf 8121147447) (lf 7896026202248525037592)) (node (node (lf 129204361732267) (lf 8634058116775067467840) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426882073) (lf 891813890416492552) (lf 66526426882073) (lf 66526426882073)) (lf 3260711) (lf 7896026213243641315372))) (node (node (node (lf 13221601413) (lf 1080962874132086836) (lf 13221601413) (lf 13221601413)) (node (lf 12953526455) (lf 8855446081551400173658) (lf 12953526455) (lf 12953526455)) (node (lf 15772442787) (lf 122058139484182) (lf 15772442787) (lf 15772442787)) (lf 3187075)) (node (node (lf 47830433718291) (lf 1035927976699035702) (lf 47830433718291) (lf 47830433718291)) (node (lf 1468220762355195970) (lf 138002265882646) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 132507192090799) (lf 972886383511928902) (lf 132507192090799) (lf 132507192090799)) (lf 131950455947348)) (node (node (lf 55528894341157) (lf 1026938369496236090) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 6493920521460625080328) (lf 5839167571) (lf 5839167571)) (lf 206716307161176) (lf 1080947480969297944)) (node (node (lf 97318390292645) (lf 9150639008433912496192) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159866687640) (lf 7674755336560062316552) (lf 123159866687640) (lf 123159866687640)) (lf 3359035) (lf 1053936877918699564))) (node (node (node (lf 11610988677) (lf 1035926877187407924) (lf 11610988677) (lf 11610988677)) (node (lf 3959775259) (lf 9150621011627589025888) (lf 3959775259) (lf 3959775259)) (node (lf 13208400238163494748198) (lf 122058139484192) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1008889888475185176)) (node (node (lf 10330573015638421438472) (lf 8855401025763917086774) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933166948361) (lf 16443179040) (lf 48933166948361) (lf 48933166948361)) (lf 132507191877809) (lf 1080989263955099748)) (node (node (lf 99517413499013) (lf 1117018059967332410) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973385237) (lf 738665108095631368) (lf 5973385237) (lf 5973385237)) (lf 1941693) (lf 1080947480969412632)) (node (node (lf 1450033) (lf 1117012562409111624) (lf 1450033) (lf 1450033)) (node (lf 794709) (lf 828755799320117260) (lf 794709) (lf 794709)) (lf 3391829) (lf 1008900880974020652))) (node (node (node (lf 663565) (lf 8412724202890844700724) (lf 663565) (lf 663565)) (node (lf 141300197695665) (lf 137997836353544) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076604459) (lf 972878685588357156) (lf 61030076604459) (lf 61030076604459)) (lf 100064618512438)) (node (node (lf 10403094669) (lf 8634112154473037873206) (lf 10403094669) (lf 10403094669)) (node (lf 8634058124478159274122) (lf 1130534359763107882) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023635) (lf 9150359763266782461976)) (node (node (lf 1450151) (lf 981890277923520576) (lf 1450151) (lf 1450151)) (node (lf 135804653084887) (lf 828753600028393480) (lf 135804653084887) (lf 135804653084887)) (lf 3326211) (lf 8486511163792654336024)) (node (node (lf 3557187603) (lf 1026940568519524436) (lf 3557187603) (lf 3557187603)) (node (lf 1004422578034032798) (lf 7453232284685629177876) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3506533) (lf 9150548925446248644652)))) (node (node (node (node (lf 1335443) (lf 8412535051706494795828) (lf 1335443) (lf 1335443)) (node (lf 30239992635415) (lf 8486484176279750525014) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181475939) (lf 114354578259990) (lf 7181475939) (lf 7181475939)) (lf 3539313)) (node (node (lf 46730922074131) (lf 7896071254737473241142) (lf 46730922074131) (lf 46730922074131)) (node (lf 8338874188302428700867) (lf 134702523580428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 7674737344151785357360) (lf 16175177901) (lf 16175177901)) (lf 1080969472745799744)) (node (node (lf 11476967587) (lf 125351037042746) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 630578716770140168) (lf 16040714443) (lf 16040714443)) (lf 7986798679) (lf 8633895965198249279512)) (node (node (lf 8633859947400709554314) (lf 8486511185782886891584) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426865737) (lf 999900281473581064) (lf 66526426865737) (lf 66526426865737)) (lf 3244331) (lf 8486322023603420708908))) (node (node (node (lf 7231862348606289805445) (lf 7896071253637961613364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16711622839) (lf 9150612001129799385178) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542244) (lf 999907975236206614) (lf 195719848542244) (lf 195719848542244)) (lf 3383707)) (node (node (lf 10256777044238889312274) (lf 963870381587464246) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1035941177349128326) (lf 1130496975293464602) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317913796782) (lf 999917876880851032) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1026938371845161046)) (node (node (lf 11611185315) (lf 1035947767908483130) (lf 11611185315) (lf 11611185315)) (node (lf 6107619411) (lf 7674512142180183867400) (lf 6107619411) (lf 6107619411)) (lf 17249018041) (lf 7896071238244798824472)) (node (node (lf 6936768500368374268044) (lf 125351037141064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 8191327221019652587528) (lf 1794139) (lf 1794139)) (lf 3408193) (lf 864785692092792876))) (node (node (node (lf 1433739) (lf 981883680853753908) (lf 1433739) (lf 1433739)) (node (lf 1581245) (lf 8634112179761805312100) (lf 1581245) (lf 1581245)) (node (lf 9076870067985174806694) (lf 999906875724562464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116976279532273688)) (node (node (lf 118757524668552) (lf 8634058111277509328950) (lf 118757524668552) (lf 118757524668552)) (node (lf 12101460473106039095304) (lf 138002668584992) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9445818464107209818288) (lf 6641602569237720039448)) (node (node (lf 1368103) (lf 1080992560946430010) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 882780298318970888) (lf 1761367) (lf 1761367)) (lf 17249018097) (lf 1008889885857841176)) (node (node (lf 11879702701) (lf 1117015860944044104) (lf 11879702701) (lf 11879702701)) (node (lf 6376087639) (lf 972878683977744396) (lf 6376087639) (lf 6376087639)) (lf 3359063) (lf 1116987273641525292))) (node (node (node (lf 401441) (lf 9150593965840568942644) (lf 401441) (lf 401441)) (node (lf 140750441906352) (lf 1130500272620437512) (lf 140750441906352) (lf 140750441906352)) (node (lf 1630361895557480490) (lf 882806693175001126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116992772206690358)) (node (node (lf 10335977612) (lf 9150639002936354357302) (lf 10335977612) (lf 10335977612)) (node (lf 13624713357) (lf 1130517867491098672) (lf 13624713357) (lf 13624713357)) (lf 2056371) (lf 810731501447970840)) (node (node (lf 1450149) (lf 1053947873035190336) (lf 1450149) (lf 1450149)) (node (lf 1108007568621101254) (lf 7969741112153366380552) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3178773) (lf 8855491081263790243864)) (node (node (lf 12148170899) (lf 1117012562409111636) (lf 12148170899) (lf 12148170899)) (node (lf 53332690018337) (lf 7674638249566820237332) (lf 53332690018337) (lf 53332690018337)) (lf 3424615) (lf 9150566939844758159404)))) (node (node (node (node (lf 2483101701) (lf 864790088797077556) (lf 2483101701) (lf 2483101701)) (node (lf 1107986675685277862) (lf 9150593984532266614870) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504023779) (lf 101166881308694) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 46732801122309) (lf 8486367065097252634678) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042054213) (lf 137998641659924) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 8191327243009885143088) (lf 1957999) (lf 1957999)) (lf 119855827861576)) (node (node (lf 12013887651) (lf 136347495497786) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 828739306377019400) (lf 1712209) (lf 1712209)) (lf 16712130743) (lf 83567716024344)) (node (node (lf 1417261) (lf 8486529200181396406336) (lf 1417261) (lf 1417261)) (node (lf 53332287234073) (lf 7674728314962298044424) (lf 53332287234073) (lf 53332287234073)) (lf 3457325) (lf 864785690750566444))) (node (node (node (lf 1122313) (lf 8486367063997741006900) (lf 1122313) (lf 1122313)) (node (lf 136902151184565) (lf 9150639022727563657306) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789637) (lf 882802288551657504) (lf 15369789637) (lf 15369789637)) (lf 3506559)) (node (node (lf 13745439023113) (lf 1035927976699134006) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 1130517866014703642) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 7969903274725300846660) (lf 1974385) (lf 1974385)) (lf 1080983766396960858)) (node (node (lf 125905692565667) (lf 1026943867054456890) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134467) (lf 792708304429301768) (lf 14430134467) (lf 14430134467)) (lf 2056427) (lf 8486367048604578218008)) (node (node (lf 8707709974640019669132) (lf 1008923970718318664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245001371) (lf 6493920523659648335884) (lf 122610245001371) (lf 122610245001371)) (lf 3547567) (lf 8412580083304722071596))) (node (node (node (lf 1695879) (lf 1053941275965423668) (lf 1695879) (lf 1695879)) (node (lf 4362559543) (lf 9150666050922397696102) (lf 4362559543) (lf 4362559543)) (node (lf 16712081639) (lf 972891874627551264) (lf 16712081639) (lf 16712081639)) (lf 94567060373548)) (node (node (lf 1269787) (lf 8486511180285328752694) (lf 1269787) (lf 1269787)) (node (lf 181426532737090) (lf 1130500274633703462) (lf 181426532737090) (lf 181426532737090)) (lf 679987) (lf 774702703623634968)) (node (node (lf 1324114369164140578) (lf 963875879145504832) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 47834326425623) (lf 972852292208558088) (lf 47834326425623) (lf 47834326425623)) (lf 17248952513) (lf 1080947480969510936)) (node (node (lf 12953460909) (lf 1080990361923141704) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195679) (lf 972858889278242836) (lf 123710025195679) (lf 123710025195679)) (lf 3318163) (lf 1026915279752036396))) (node (node (node (lf 1543675923) (lf 100060390441014) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 1130514566271811592) (lf 5033730115) (lf 5033730115)) (node (lf 129207851638955) (lf 7969930279830390702118) (lf 129207851638955) (lf 129207851638955)) (lf 119855827861562)) (node (node (lf 12617678988) (lf 963875879145439290) (lf 12617678988) (lf 12617678988)) (node (lf 15906513037) (lf 138004682702958) (lf 15906513037) (lf 15906513037)) (lf 9224480056518695862450) (lf 8412526029114077249560)) (node (node (lf 1450121) (lf 8412679173491640680512) (lf 1450121) (lf 1450121)) (node (lf 48934106603593) (lf 8781415865796572561416) (lf 48934106603593) (lf 48934106603593)) (lf 3293463) (lf 810742496564248620)) (node (node (lf 169328347856932) (lf 1080987063388209236) (lf 169328347856932) (lf 169328347856932)) (node (lf 12986944728738332016672) (lf 891813891221798932) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391851) (lf 8855446056262632734764))))) (node (node (node (node (node (lf 1204357) (lf 819754092120686644) (lf 1204357) (lf 1204357)) (node (lf 103916265447589) (lf 1117018059967332436) (lf 103916265447589) (lf 103916265447589)) (node (lf 1153045214564909264) (lf 7674728321559367811092) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309935)) (node (node (lf 12013707411) (lf 1026920777309962294) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1130525561388253192) (lf 13624713411) (lf 13624713411)) (node (lf 9224444022773874507946) (lf 891813893100847152) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 136348502523962)) (node (node (lf 6510092321) (lf 1053947873035026490) (lf 6510092321) (lf 6510092321)) (node (lf 129756332327052) (lf 1130525565549002822) (lf 129756332327052) (lf 129756332327052)) (lf 991351) (lf 7084369463003828371480)) (node (node (lf 1342104577746755618) (lf 8265123235300205346880) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 53332287348761) (lf 7969786148149640167432) (lf 53332287348761) (lf 53332287348761)) (lf 3178789) (lf 7084369473998944649260))) (node (node (node (lf 11074084997) (lf 1026919677798334516) (lf 11074084997) (lf 11074084997)) (node (lf 106115288719541) (lf 8412724223781565628506) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 108863999754262) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 12147957909) (lf 981884780365283382) (lf 12147957909) (lf 12147957909)) (node (lf 1630279) (lf 138000520839190) (lf 1630279) (lf 1630279)) (node (lf 1648379043718709350) (lf 999906881764573252) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 123154362794068)) (node (node (lf 55528357404707) (lf 128649974677562) (lf 55528357404707) (lf 55528357404707)) (node (lf 16175079633) (lf 7969624018563054534664) (lf 16175079633) (lf 16175079633)) (lf 2039929) (lf 1026904284635545624)) (node (node (lf 1351106279510458404) (lf 8855473088855513284672) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 136903762043033) (lf 7674737322161552801800) (lf 136903762043033) (lf 136903762043033)) (lf 3473717) (lf 1008900880973905964))) (node (node (node (lf 1400971) (lf 963869282075738164) (lf 1400971) (lf 1400971)) (node (lf 136902151184537) (lf 9150612004428334268512) (lf 136902151184537) (lf 136902151184537)) (node (lf 61029808136231) (lf 108863999754272) (lf 61029808136231) (lf 61029808136231)) (lf 83571944095768)) (node (node (lf 18143619751945) (lf 8412679167994082541622) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166964745) (lf 138000118136864) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248952559) (lf 8191327255104513048646) (lf 17248952559) (lf 17248952559)) (lf 1080987064931844192)) (node (node (lf 12148056197) (lf 1035953265466703930) (lf 12148056197) (lf 12148056197)) (node (lf 5704933397) (lf 972852292208476168) (lf 5704933397) (lf 5704933397)) (lf 2105589) (lf 1008889885857742872)) (node (node (lf 11745452199) (lf 1117010363385823304) (lf 11745452199) (lf 11745452199)) (node (lf 1126020317460381850) (lf 909804095509102604) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195211) (lf 94563637723180))) (node (node (node (lf 106505) (lf 8412697181293080428596) (lf 106505) (lf 106505)) (node (lf 4362477601) (lf 137997836271624) (lf 4362477601) (lf 4362477601)) (node (lf 2040049) (lf 828759099465662500) (lf 2040049) (lf 2040049)) (lf 98965106786356)) (node (node (lf 14698111123) (lf 8634103147273783115830) (lf 14698111123) (lf 14698111123)) (node (lf 15772377291) (lf 1130514568553513002) (lf 15772377291) (lf 15772377291)) (lf 2007219) (lf 8486276976612030644248)) (node (node (lf 8486322024707295297670) (lf 1080969471201968192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215052822) (lf 828752500516749320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260675) (lf 9150548914451132366872)) (node (node (lf 1466419) (lf 1053959967663112276) (lf 1466419) (lf 1466419)) (node (lf 1008928926708973726) (lf 999880487445200916) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391845) (lf 8412679162496524402732)))) (node (node (node (node (lf 1335431) (lf 7896026217641687826484) (lf 1335431) (lf 1335431)) (node (lf 9002857884217955877012) (lf 1080992560946430036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589619408) (lf 8191246162823429537812) (lf 140752589619408) (lf 140752589619408)) (lf 3441009)) (node (node (lf 945853788618653843) (lf 1116992771199549494) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14161600707) (lf 1130493675819008012) (lf 14161600707) (lf 14161600707)) (node (lf 15906726061) (lf 7305793455477668479024) (lf 15906726061) (lf 15906726061)) (lf 963875882433953856)) (node (node (lf 2886000675) (lf 117653516124218) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 1130534362313244752) (lf 16040730831) (lf 16040730831)) (lf 974951) (lf 8264961083723387158552)) (node (node (lf 129204227498147) (lf 8855419045659984740416) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332287332425) (lf 909828288926007304) (lf 53332287332425) (lf 53332287332425)) (lf 3309863) (lf 8043600165833586163756))) (node (node (node (lf 11074183301) (lf 1116991671687921716) (lf 11074183301) (lf 11074183301)) (node (lf 106115288719513) (lf 9150593986731289870426) (lf 106115288719513) (lf 106115288719513)) (node (lf 8634112179769926238370) (lf 936856480001851414) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3219847)) (node (node (lf 47832447000599) (lf 1053942375476953142) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468229559387742274) (lf 138003205521430) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407411994831) (lf 999907981276201030) (lf 131407411994831) (lf 131407411994831)) (lf 136348502523988)) (node (node (lf 55528357404677) (lf 1035945568885194810) (lf 55528357404677) (lf 55528357404677)) (node (lf 6107603027) (lf 828743704423596040) (lf 6107603027) (lf 6107603027)) (lf 25233924184) (lf 1116976278525132824)) (node (node (lf 97318390292621) (lf 9150666030031676768320) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354006220952) (lf 7969930263337716285448) (lf 136354006220952) (lf 136354006220952)) (lf 3391803) (lf 1080958476085575724))) (node (node (node (lf 1155205) (lf 1080962874132201524) (lf 1155205) (lf 1155205)) (node (lf 1414162721943142426) (lf 8855491120846208843872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012120989734) (lf 891820483057057824) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 1026904286984699928)) (node (node (lf 119307280490633) (lf 9150548930943806783542) (lf 119307280490633) (lf 119307280490633)) (node (lf 48933703852041) (lf 16845832224) (lf 48933703852041) (lf 48933703852041)) (lf 16175177937) (lf 1117019160485757030)) (node (node (lf 125905692565637) (lf 1053968763756265530) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972254741) (lf 747672307484590088) (lf 48933972254741) (lf 48933972254741)) (lf 1153058959936815292) (lf 1116976278525247512)) (node (node (lf 62126769446957) (lf 1026943867054456904) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 828759097855049740) (lf 1826911) (lf 1826911)) (lf 3473749) (lf 1035922479140896812))) (node (node (node (lf 270345) (lf 8486511179185817124916) (lf 270345) (lf 270345)) (node (lf 106115490054320) (lf 1130494775062216712) (lf 106115490054320) (lf 106115490054320)) (node (lf 1630363545429098570) (lf 1071957877390688292) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 981884783385329718)) (node (node (lf 12684845205) (lf 8855473083357955145782) (lf 12684845205) (lf 12684845205)) (node (lf 14027415749) (lf 134702523875376) (lf 14027415749) (lf 14027415749)) (lf 2023603) (lf 810731499703140376)) (node (node (lf 1515687) (lf 1008911876090396736) (lf 1515687) (lf 1515687)) (node (lf 999917878962176198) (lf 7231871349203642138632) (lf 999917878962176198) (lf 999917878962176198)) (lf 3482023) (lf 9150593950447406153752)) (node (node (lf 3959873587) (lf 1035947767908483156) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 8781397857995132813332) (lf 1843297) (lf 1843297)) (lf 3539301) (lf 8265123224305089069100)))) (node (node (node (node (lf 1597587) (lf 8633895980591412068404) (lf 1597587) (lf 1597587)) (node (lf 3691307031) (lf 8855419057754612645974) (lf 3691307031) (lf 3691307031)) (node (lf 6778806339) (lf 118753161642006) (lf 6778806339) (lf 6778806339)) (lf 3359091)) (node (node (lf 46732801122323) (lf 8043645207327418089526) (lf 46732801122323) (lf 46732801122323)) (node (lf 1613893) (lf 1130512367516958732) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 7969885249331675054128) (lf 1941733) (lf 1941733)) (lf 1116998269764829248)) (node (node (lf 12013838499) (lf 126450682888250) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 6051162634893771505672) (lf 14966972615) (lf 14966972615)) (lf 7986798647) (lf 8855256894083166552088)) (node (node (lf 1053937981860438154) (lf 8634085138372831739968) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933972287513) (lf 1071957875511640072) (lf 48933972287513) (lf 48933972287513)) (lf 3309867) (lf 8633895976193365557292))) (node (node (node (lf 1122439) (lf 8043645206227906461748) (lf 1122439) (lf 1122439)) (node (lf 136901614297241) (lf 8634112174264247173210) (lf 136901614297241) (lf 136901614297241)) (node (lf 1603336999258325028) (lf 972891874627551254) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408255)) (node (node (lf 1252047979033059346) (lf 981884780365381686) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1035945575395639430) (lf 1130500273828397082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080995317913600174) (lf 1071975470918910040) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1080981567373705302)) (node (node (lf 12148056227) (lf 1053962166686400570) (lf 12148056227) (lf 12148056227)) (node (lf 5839151171) (lf 7969660047360073564168) (lf 5839151171) (lf 5839151171)) (lf 141303956054201) (lf 8043645190834743672856)) (node (node (lf 8707709976289488486564) (lf 128649974677576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376087579) (lf 8781623031379431981064) (lf 6376087579) (lf 6376087579)) (lf 3440961) (lf 7896071249239915102252))) (node (node (node (lf 1695883) (lf 1008905279020630068) (lf 1695883) (lf 1695883)) (node (lf 12685058221) (lf 8855473108646722584676) (lf 12685058221) (lf 12685058221)) (node (lf 16175128805) (lf 936857579513495584) (lf 16175128805) (lf 16175128805)) (lf 94567060160556)) (node (node (lf 118759605084308) (lf 8855419040162426601526) (lf 118759605084308) (lf 118759605084308)) (node (lf 12101460473106039078920) (lf 138003205521440) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 974899) (lf 6715389545532692463640)) (node (node (lf 161631833481250) (lf 1117021358502264890) (lf 161631833481250) (lf 161631833481250)) (node (lf 52232775721031) (lf 891787497707929608) (lf 52232775721031) (lf 52232775721031)) (lf 17249018081) (lf 1026904284635758616)) (node (node (lf 106114751783085) (lf 1080989262411497544) (lf 106114751783085) (lf 106114751783085)) (node (lf 1576312652513886294) (lf 101165002047508) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3408215) (lf 963864884029325356))) (node (node (node (lf 663585) (lf 8855464075059188760628) (lf 663585) (lf 663585)) (node (lf 140750441873584) (lf 134702523547656) (lf 140750441873584) (lf 140750441873584)) (node (lf 13355938164155175485482) (lf 972878685722574886) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1116992772475125814)) (node (node (lf 12617728148) (lf 9150666024534118629430) (lf 12617728148) (lf 12617728148)) (node (lf 15906463885) (lf 1103500667773452336) (lf 15906463885) (lf 15906463885)) (lf 1859795) (lf 7896017195049270280216)) (node (node (lf 1515685) (lf 1080969471202066496) (lf 1515685) (lf 1515685)) (node (lf 1108007568553951430) (lf 6494019600652427411464) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277077) (lf 810742494819418156)) (node (node (lf 12282388643) (lf 1026943867054456916) (lf 12282388643) (lf 12282388643)) (node (lf 6510288977) (lf 7969786154746709934100) (lf 6510288977) (lf 6510288977)) (lf 3457383) (lf 8412724198492798189612)))) (node (node (node (node (lf 2483200005) (lf 98960878813236) (lf 2483200005) (lf 2483200005)) (node (lf 135252279746738) (lf 8486529212276024311894) (lf 135252279746738) (lf 135252279746738)) (node (lf 15772459235) (lf 882802288551657494) (lf 15772459235) (lf 15772459235)) (lf 3375481)) (node (node (lf 10182981044251920580612) (lf 8633941017687197483062) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55531042021381) (lf 1103489670777962516) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856929895) (lf 891820490707484740) (lf 62129856929895) (lf 62129856929895)) (lf 123154362794056)) (node (node (lf 15235113123) (lf 119852807913530) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192777) (lf 7231754255613330292744) (lf 62128917192777) (lf 62128917192777)) (lf 16577781975) (lf 83568521330712)) (node (node (lf 26941055131685) (lf 8634103152771341254720) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769369) (lf 7969876220142187741192) (lf 66526963769369) (lf 66526963769369)) (lf 3522861) (lf 94562832302124))) (node (node (node (lf 4899151881) (lf 8633941016587685855284) (lf 4899151881) (lf 4899151881)) (node (lf 12416622745) (lf 9150666044325327929434) (lf 12416622745) (lf 12416622745)) (node (lf 15906676933) (lf 891809487940616224) (lf 15906676933) (lf 15906676933)) (lf 810731504870522904)) (node (node (lf 48929945346069) (lf 1053942375477051446) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964805) (lf 1130525562596212762) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 7969930296323065118788) (lf 62129856716849) (lf 62129856716849)) (lf 1117012563415990362)) (node (node (lf 125906229436579) (lf 1035951066443415610) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430134419) (lf 101164196741128) (lf 14430134419) (lf 14430134419)) (lf 2056411) (lf 8633941001194523066392)) (node (node (lf 8707709976289488437388) (lf 1026938369496236104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410684874907) (lf 828743704692031500) (lf 120410684874907) (lf 120410684874907)) (lf 3227975) (lf 8486367059599694495788))) (node (node (node (lf 1433759) (lf 1080962874132299828) (lf 1433759) (lf 1433759)) (node (lf 532539) (lf 9150666053121420951658) (lf 532539) (lf 532539)) (node (lf 1974503) (lf 999913472794427424) (lf 1974503) (lf 1974503)) (lf 963864887317676076)) (node (node (lf 155037179535378) (lf 8634085132875273601078) (lf 155037179535378) (lf 155037179535378)) (node (lf 14698537163) (lf 1130514568285077542) (lf 14698537163) (lf 14698537163)) (lf 1666396739890462770) (lf 774702704428941336)) (node (node (lf 12282290339) (lf 1008911876090298432) (lf 12282290339) (lf 12282290339)) (node (lf 52232641372183) (lf 999873890375434248) (lf 52232641372183) (lf 52232641372183)) (lf 17248821441) (lf 1116976278525345816)) (node (node (lf 16174686381) (lf 1080992560946430024) (lf 16174686381) (lf 16174686381)) (node (lf 123710025162911) (lf 101165002129428) (lf 123710025162911) (lf 123710025162911)) (lf 3342687) (lf 1035922479140995116))) (node (node (node (lf 1812111379) (lf 100061195747382) (lf 1812111379) (lf 1812111379)) (node (lf 5570601027) (lf 1103496267042521096) (lf 5570601027) (lf 5570601027)) (node (lf 9224444023324234498250) (lf 828759099868315690) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 119856096297018)) (node (node (lf 14966579355) (lf 981890277923356730) (lf 14966579355) (lf 14966579355)) (node (lf 15906414733) (lf 1103500669115629636) (lf 15906414733) (lf 15906414733)) (lf 2040053) (lf 8486313005409049673752)) (node (node (lf 1515657) (lf 8486466149786613104704) (lf 1515657) (lf 1515657)) (node (lf 66526426882133) (lf 828759097586614280) (lf 66526426882133) (lf 66526426882133)) (lf 3326231) (lf 8264952087519248678956)) (node (node (lf 169328347856916) (lf 1117015860944044116) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025179345) (lf 936849887495585812) (lf 123710025179345) (lf 123710025179345)) (lf 3441003) (lf 9150593961442522431532))))))
set_option maxRecDepth 524288 in
private def p22862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b4569467f81c22aec5608ab5035e019c545467d95622a8c57082171a5d18f607086159582154455f4597808a03ac006806487cb16141dbc30f0c790386038806f159605b4070424d8c2a16f42dd826881c3020c29f83b7153a093433f867d00e60384038806707ca165c03284f509d22a622cbc53f0a7a24dc27884e90616115449a84a50b2d2a760388d2500ce01bc5594a9983b234f455b43e58a7e13c4274853d15ea2c3c54c824d0aa224dc586846d094a2c2449a8cf906262a7422a40e18b0a0c3c31e807101060f94021853f076e2a94126867d00ca072c56e80e1154e220a070c0830b0a0c3c31e8071154a09341db853f07ca010c33e80650396038456e458580e601c457a817b15f1038610986110b1e17742c280e0956f352c6a641098a7e14f40844aaf84660872552cae30392062a54eca9d161118f629e81c50c792a5e5868551161d171e31785c6951b011c0e080648c3314fc29e84cb80920bb21dbc3b7010613d4274853d00de01c4033807315962acc1268a8d008618645578a9b152e2b4c56284cb044a2a9456c821708da222a557c30d062e2c0a30cc06f00ce01cc546804300e22b2c559824d01062abc54d861905e62b5254dc03915352abe1db8313155d186615384f109d214f4265845515a62b64562846d0c312ace56381af15192a6654c81af15d12abe03983b7061a0ee45844a9d809214fc29e82ed00222a6e0e1806495270c3418d8b0e899714f42654619888e253a0d7c1c1035d05a6024853f0a7a0c240b482ec8b2f05ec57e43b7876e165c0398b0d05e6019c54d4597876e0ee458543e580e2019c549418b8a7a011c0cd800f008e01920b4c01100c9020e29e805f00c22a74038806700e6020c55b8a8b157a0bcc31e8618816f2bac2a88aec810701bc0338a8d00e62b541798ad3010609f417d8ad0810701bc0338a8d00e62b541798ad3016e350456383e515b211b40388acb049a2a94041818b02d22b0a0c5c01d021a165c0c54619816e350454e845395762ad456043e588a602da084cb07161502de05b8d46820318c430c84de816f35140378a9d1566040410b803d016e2abc0848d42816f020c29f807315aa0ffc1f28355016e04262bd86050b1a04226a5c2611a95353629f8897912e098c47f4a9d953a3514037816f159d3526236806f158d348e0378ad888a7018402f853d08a612ea54ecd47007a2a740378d291595042602f80530a7a18440ab8109158d2a766a4805f00de019c54680ed035e2a7456380bd00fa184469180b09a9714fc12f88829a93085c6a3c06f15492a9e10b8aa68b8316cc2e041af808614f40d781968997071426584b69a8b01bc5624d41808e350256bc5b704d12abe56b8aae9a87020c0584d418a7a35022d7c6310b5d16de31185b69a83046c0e3819a8b2f165c00085698bba15a256bcad7154a03245334ad7818a030c5364aaf955e2b5c0608a848c7b133425b45718ae21742311c6250c4517662ec85e30c79173631885cc9a7707ac0ff4d3184ca14f46988d3a9a7f14f469889069a7b05ec10e4d3184c614f4676c25f113d235646a83cb117d2aee55d8ced09ea13a429e817b043e222c6988d3984c2241a55dcced0a7a15142a08d391a7a13d4274853d04c22aec4454d3d8a8a13d427485410a7a09c410f89071a7709844454d3984ea241a69bc32709a934d60f581fc9a67141c2954ced84c633b2698c5450a8209ca676c25f0a8a13d427485410a7a33b410f8273113d33b62a285410a7a33b444f817b04e933b627a84e9157705bc1124ab5956a11b455d4a6999da29a256dc4e904412a461878064951f2b6c5478a909a5f02f40584adb834a068456d4d2d8a7e14f453e8cf914f516b631a85ac952f14fc29e8cf9152d34ae68b852a951f067c5474d199a3214aa54bcb0305e62a5a693c4351a43137c69085e48313043c69381890b16164e31785929a5301d40388a6c8b7f18742df41098212066a693c10f02b134960378aca960f33e458345898c5a1622691c57b0c0a1632690c6350c2d15f6021804501f115ae2be810f02ae15ac2c745fd8c6217f2308c10f02ad15be2b786109a1b14fc3fbc04501d518ce68687f68ae315c431445738ae618ca68fc5090a51342668485ac9a3b07ac68dc52d1a3307fc68bc6210b4718c42d145738ae6187c2964d1584b2153a1b1c51505560d8a689c51d09fe1564118853a9a23141c29645ab8c6a16aa687c1e903fd34361e687dc9a17156427f82450a75186e30d84de8b0315c42c04d098c6a187a2eac6350ba9169631285a483b7076c0324d07802a005c2174d05823e07240ca4d0389e2138c6704d0183a6040c1344cff838e065267ec48d05ce0c0267dc553098218cc31a860a99f30124188828d05d933de281823904a2082a67ac2530a9d0466302857a822f045c08c84fc99e700ec18882b299e30c341944375838a12e21b7c37509da0dba677c4030a9d33b653e83bb150d0f9e185803b050a0ad21f2c3e700c20f92675c30b0651010601b804099d30c2c159413f82a204fc00d4ce7893613cc2728ce584b6153a671c4f309ca338612a854e99bf046c0c94cdd8a5610d466dc6210bcf18c42f34cd982ca088266bc6350c653356285838d0a59334e286852c99a3073c26241678236071c0b34ccf839e069a666c2ab05a1) (q (ReplayFast.packedGroup 6 0x8026c3c29d1b0b10542194d838a9209d26c0c2e7060916962d285bd15c32b840ff4b0189421054580846e9aff127c20c846e8377096c24d8051037529a6024804714d135f613881cd098535ee2de860e9af3105421a8aeb95d617ba5e6c1a5179935de0248045078935d62648328899f133c1944d73874635426b6c049008e18bc0218013000a12346b64487890a121c24484b89ae318842d18d3a9adf0e6404d8d1a98c7124c6314d6d854a0c126b5c4351ad317ac2d34d678086011407d4d6584aa15f2029c05700a601240228d5907d60f126b1c5a51a69358631085a31a69318e0248043064e0c0a60ccc19042e318a6afc5a90ba516c60c2824f08e217ec2d84d5d882a10d256ac50315a9356e19483029ab30124022833b078d355e12a80f89aab09541394d538a9a03e268ac5031a29354628d853a9a9f094c55643a78a360e9c2ac853a9a9b047408f84fc9a970a0c22382ae9a9301ac03a8b149a8f32941658cb29a8b04540c94027804e01026a1c4391a83336c2954d3f882a10da69ec0330c6134c655884709a5f130c696c56f0c4d34a61db80009a4f00ec1b7434f80420d3a692c48d0901022e04587f69a4700cc00d4d05892e110a67fc36b19f30c5c15c4cf383e209641064ce980a203f21bac31b06e9337e2098434978f112c591c5df0bc92c3e2098d26961b0ea42054b0b814e0832584c14104152c1e2ac854e94df0cec1e1455589fe15545374b038912153a580c43315f316f42ff4af584022bc626d843695d716a40fe4ae989f2110a573c2e715252b8e3108d3295c3136c2194adf852e33f256cc507083e0b9c1e08ad908fd2b762ad854e95b312741e7855295ab09442a74ad384a20832568c2e7078d2b3e1e783c29597107c23f4ac784b2157c1394ac585ce0f02561c55d03c609e2560c5010ad12afe2ae854e957b0a5c2194abb8846108400d4ab9839e06a255ac1eb049d2ace08a81949563188c2ff4aad83ba09c2553c6230a592a9620a8474954715341804aa1884a11fa54eca9b192e0b346474a9b85820b1c6494a9995322d640338bc6953301bc0348b2287c30f8419d83c0952f126c18240b1842e02c2549c33b07b20f02317c48b0c5d2a2e0e181589513014407c4453885a114a543c3b507d92a1612c820a95030c2c15a4a7d83e2082a53dc26b0a9d29e6246848494eb104c21b4a718a720eca537c4930a9d29b625c84b714d31094242463584f60ab2255c4ab00c918c630482a48c5f107c24242ed8912121206fc2ed01bd189626884cf0a9d187629c83ae869f0d3c04f40838106159a08bc11702a506e624781b6836b06e42a681b48c3712342a7461788820a92309c48f03751826145828909f9181e1048601805e02aa111c5230439086e10d84ef044517d603d8a688bd3189430d45e38c4a17d22dec6250bd1166631885988acb18742b245bb8b7a16ea2d4c5bd0b51167e2de859e8bc3178c2f045d18bc617422e2c5e30b8917ee30986008bef184c2fb45c38c26170a2f5c6130bd5137e31a84de8be318d42fd45df8c6a17c22d9c5b30c1117762d985de8adb177430345638c5e158a26fc61709bd00062b680008acf159c00045658aca00022b1c5630001299e6988d3e94cb011c6824a61808e33fa33fc03b19d1083e281820e890314f4240419b808e066a0c9c047032506560238194832f011c0cb467d808e337a0ccc04703310f0e29f83c2890b14f424243c58a7e0f121e3c53f078d0f0629f83c0856b00ec15a44438a02110a241c53d0905121e29e848688ff14f423f420d8a060832108c5030421082e281820a8a7713fc29d42b780760ada15cc03b05710ace01d82b28c7b0b6405b462d80f634b230ac28d19e5059e01c81668c0b01ec54345cb80f62a122cec07b1501165e03d8a7c8b1f01ec53d458d80f629d22c2c07b14e1160e03d8a6e8af701ec533457780f629922b5c2fd0a9d15a624b854e88a710ac00d43e58b4e184c2ce42bb84a606da13bc03b057509be13b854b04dd0ede2d985ca85db18b42c141af861e0c0a05bc0b7035e2bc403a8ace835f02dc0bf81ae838700042b4858e835f01ec6948a748213011407f810882bb01ec53c40b782fa2aec03d8a7d14da02dc544846d14e206bc0ae40b7876e02da0b4c029008105760348a6082130c3403240eb8216055a070c1d900c902de03d8a6d00ee2a0205ac17b04e5020e302857680f701ec0378071159501ee1f2808302d201ec6a081c30b2e114c0248a9a80f705a407080830a7e14f405b807b009233e41768ab9002e03aa03dc0b707ca05a455d80830a7e161402280eb0b2e003400b807b010a070408483ed06aa15ac30a846d15be2c045568aa1021e085c05e80b50af618142c6815d088a0ad230ac61515cd15ae5588aed15c2085c2b5867c8213070469186150aa2042230acd491575161607080831572114c01d8a8c816f05a429f8083016e0fb41f482a709d213cc1b983ff0b0902de1f2816901c2020c29f853d016e012417680171a1a185205bc3e502d22aec041863d0b2e070405b45978a7e165a229c0e108a505a6039816900c6015c0708abb010614fc29e830d15260c4c55e8b0901d611b400a819b15d105a61f2807300c6020c33f8169152d19fe1f2806300ae2aec041853f0a7a19fc0758015033602de03780b715b2) (ReplayFast.packedGroup 6 0xa941ca8663195a118c22d817b0d8e325c25f84b91991198e01d80371b9201cc5c6446d86420fa40088003054a0174321846d099f118c194446d8d9200ec6558dc9099e33121f4c3e9007600dc599846d00e6302a2bbc3cb0c9511b601b803b07d22ccc6078bdb08da0ffc60680d5018a0b3460285770c9218161be86468aef0f64302446d86420fa418e805d0c861b24194846308be1b0c362846d099f0e54353446d8c861b2428485290c4e170c168829d0d4d0fa61f482c1165a198c26780370aee11b25f2c44708be1b12331c2c50cc52f7610b8670966f01c45fa4b2d87d20b0416382c5165a2cdc331803707fe30245ee8be501aa03046cd801100062ce622d82a4965b2cb459bc06f17cd2cb61ec866307fe3024302c2fb1b8e03d21f4c0370c0a0fa432183a317e22cda1f4c037167218145968c9b18e60fa264dc037074a0352639c0370d9f1b3c5954b2d806e2cb45f8c2c3057e2cd4598803716d32cac17d8b1180d22c42596c037166e2cb41ff83e987d22caa596c03707662cda302c03716722da430286431b7a0ec459b4605806e2ca459580c30c0a2cda089c17b16590446089811109bd2f8e26f861e8187030c1ad864896d300dc5958037167203546ed803701aa18161ff83e980ee2cd2190c03707de0c8430283e9165600dc59a83ef0d9f00dc02e832909a6181e03a8b2c87d3181c1f786430c0a00ec01b83e9171a37245d4460787de377a1f4c64307d218143678be317e2190c1d98037001a181c5b44bf197c6190c302803707662e4a5f1c3210c0a017401c803717e22e445b683290ada2f8c5cb4bf181a21b3c302803702ee2da2367c05d0c0a1b3c194864309a62fc46e48bf9824600e401b818097e700340018d1501552fc602e86050d9e0ca42b6864307d200e401b8bb716ea2f8e223845f1b45171629782d70b8a18a2367c3210c8600dc36783e9175d1b3e01b832117722e42302c6431baa18146e4832117c60b1c3678bef8a5e18a42f083fd80de0ff22e3c5c70b152fb60bd8c9a8d9f2f8c1638dd506420174367832902f62fa60388c9a8d9f2f8c16382c10642190c008800308be1b3c5f48dbb17d732fc2b68cc297d30b1c01c844718fa134c01c807118e52f8e32183e90642017401d8cc50652134c0388c969777117c1944bb98c86372254fc5a304051816190805d0076181460583290076302c54cc4d300e22fca302c3210c0a0b04267846d0cc701bc5f144cf8022000c28082a5153d11b602e83290ada133c23684d3094f01c45f8446d89a612f417782fb0c4a11b412d84a688db00e45f58bb904b600e45f78bed00b6003c0c9848317d206842368662894f129c0388bf8894f00dc54c844700b6003c14184a708d611b40ca80671775377e32183e89bbb30940608c449bb7190c1d54dd99956328e1608ca29bab0c846e88dd51baf01bc62446178022000c30b4dd580ba0ca41608011000636ec6e9c06f1889374601d8dcf80de311a6e6c5070aa51abe173847e87d30e6c1c786ae877b0ef41f44dcb893601441834dc981a20eca16dc28305b5371e02c800d0fed371600880031b77118c152460580ba016401b853f07d218126d9c5a303f9366620984329ae335c42974d75825a10e2321cd990c8614e46ba803b006e00440018db3171a172434d4db3806e004400182c5057a36ca6dbc69b171936d619683629b6717245c54da9807636a416282cb180936a601d803716660af45984da1806e36a2663c4670d6d1a6e16282cb193d10fe0088003087e0a92321c69b1b32190c6da803b006e2ed41628cc68ca7193418f86528c87368434d8037001a000c3228db3048a09043218c1716ba02f40558be49b431a6c1248db519691a6e6cc8dbb007609246da836f1b6e1a6c5a482cf0d311a6e34d82c31b4136de6db837b071e1a6a6dbc69f06fa1aca6cccdb7049236626e1caeb19bd370601d8037176e111c5d44dbf842e30da6cccd9900ba00dc23383291b762ebc62ec06f18b936ee6dd864d0c8a0e3c3234dbd9b7a36fc359839d0d3536fe1c3838b0d3d36f63268645070619226ddcdbb072e0e4c34f4dbb8d4e0e7434c4b49807600dc5da8b4906b62eaa6dbcd99006e36d45ca8d991b6a36da6dcc50f094633ea6dbc03b06de32d46578c2d058e0d6c34d4db580ba016401d83eb07d2146c19d83729b6736bc6d980c50192304a6d9cdaf1b6330ac0608c4a9b5f369c01b8dad9726030c59f4da997ae36a459780371b5702ec59f4da997ae369e01b8b5297bf0034001825901552f5e5ef80c1018e2f5a5efcbdf017a304a6d2c0c11899133e02e84ce9b470f343544da1807632ba674c25b19d1366629c8d989b3f168c0ff46438d3e1914082868a8c7f18fc69a86429abf357c69d4d9d807600dc6138b8d0182311a6cdc6510c8a0aac3244ae995d2082a6ccc0110006119c23282a500ba0ca401d803719562e4465182c11aeb1a641e6869e8b931194152456d80ba35d2011c02300810c6618c82b4894f0b74253856d0b910a4e14984fc8b670b7c1f0459188da043c0ac81890b2207442d984a69b2f037416c83c49b2b17c42d04d938ab60c9c2074d91806e03526c7c6210bce10ca6c6c52309f933d62af8cf49b17147411a853a95eb0a7457a835309b2137421b8d6903fd2bd62e785d30bd616a457a4d8989b6))) (q (ReplayFast.packedGroup 6 0x2d7c1c1838904921b221b4c535007609ac1f4836919590fa601d826b079e349c01b82c707d114d613583cf1a4e00ec01b8b050d4e09ac1e78d270a6a1a3c547835716bd2a3e01d803716591a3e01b8b87006e01d45ae45358d4e09ac1e7803b006e14d45c38ba9168e0d7c693803716921a3c1338b5c8a6b09ac35385348b1b156c2054535879e349c01d80370a6a2e0c5a18359081600ec01b855f0d1e099c5ab4535879e349c1ab840b0a6a1ae41ca86a283170c7402e805b00b200dc1b682f902ee0bec0df865f16ea153c0c58a8f0b192dd629a855f0d721a3c6688d2d1a652d8e2a5840a96bf017419486b3097a0e6c66386b89693157c20543f587ea2d6a596cb4316ae0d641fa86b28d4f09ac1e78d27007600dc0bd86a7160b2e3459f8b9301b2030c5a946a7879e349c01d803706d232b41f4cc2706b2031406c864886d30f3c6938037058e30ac1af80d91b6219221aec03b06d20d7416382c519650d766568321859e32aa135c32106ba09ac1f482c5058e2c14353817b19651a9e16082c70da61a9c03d805b165a0be42a784d304b609540f24b2d82f6329258cc06f18a52c161ae826b07d20b1c5828b1780de310a582c07104d52bfe0968203153735a421c46d386da2bfa356c07115350fa6190835d04d61a9c207826b06ba00ec1f4866580de31621f4c32107d20d7413586a700f600ec01b82cd0cca327c06c85968ccb0c841ae8d9304d60b3401d866500de313a332c32107d20d7413586a700f60db417c854f160a095412d85970022000c15286ad0cba09241ca86648d5b1ab41ca84650da51ab634681cf0d591b4e36981cf0d2d2c1601d817b14ff01bc61f46a7807601c453f86a7160a100c0bd8c98960b00ec0bd8c95059e325a53fc2c5058e29fc2018bed196529fe65a817b19391b1e2018c5c8d4f32b465782cf080632aa135c35d007600dc13586a7174e01dc5ab46a7806e1a9c5d7803700ee2d72353c369006e0b0c34ac17b16b61a4e03a8b8486d300ec01b8b8d17260b0c5c8426b86420d741b4803b006e100c1358b8d167e2e4c5a980d91b5e030c6b98655072a191a341c4950a9d09ae1ae803704d62d7433cc17b00ea2e1a135c26b007600dc33c8b57006e00ec0bd8075170519e601b82bf16aa05ec32cc075170109ae1b682f905f60c841ae8369006e196433c842f19de09ac5a88069163519e601b8d48834b016c01b800f033a064c0d28b17033e2c62337c50d0cd334ac687465986da0be4190835d06d20bbc05b8cef02f605dc17d83270cb106960d081a516c5196602e805b006e0044001800f054a096c0c98a6d0c5e18f42ce8b1b16ca195e0d18b768c7b195c12f86588b3b1674341825f0d29167601b81cf0cf21a4c0c284a116f90db600880030a020a921b4c03b006e2ed45ca8bab1a4e2d2416182bf17622e840bb840b0a92152c2af855b02f61a3c35b8b8905f6073c0df865e86bb0c8401b835d06d20ffc5ca8b5f006e01d40bd8b8886d30d7401b8369176201dc5af436987d20c841ae8669006e10041b482bd06da03442b6c07716a50db601b801100060db40ae856d1715165e21f8bf28b23186405b436d806e0db421f807716a910ee00680030a0602aa1b6c07902f60db2217c05d006e004430c863d0b2d0db601b858d14e62f7c2a7436986420fa41ae8037172200dc29c80d114fe1674200800d00062f7c05583af0a9e08141ec836d06d213f421d8039006e2dcc02e805b0022003c24d848d0926132c2178195096e2eb42228b7b176605ec2c88b848cd319a41ae803700762eac1f4803916e22d0c10b803700762e34068805d00b200e4006800307da0db40558205044a19b41e5866e8cd300dc1ae803b07d22e340688321175614e4236c3d9075d0d7619083e906ba0b04165807b007611b41ff8405195e30d462d8b0501a203045ef86470a9e0a74334446d807601bc62b435d86420fa41ae83ff080201bc2364669892e193a236c07b00760044001846d0cc60a9406884568cc731241628c4688db313c1628c5086bb01ec01d8011000601bc1ae8c5508da15b622b82a488db0344626435d880a0d7222bc49717e50d7662f82c518b50c861f483210c861b24236835d06f2115c36285090a5218842d185cd0ada0b041d983790d4e0d4c26e81ff014e19a22b6c64306ba0fa46e483210c861b2422b86c506ba0de428485290c3e335c2368039006e2db4223855288af0d7423683210c860fa402e80370022000c2b686631b920a9422b83290d8e0c8c5c8466387d211b41ae856d00ba00dc3318b8b057a2eec5c846c380ba2eea331c35d0c8637241f4456d8022000c59c82c500ba00ec22f8329177237621aec46d0642190c364805d007200dc35383950cc62dd41ae8b9f057a0a745d7856d0d850d7601c83210c861b243538395006e198c5ba8b4708da00ec14b852f0c4217341a9832b06ba1acc1b9852317b915b6194856d08ae370436246638642190c36486a7072a11b416286630022000c152805d0072118c19486c718fa14bc313845b0ade1b1422384c08cc70b04162805d007232fc63d8beb17ca0ca2236c3210c861b241f4805d007600dc23686a7072a198c5d48cbb05960a7466284cf0d85198e321803b006e0ecc0688dd1171911b619083e908da190c364805d00b600ec00880030d4e) (q (ReplayFast.packedGroup 6 0x9f416a819316f10b560878562834b0354323418b81aa1952089c03700762d5c29b803f006e00ec5a18b57017602440898ba901aa1812089c03f006e00ec5a180bb063a2e341bc853905aa170c313852f0caa08cc01b803b0a722d0c01c8b71042e19d2077c177088500fe0c5803f034a03bc17c803702261b3a17cc05d034a03bc194803f006e057453b8b2f09a62dfc0358b1d01e61892077c03f01de00ec01b82f9171a2e2c15e8b9085f303bc01f84cf034a044c0c5426b807600dc5aa8b5b057a2d5a0d2c03f01de062c135803b006e0be429a8b57006e2d5401b81a502f62d420d2c0370ae22cec1af8b2b080a129c22b83cf05fa153c0bb80f3034a0cca17ec03705fa35222b8c2bd006e2d6a29ac2f9007e369a17cc03f01de062c01d803705f2057453b8b2f171a2e2c15e8b9100d22c7407985348ad700dc01d8b8d167e0d7c02e805b0b820abc222844707d22e5a17cc03f031600ec01b845705f22ccc01d80370ad601a4590456b806e00ec2c780f30a6a14de03b8ba68a6b10142b542f984d60f3c01f85350a92103401b82f905fa2c4217cc18b01a203bc01f826b05f214e41d7800d079e14d42a4840d00b20bf417880f915261fda29ac26b01de00fc0c58457094e0be42a784050ab6157c02d80371b96079403b8692899f00dc6d48b34894f0f3c02e8059007600dc008800d09e613a429f857b0c3234341bb835f0bea1ac222bc037001a000c2818a6301a202aa21fcd2d09810fa626484b886d301a458942f9806e0be41b48b2885f305dc1af83cf05f205ec07980370c0d0be61f4817b0a9a016c01b800f17022d9458d825b05f2064c32b43e9806e06941998b3106d303445ef43338a9a096c17cc65f06da110c32e829d0cc1044e0688a70807f044c01f8dd0822700fc01d817b00e229fa03dc6270a5d00fe01f82c101de374c0c580ef058201ec068817b094d01ee0c5807b14e20c9c089407b84d6062c07782c1058a0da41af805d06660ca460380ef05820b14135818b06d20d7c1e7864906da01ec1f482f8866719241bc83ef07461954323852f0c4217341a98333065e02cc21dc3d70bba15fa1f4c43b06f214e421f83f30ca90da603d8379079e01746128aab185e2f6429c80d10caa0da4194852f080a18842e683e9087f03441bc800d000602ac1d78647040a0db428f8353065613f21f4c45708d10da6068803918360c9c2648c31088e1b0c32842f98a7211a40bb8d0482270b1416080ef00de3142077c0ef031609ac1e7803b0226034429c83af05f213cc274837685f310fc0c5811301de03440018011054a09ac1e785391b920ebc2cb83690ab60d541f482f908b6134402e805b006e12e429a8447099d14d65d9807716c1134601c803716e601dc5a744cf87961aa221fc26b0226062c21f800d000603bc0688bdf015608241e785391b920ebc1aa83e90b2e157c2ad817b06f20da426782970d7a1afc29786270b860c8c16b44cf879e017402d8037001e29bc573819b01da12dc0db863d0b3a2e140368b1a86d301bc13582f90316044c07780d1079e14e46e483af06aa0fa41acc17b058a01c46204113822600dc1ac8b6916690d66077811302f6019c1ac82fb166d0d660388bbc84db09b453d411385f203bc162803700f2044a17cc03b06b20be4605803b006e01cc59942f9807600dc2c780ef052e062c1bc826b079e03442cb82f90a6e157c2ad83af06d22a4c5378ae7077e0ddc282851f0a46133c297869704be1a1a267c6210c4e17342fb84cf09a2136420c83530d55134622483f5094a1b42267c6910d020974339436981de062c068826b079e00ec01b858f0b2e14dc1d782f90ab60a5c1bc83690d7a1afc35285070a56188431385cd0bee0d4c19584d906ee147c35d83f5894611221f9c5710a5d0db601d84f709d60dda1b4c18b01de00ec01b858f00060be406885970abe003405583cb0d1a08a4130866c86b300ec01b858f01de062c1ac840506d203442cb436980762f8401b803b00de2cca1acc0ef031600dc01d858f05f200dc01d8b3300ba2a6419442f981a2372429b859681df00ec1ac82fb01de2f4401b803b00ce2e32077c35905de0be401b815d06da062c13583cf06d22cbc59f8b8f06be0fcc202854f0b2e03bc1d28b4b078a0eec35843f3806e0174194861709a62fe45b3436986d20d64008800305de0a9417c803702ba0db40c5826b079e0fcc20283e90a9e0aac1af80ef185230441e283bb08b61aea1f9c05d099d0fa617782f906da10142a7859701de0e941e286a307961ac21b4c35905f6019c5df4359806e0d641aecdd717210d661ac8037058a15b21acc0370076373c5c64357858e0afc5c5418b84d600dc353818b06ba0d5c5c38079175d0d5e1ac83cf1a4e00dc161835708120fd43594359807600dc1e78d27174e2ea45a183f306b21024359435d86ba0f3c693803b06d20fa41678c33018a0d6432482490d7210241cd86b287d300ec3324369858e0b145f4418b8d4e14d426882c7031601c4611418b84d61344353853506d20fa41af82c705821b4c03d83cf1a4e2d8c31286b703161ab2268c6a70a6a00ec26880711841134613586a70a6a0da41f4807b079e349c01d868f153a325c5798b6305f20d642a784d103161ada347c0710a690fa61e78d2707d201c458b43e99b7a) (ReplayFast.packedGroup 6 0x17860cd8019099517762ce84b5896a18e22e4c391072a27422e2c391072a274a2e0c5fd0b6f1834260459d8a1e128c2a9458f8b1e283a2cbc9ab094626922c7c4a31411160e25084a513b915fe25084a5149515ee25084a5141515e60ef84d48aef0e141cd89b088af115c1344573953e18822b8c33f09f915b66a38b928ad70f2c51345678ab6103202dc4e10a9d003e007805b033514de27f8b068a6b0aac22444778832129423b406d894201b2269c25f129913460ee81be834b06944ef44cf80660c1a25dc2a3029e110a25ac6231a6512ce26d81fe894f0a8c183443b845e086a1fec38f072227621fac29d1a850fa62838cdc877b16a469d43b780021a621bdc38f07220dec4e343b1839212da1d3c38f072221421c3c48d15b10db628783f484d7142c13540ef81fe03ba1b4c25916150d862458aca86b7155c6b94247848e0e9a1acc47914c9071e0e3867c8693117c15a43198636072403242fd800e005c15242dd898a34b4297427b89f60882135c37f065a0d92103cbd71725069625184a113b5046e214801a80db141c03641198aba1352089c4510631044608d8a6081df0c4c1de40c3891a10ac172847e817f096c2ad8682816712cc03184b48163104c66f84a3178d01f61c08387071a27fa01fc5090826363c295402197c614aa008c54b01f9000600080c3022600dc00882c1167605ec03a8b3c8023030c01b80010226004459d8b4100ee2d1417d836880230b14008803f05f601bc010403f82f601c460f402180ce2f02008c06f18290006008811305820004061806f0349004600080bf016600fc03e80c3022600dc00880bb0a7229c430e80b107fe2d540bd836d04f600845a882fd064e03bc16e40b1807e000400880bb04d5004605f80b3018629c405f80b30186004429c8654802302fc0598527075e02fc000803f00fa044c3238011057a0f2c1aa83ef006e192c1ec8ba10876129a008c0b306f202fc000852f0c4e170c31085a30c3e00fc323807d022600e401b82d704f600841a4829d0c9e140424b85070162160c5b9818b07fe0042058c1110ace0464058401186da081c2214001817e02cc1bc80c3007e0a5c0008539002202ec32a85c500de00460088003167202cc061853900020a5c05f8379022600fc1ad86551b36194428485290c4e170c16b83b306b2191c1778a930aed0d6e01b80bd16b60bec0bd83e8840f048c06182070c7d01b62b98552800301dc0368113017e02cc061803f006e0b1458a82f500722d3c29c83af06aa000216ec03700722d3c234844502ee0ff45a642af8b16056205fc0c3017e0d6c1d8831d09a200fc08980bf06b60d8403e8037055e2d6400082830c2e0aac5a6801f07f90abe1ad80c3017e01dc1d8400180fa017402d803716b20a0c30b8b4d003e042c00085c1076e352c15782dd16c2111423584ba87fb042c54543b1876205ec025803700d20fa66a48b50876300dc1d882fb162a05ec03a8b1a876300dc34a436187620d6c17780bf006e0d845ad807916a10d861ad82f505de02fc01b806900ee2c921adc0bf018602e401f811307620d8413d835a86c300dc32c8b5486b701f401c803700420d6c5a780b10af2158c085817716990d6e010807d007200dc03a8b6b016215e42b1810b02ee2d920c5c4050a9d02fe0618113058202fc037818b05f60696038817b1879062e061817b00de019c0388bc2817f044c06182c500e205ec0378c40816700fc0488d91017e044c05982c5058e069401f80bd0316332c2078113058a0b1c36341a58166044c16082c71632044c05982c705f601bc0338bc883170f3c1af8d270c9102fe01f80b3017a044c06180bf03160f3c1af8d2706b619220c5c0bf016600fc05e8091006e190c0c540bf80ba02fc19480b30226134c356805d017e371419440bf807e02cc05e8113058a0b1c061803b017e0dbc1e78bef0c9a00e463e82331b7e19c205fc11301660b1416382c1197e004400180bf05560d7c1b085290c52178415283fd08b61b1205fc03f016602f4048803701aa1922059c113099e0afc161803701662e7401f80bf034a0fa400880030b910fa601b8091031506962678037007e02fc0488395034902ce01f84cf0166044a1adc2490d7102ce05f835b057e01f4048803b006e0354324836f079e14dc1ec853516aa02cc2bf85c107d114d617d8dc70a6914de32686430736195229ac09101e90fa615f805d00b600e401b8b6f0a6a194422383e9174514d601b8445055e0a0c0348b9b05e62c7a267c03716ba030c01b8678876305ec061435789da13ec11240c3807e02446d084cf006e030c2b68b90818700dc267803916da044c29a835717162e4c13d80c30afe2d4c1d883ff0ad62e521d8c03700ba0ca4269807516fd030e01b84cf022614d41ab8b93007e2cfc03e809101a602cc1aa835f0186190c1d84535806e133c17d8b1d00d22d4a061c037099e2cfc089803f0122034c5a980c30c922e4c1af83ff1729133e037806702260b042678bc505f63112267c06f0076198a253c35f0165115e2db852e8667073c134411380760ccc623811302f630fa089c07102250cce037811285f3024407e4113806e00ec5a1803f02262d5c03e80bb016615e429b803700762d0c5ab807d00722dc4048805b001e33a40348b2105f60bcc5cc8ba50042)))) (q (q (ReplayFast.packedGroup 6 0x7040c94115822a066250ec42f01f203f40228a1d010a00c405b8ba1850e006a5cdcb9b12260e544904b9b87222e6a5aec3910e3d2d1e5ae8b47018e305a5aec0bb017a2d7250ec019002a14fc3fb80610b210c5e50e839b174104fe12c813e856b0c5c15a4b8583e236324fac2e306011a865c28c9105823252197c32f0d4227d25d5c0e507852e8645288a9072222ca09fc13f16f62e825d2c521143213f24eacb6b13a92e86051820c8da3097c43e46738ce625e2367c6d10d9d2e6e1cd890c971f121425681929713028c00d4b7d8f9a0e443e34b7b83e607d400d4a1983ee28623eac7d50ffe0e3c3f24a1983f2006a4d9ca190e860e7c4d94a1987320e443a349ff8aa6143c4a989dd84be26a24eac90b04c6228a1e9c3d314310e764ea89dd073a27fa5bcc523067e07e427e4335866a0f541b14b77879e12d25bac05106052dce5c9806717a928ae05382109337097c130888092bf28ac461485190a225a44bc838f1335214642883950722257a5b8c6f907aa1bda5b7c8fb04c6224a5b5c26104be223a5b4c0e5078d2d9612f867a810f021c04484fc965b141c5964b6383d607a44424b619ac234ca5afc08501f12d661a183c296af2024131881c90eb21841e68874896b12d46e649c9936e0f2c4e44b55894233ea05ac0b504e91d9e1c6875c87170e2c3b383970702271a5a8c6f5074221121a5c50706961a9a5a7cb4f072a0e6436e4b4f8f8e0e8436f4751872a0e843a84b4d92b60e244b54b4b85e2153a4f5c37d072e1bda1c5c9eb0ebe0e2c4dd47678e9e0df43b34a9b953607f25a4c89f0e7e02bc4c040cb8582032a23ac18305b211d25a2c15f04410a1614282b6968710542374b4184722b0a59ec0af18552cee0e78b3496730f2c3f94b37879621a259ac4a11a5e344229ac49f0a6916de2f385b696670f2c3dc465d879e1972598c23506b52cb62888513119d2cae11e827296530c94207432f865e0cd44f54b25864a0192590c51f09fa046e213811a963f12d4362407b80f610d258ec3cd13dd2c6e09b814700352c661218ac2962f124c1834b15948e0f34503407b8bd601ea324c64915b12c46588852e962714a4588ccdb1ab92c2e2308a48945b2c2c516468f81361a3a585c3cb13f92c1e20a832d09be17942d08d3f06a208023f7c7ef07961f6a582c16b04412bd602780fc95e70f345014aeb83d2026c0ff4105839e04122dac5b506651f661e483cd0fb12b6620a847095af013c07c49ed879a27b24edc3cd13b52b2e0968d78849b0934262485d879a217242ac3cd10a92abe0048015015527b61e489ec955703dc07c802b805602aa2bbc50b0aed1ae635c89fa873b0e744dd45b98ade16e21b4c23f06d12a9e11d8368953b128435f4a9985b20a5c1804a8f8a1e2702545c1cf0985182e2ef860a94ff1284289855294f712840e786be94e3060c23845958d7a34b468f456581ba03da086c10d0aca16540c34195822a065206dc24301b50416082826894cb128426049d593aa2772531c391072a0e643a348d19a6214aa352c3cb079a2342349c6930d49298628685091179129e24b804f094d294620c84a508e127561c9839713a9292e0bb817504dd28ae471838f11650fce1f9835290a328ac4b743a7874e214443a838f10c10e9e52583a707362112525c84b072a215a515c39b12b5287645c83951151278e1e683cb130d27763b7874f071e1d7a45bc0430092015c6ad4865916e1a4442ac3c910a915de20c849f0d190e0e000864486f721941bd85770705276e1e489f293b300dc06c407d90ca0dec368875f00fa27aa432c9db13b221924edc9e313fe0e244d949d986fe0e544de48b78d22215a432c9d506fa28721c1c9eb070626ea3b0c4230272110a32cc659079a0eda369c419093e11c2368c39f070a0e6c3a246cf8d9e0e341d089bc8d9f1d1c1c487608d93143428588948997132c182419583820652363c5071a351b162508dcc887f10fc688466d8a4219b2361c3d51b991afe6978d328d7b128c26046bb893a130a35bc6b70d730f341e489f08d6f1a644fd46b39aea35ec66846b185560db2356c12d0d03141c340464f8c9e080a340c6811a6510a6290842909f90f461ea83d114391aae66d85288d5322dc1e488b88d4f35046c246238c4625b2352c9f5079227fa351c9ed079227da350c32d14311a7e04d85728d330f2c1e68a2a8d2f0c9c2b34695894a143c2a94693879a0f2c517469187960f34432468f872e2bd2346c2ab071214b431385f708911a2e09684131ad60a4a343c12d0826142466e451783d2145c26f46838832129429a46818c42168c0fe84db19b919f66b482028cf310541f446758a420882339c3cd133519c61e68a508233078c08c466d82ca2aba332c12d082607a457584368cc704b4149c1e903f90a4614882928cc31064252846e8cbf048c66e465d863a101a32cc0010d3d195e18483288cab34ec0ff81e9110d134612984d08ca314bc31085a31a7607fc0f4888a8ae715cc296464f9a2e14ba265c4cb06120c1a326c507154d192e116821a8c9317fc2de8d848c8f0004350464380021a2a2f0c05f00c2178231fc0dd156918f600b800b0155188e1e4896e8c3b13fc2ab854e8c2f0cf400d460795ae14a22bcc3270ab615e2010c4190a120082302c5d10bd917d669d8d171a65) (q (ReplayFast.packedGroup 6 0x1d0c1c5442983ee10a2167c40f0a920c02164c2c913660b1c16182bf17390b265d482cf059a0b245d342cf99720b3c5cc4ba9975232ea655cdb7195521c62ac8d72898b073418e84c490bb03c4181427384aa09ca40bc81710ba21c241fc231196520ae697852a896f0c6c25b45658122159240bc82b04be098c41f88171b1308b46594d21846634826c0c1650c95333630081be998b09146594b3d871a2cf25d4cba91989297e152802d0605297618f8ccc94b7296c52e84a514bd296e25084a314b526c624b82e305420c12266c30f09991d4620c84a508950f861f082e900ca0f8e1f18baa8b6f12842db8d848e8b121423f81c90971032625180c88e871d0c1c487508e871d0c1c6839913611d0e3a1837f0e8935f601882a494fb07ac10042af8cfa337a115c22b14f9043e08782ae9ae7094411e820b09de14ea6b5c4a30d7d31e62458c789ac707bc08047ed8bc60db23f5c7ed08ce1faa672c12d19c9310e09685e70b46310c21a4d61992a13dc5684d5b9ac617fa0edc1db0aba2f82176c45305d9352e49583cd1289284e50983cd14a52a6e0f58a9a965715641288b2a9a9300c431e82a48343012c0d08bbe9a8f02a4051811a9a8300c43184d3f805a18c2698c4a115b109ce11782728c2f061436940898112185a695c2331a4f058c10d4d238ab612b2690c1650435346e4cd88949a2f0f745d546af891a1aba686c6ab0871341600c8193033207240614cfb847e28aa672c5e70b46362421a4b0389262b72256c53d160512ae25684aa99970244674425784ae05046164cc78a9215341384cb581fe1fda659c55f1aa92ea64d982cb175132be5618468980f109420f84688f971f341e487ca8193104c60340c5819203121f2c3e503f9327624f84c0993712642214c99852e0b6454b43eb891a147c2768ad1158a039418983ea992b0b9c53c4b7589362dd20a8c1510aa52afe12a8abe8e0b1c141308c9184c61c6a63fc0b309720c542424c7b85c231ca63cc41f088531ce2468aa0952307145484baf80160102266c4cd06512e7e6a6819a94c718246914189833e06224d9c9b3173e0b1465f49b3857a0b045d7439d873a1d564d98a6307420e6c3aa49f787320e7c4fb44d389a6268a632c97104be248a62fcc5f1136098c4814c5f84c2308612f888698273084130825f11112ef65de878704c61e72062cc4b16a6031460946e39132098c48043938dc60e4a62ecddd1715316e14382a48e0b1c143834c5990261e4409688da95ab097c13088848da309843684a8f8a222a3a536ca6d090522de24b88b6951b157456a448780ae01540248047090d003e0de81bf001e2a3262bc6ab1b092c061838303052e0b645804c5585be0f6c1e04c538a7e24da628c047009218ba270c50109c6138427f846902da1152627c45508d131362f38af11b6531162868d2b0525310e26d81fc988334842194a47825a370a503c02d01f9035606a817f01ad0ff650383fd148d273e1ca8c40936b273c1fe89b498830e6c4fb4c3f8a42089261ec1eb030a093a61ac4250901234620c849f11a12ab61228aac986707345f3436b86d61852189c31b06262a82482c7bf134a06144824b5b80e201d403c8b5a986314fc2a74c2f9b0e0e5435543c3810a02241e14c2d845229f2614c3270601308e2548aa084f713b413d4c21920a098c44e4c1f86160ae25f6cbed098903266d680c9018230aa60dcd4d0325305e16c83c08f071e0c69d87ae8623096c247861c85ab155c207428d804a02aa13bc311051a09da157c2d5055d305601181808577125415d4c118136367a58cc25516311ffe01981528ddb142425285528dc7304437183910dbd0e4e3f287ff07261bb2608c39f07321f6a607c53d091a14da606c4a10b6e3572605c4a319be179c604c60d1af9301e2608d7b08652f965f286be843b055410e4bf984a22fe2175c2eb07813016117826e97f3089c53e4be7882a17ac2fd8be7086917062508275039a1afa237c5c108dd264e0198ba088f7264c1e68970823f065c0c9811f08fd0ec623d83b097eb085c63b4bf197e231e25cacc2d1b4a2e525f9c3f109812fc610b8c2c97df090c06c4bed9a5a14aa5f5c03909f213ac1104be983d6137a223cb6d088e2e325f3cad90246060c0db4be5839a09c20e1c10b038603aa058c50f01612a5e0288a96945709645154b4184a22d025f1c55f081912ee24d84ba961b12346c049fb8aae2c3211bc51d0aae08dc4fd41d783ae01925f0c25504e92c2612b8b0893f70ea429d49b7893633922e4c5c9136e0e6c4fd4bdf805a00c407a4bdd8902071c22a4bdb991601ac5ea4bd9808601241824bd784be207a090c4230272057c0fb812097a313e4275821e92bf057c090470584be1c121f0c3c1078e0f8407f8064862f0c5c4af460181fa03e4042860087a700c405543d181ce028407d415187a20f4c5174059808a1fdc02c801a827f054409f4bc384b203f407c80a31785069e0c281a6969b2d341bf839512b929be1ec8a6e979b2f5c5a98dab165d2f1e6ca8470978b0f6420545718a3e15c25e1c04500352f061e687fe977f31fc5e68c64974301245d04bb38a7e2eca5dec26104be1e125d9ca1917652eee3da83cd0f752ee618683ea88ef061423b4b5981ce2d625dac1c1032d2ece19d8d8c976307040e28480975b) (ReplayFast.packedGroup 6 0xf2458e476b8ed60e443ab46058c0a10da437c86f079a216a6d0c995079a25ca520cda114810f8e19d83e2823f047c2414d3f860234fc181493187960f344984dc187320e543794c5b98b621b26dfc85f079a21ca6dec977079a2662047c0e7011d36861e68a0098b70f3442c4a5f864e36a45ba8dcb0066316a4e9c9d3079a26e219ec33d14bd367642283cb1091365603c84c09a8f090c6594beb824636aa489c3b7115d0dc61ec8370876f2fac13183b712260f344864ce5914a0f3445443b78da233941db4beb8da20edc5f5887c99cb078c2894beb9632141c5f58b411015334e0538c7d847e035a61bc0dd1867096c5444b6587322d92607c87d04be22425f7c3cf0d2d2fae45288a716ca1c225f0c53f16052f760c28d30978b077460a84d097870774289c55f17c10ede457851317ba144c1318bc3076e202c1e688a90da2157c5f086ad03ba1e225e1cbc50a270edc48a887d103e144c0f486ad1a32332c3cf43b7876e22be459826312390ede5e183b70da222bc13188b0915f22bc5eec263114922be12c8503079a098c29f88a90abe170430d88ae978b098c4554bc384b20edc281890d123614fc1e6891317861b42217c4a1085d2f0e2af85c10c362462453c8a507321c221dbc8a704c60edc4864bb3814e035a5d2c1411b65229e45283cb114d12c625784b100c92a8667d80a7047e2aea368c6d111221b4413188f88cb319645504ba19a9a06625c4c18515b10ee61dc8aa496f717942f88ad8964b06145524b2183aa019258dc1eb159513162628dca962304b454d4ac79622205a229c25b08a52aee0bc80d29547352407e4319824636c2000c00106312a460008d94868300041a04a6380022f121f0c00107c10bb600082ec81130004044411b8002046a52fc001164128660008d4683b700040ed44ab800212aa4ecc00114c5264e000899292230004548475580022e923a1c0011575038600080e083af00040eb46cd80022e82365c00117651aee0008bc2827f000409f46b580022dea34ec001164919ee0008a188cd7000458d410980020422032c00100c9006e000801a8ccf11843a4465b85ca35f232cc61508a9194e18e8cd08c8f048c6ae4645868a358a321c12309a1190612a85548c6b169c2f58cde8b7f0ea416a45b9884a2f7229ac255181d069e0d38d5c87af0c741eb44e1824633ea229c49b00a206f2217c56f1866130a1ebc2d915450ede1e58910834f069c2f74383976207921aaca5f19f90bae3068a8a855b00041a082eb003502ae000845280bb0ccc2dc8a8a807712346718ac48073123c2a74003800202a45c440018c86000c000823d19661962000c0030c8609140008659000616fc1eb8644806f106429a400d8abe103a001c647007600dc33d80030766031401d80030766191c3aa8dbf00ba190c0f183290cf600e4322865318fa190461b400380760e0c323867b007600dc00680031b42031404880ab06f20ebc3a18355000236741db866b19a60f2c310869d0b9a0f64156403b8cb22fac31a8647158e2fac4ec83791a2236fc6de8091076e190c12a81e30abe10bc31086270bce17342b784e106a6136419684330d6a00ec2b444e18c4e15bc310864303ba138414e866719ca196a270c64304aa078c2af842f0076153c24b86430abe1b3424685c10d9500ee0e6803b0a02138435d86cc958f190c01b8659074a2fba11dc23b158d2fae12186428e872fac3a14dbf8c8e36fc33dc64300020edc121822d04720e0c33586670732143404d8d1d0cf536fe32c8dbb0c8536f601b80d29b77157c6d2c25504f12d9604d8d1c8e87190c2178039044e09ec3a14a8d89262a32156c3ef006e0ab45ca4635806e369a2edc1850c9116fe1d489d887af02e4006800301563692198c49f15150ab61e583d70bb616fc31a82ad06620d4a321c64300022d926dbc1771b6705ec6d44daf8a1236ba6d8c1df1b5136be24f882a9b5b332c6874dab839a36a612d8051093606fa068c0d119d1369e05380d28c8300e410b821b0c812fd65fa8c2a9b4b00dc0698bcd0705368e209832d0a2a0a746204c4f88260aac2198b2306d9306e18e8bec97971abc27b8ac48c0f0a5c1a9448582d6313a081c47f090a072460d40cd8206181c03880cc94a7153418341a78b3e069a4feca530b8a27f2514c19f179527e651483cb13f1367e5a6898506fa25e26cdc2631211365629f84fd06830d0c1a0801a9b23107c611cc230e89363e29586210bfa20ac0cf847091a314244684d8d8a1220aa6b9c9671a5f097c48d4d1f891e10b40c784809a1315fc527476786fe1d9a047c343011d0c6602383189563018419448cf9a3e2ac436947cd872a0e443e6437186760dc21edc2e907b50e361c688cf0e320dfc38648cf87020e64467438d8e1622d41c688c287b70f6c1e24cf3845233ca65dc2971937051464d495f831e10b44af4cb985ce31ca629c49d0d5d0ef61de85ee98532ad46848528984712c45504bc5826a050c00d4ba984c2201e12f8806974f16bc1274b9d83d635e25ccc2351aa12ab627784e709ea13ec5cf47518a1e1d421d8c25315590c462498c28857714f418841e183c20aea18ac31507612e3e29e8c5293ff122461142219b9a27fa0fcc1f904412e162448b8e943b142c34645458a8a28724d9c54b17891d0e2818b848717))) (q (ReplayFast.packedGroup 6 0xedc6c3865488eb203445d86ad0f1502be29786210bfa179c29383af049602641db80af1b0e205438888c70136304428585731802136c0918d4908e902be45a880d1176142c057468d8ece05246d94517894a287210ac1411b6105be46688c906621e320acc79117c21e3a065cb13082a2df462b40af8a5e18842fe8b13082a315c3568123052e11d43c5409984c2025636485290c42179c04a88931122361c44d845b1122225436485290c4e17dc44e803708c6228204ac5270d9214a431083af0bce0254044824b08b60edc04c8b3d12d6361c4be40998e66361c39d40958d9214a431086270ade179c04a895d12d625fc6c3897d08c636bc4c140958d9214a430f85d50c4e17dc04a87330e7a1cc4196841900420aac226821504d5025636485290c3e188428b85030a4e0ebc31485810baa189c2fb85cd015e2cf40bd816f02ee05fc2e5868d1bf20cb41358d6312c609646d480cb0122025404c820f120a13ec0f384ef02b22e8460c40cb81960d4a6b1c6c90a52188420c82ab1ac623e26fcc97312ee00dc4ad468d88c602bc294861f0baa18842f3868d04d637e44b18d87133937e615583b68d1b25c44b9895b082a129434645178a4e0ebc1258b3d0e661cf4378832d0a2d36be6d7807919392b762818adc8a2f106428b4df596fa36126f6c29708e9377e2518a8a982b14a4313856f15a506de0db81bf02ce30526d6cdad102d06d620c88d1093e36bc0c1844b039a06d40aa8c1491cf23a447288e7006e231a58bc53f0c351f561938b16876315641d843e186760f820d0c1cd03410e6e1cd87d4806f145401b413f827e37aa66cc97518221cfa20bc6ad082e1f02661c52f0c4217f42f384151b0a32fe6ae8b7d852e048c23a47cd91ce1ab43cb43b78a4e0eda23ac45308ea2a5a20bc79704ba1eb214cc299082e10ca328c651102d0e6e5be87cd07361f6a60dcc1b07320e543984c1b8e660e844ad4bb3932e0f344ba4b09839a306a044c08913fb05046d9876782822c240f986ce833706fc0cd81bc8d9f114c6d4819b83aa066a25fccbf192612fc66145519a6610bc313408988b6117c0444035809e00d2044caa10111023e29389fc811308ec04780890d9e15441e68a6f07e91b3e28387670aa2377c36788a114f7097c44646cf8d9e14a430f84df03de1c36130890889bf1054353834509bd0226293870d047232cc6b282390a3e37c400c82b107660222386c08f0a0e149c2a88ddf122630bc47986cf84c625522a8cdf511810fd647082631285023e047823b83e214841148cd8811f149c489808f0aa20fd411d823f0a4e0eac5d943f58a0e0fd41c48395117222d2323c64719f51546047870d0d9d0d9e2a883668e1b149c4898a6f0e1a37f44b6870d1bfa29ea386c38907421c84131870c8d9f023c29389130d9e141c29486210bfa179c6f688df066e2cd46988d871626067c3c54ded9bf637e450cc3cd04c62502335c263120d023e2938913011e19ac11d8ded0a0e0fd650c8dfd117e0fd44734dfd966a07445de4a199a2218842838c5f143237e41fac4e107e937b611d8d39872a33b645c887f04be224a55dc26112e922e61308b6e8cd7023c29389130cd629bc68886210bce2aec62f896d1b0e22e43c54abb9a22188462f8a1914f7098c69c4a198bce361c48f466b872a0e841e4c70b04c61c7a047caa1011d04160538abb19f5023e28f85270766023c11c8d651be200641588088811f096429383b3073a147c489857d020a0cec04781f31bda0ac40018af50d69023e29f82590afa140c27e84271432083c047866a8773051c0188210820b1a943ec850d0a52188431585e70b5e17f42dd83c90d6e361c1dc88fb0e3e041449043c988f6097449e83c9126508660538218871b0e344b6cced11150e362838527071a14a431085fd167621ec5ee889a923f09846f348b994f6224a1dcc1ef04ba061412783b912d91ae645c870b112604143c546998fb21ae434c818512611ae635c81850d53247c1e489208d4b1a943544dfb8a1a14a4313856f0942365459a4df984c6249a604c4a118112b4e2508a8a91b7141c35345ab917e20343c58c3d10fd0cde46d83cd1175086612180d282b316ac0578219021605642c5856308360cdc26f40899bda08e467b8ad3028e02226fbc8e1079a23026fac263125137be1ec8dee94df08e465949f781ce29ba3b3c76713d20e643b248c593ee0e441cf870a870b0e1446288b8870b0e441c288b49be7204c1c8880c9bcb1c4455fc2610e7523161bf88c48a1314246f249f78e1e0e6445c476b93ee1daa248c4910a022afa648cc910e0d37c66f58147026e37a246fc8df079a22fa6f7c33b06ed022604483729bdb13ec1b94deb84b22a1410880a90d6937a612c80030d6a08326f3c26311f53796285850d1191378e0a28da89bc322f41e688dc9bbf23a44a5825d134137760a48cfa9843308444d4ddb879e0c7420443698a060da412c84f51605376613189228cab205438888bb013619526b7c50d03d235ba6ebca05079a29123f7c3a1072a1d5a3ecc7d90fdd37564168d9784be2102239c185187a365c2394ce18abe33826e9c1491859374611681dd1b75372649483cb1271371e0a58139003537163308c17879e305a4fec39b13f92b7612c8adc96f3140429e841f16f1341e6838086963b) (q (ReplayFast.packedGroup 6 0x55e0918680825f022453040998112142200fc261003d020e3fd83cd0fc1007e33582610106032c00f4083803e026400e80a701060e9463e4083803a007c286852b0c42179c323847a803f113404c801d003e0e94286852b0722366a00fc01d089a020c05c812f003e143429586210bfa055c1e687bb1332240422d86171329055e286852b0c4217f422d8156803f143400f852b0c3e137c23d408380a2096c07e80910a1a04bc68c8b56803f20cc0f4850d0a5618842d1883312e225bc68c8293003e020a262c415197e1a9a226c463089911de4f18622889b0264286801d082e14ac097861f08f6137c6f34417874a364a1c8c61f19ae189c2b784a114fe376c260434f8d4627b42b5410d821a2a9213fc77d079a1dfa0f7c1df14bd02661308098826720841e688248133007404c8ddd013204cc2868b4d0a5218842d1812f03de008422d8c1283df0d1c1968d0f106904ce4b5850d08c62d3429486270bee116c6fc4099813214345a685290c42179c1db8d8718bd026600e850d04fe026412c80f701ba33a45a6852911f604cc31081ef174d026600e8b4d0a1a09fc67485290c42168c04c427f8a1a024405386691065037e06f85748197377400e40838a1a14a431085fd0b46032c1e6809881030f34419401d803a0204041870b072a1c22041c01d0742229c040c2611922098400e83991bcd007e00f852b0c42105435381290202020413f8083069d0e3637a83910df50d9629586210bfa10543538b7d19b904be0f4812e8673125c15089f4842b0ecc1b940959b961b345ba401d812a00744b64127898a36a201bc29701222b8200ec095006e022400e8215024e09ae53d8b3b1779049e3c388a1113a049c43d421593fa00da0acc8c10da622f200ec463012a00dc00e8215011209ac1e581590c9a17fa0acc3ef04b2140c58181590a7e02dc469888305b211da135c78b117a22ec43f852f030a18842fe8364803b00dc044809504d600740b7852f0c4e18ac2b785bb06720f343c888e10662237200ec095006e096400e8141001f1a94028849b0b660f8c007426b88c602541358037011214bc3108c210bfa33b41e6879111ba22140c28365894a2b62135c215006f025401b826b071a201c29786270ade0d9412f8ad30f090d9638b888d06ca23021c6c8090e0e224c04d8d7110f50d9604d8d7086731ae4460426b88c6025401b857284bb14bc31085e7066e11d46ae81b7879a316201bc5270496025412d852f0c4217f401b825d028a126422d81b7039a2cd4477845308321294538425d812a14bc31085a31986195201bc1df08c6297c231825b006e0cda0b7c899079a224a01bc4150a4e00dc03d40cd924e0f344a0409584c2025406689ab0e7e143429486270ade05bc04489a50b2e1af40dac0790d7d05be40b8d6f12e90256066816f036a025412c850314ce2c0a04aca19012906d60b78089019a26944ba84630a1a14a431085e7133e104c6cc8645120d05be28680cd0a5218842d1881702de09743958aeb124d05be40b873f15d625d201bc12308be00da066c2610a1a05bc29480cd0112366c60986270ade127c64e80790985055e3da897712e6185c47d40cd82de033400e81b502ae116c28685290c4217f42d1836506722a4c16c826b1afe304a1b2c7b512ee0d8e0e88b3482af143429486210b46055c6f34339879620dc575873682af0f340ab88388533116c4b941b58a4e092c286816f0a52189c2fb80cd028a126422d825b036e07340da8b3504d71d044208b65121106d64bb81b512e505be23180cc82af2bac39c413391f606143da412f83de2072093c185119d033662f891f0a1a14a431085e71b0e0eda057c52708d100de1258036815b37b46c2409992e21ed43318832806f077c24a81b6803b007401b80890132227c38a88cb11da3354313856f015a1a343cb8ddf08c623ca056c0370132007412c808911da142428180ad0f2e235446f853f16060e3447940ad828236a40e681df11e6128c4154099803a026401b80890a120074294861f0baa2aec13080891692269413582ab12c902661308980812b09744934037803a205c01b88bf0e2a232c04d850b1a3a222a01bc01d102e00dc04a8527049614340f485290c42189c2d18cd90ade118c04c8aeb0e961dd4374832319a1026629383af0eb62cf44f34095803a205c01b87cd102e143429486210b46105c5018aeb0ee100de00e8817006e22fc38a809b0ca100de00e852f0c42168c6d6401d812a026400e80890a1214a4313856f006e02b4231810b0a1214a4313856f02de02bc4778b3b0f2902be20c8516815b00dc346801c806f007404485090a52187c2ea86270bee18842f380990a4e0ebc01b8215076e02b46c388c711ca0cb41b183cf0b1a0cda056c5090a52187c2ea86270bee18842f3870b116a22ec45e878b1626105414c82ab025e049c22681570b16158c19c80ad06c900de28483b711ce30bc2bb401d8132149c04a824b0a5e189c2b780af08b6118c2848577003a05bc08580cd0a5e189c2fb8037182a1e52066c52f0c52160440c871701360332085c8ad0f120cc4458401d88b610c40a284990a4e0ebc636819d003a096c0db401d82fa05b45c98c77003a042c09985870b1203aa2bbc8a5116a22f42bb88c0815f0264057857388ea14bc31085a30bce) (ReplayFast.packedGroup 6 0x4ae2bd858e802f006414580c3029a0e0403e800f13aa119400b8297051204aa00bc07d0516030c00789d50da2119462f8019029a0e0400b8ced051e0a74095414d82821b3a095cced18be304c6cc85e519ae17c409583cd07a22b5400e899682570f34178401780fa0a2c1c080c30a2e119462f8c1308261b44676829d002e04ac5428d9902f217942ef83cd07ea128c1b680c9058a2e8a00bc00b002e006416c82e3061602546cc85e50be205321c0c07d0516030c00784e084bb33b4256870507020972095c4fb0255145e03e850889c311844ea44cd8afa37c2263c14918f10a2e27080b70516124c2638d148517138428b828b07731184059428b88ca15c41dc82a50032005c1458481028202542668da88ae312345ec8a970adb37c42b5c42b04233414108451780fa140c2b084410a13003c4ea44e189c2119c0248df100fa0b9400782e30d25138603e80491be20b9400780b308c201f44ea425d98be33b460984ad065a104c302835283cb10ac12e41c5838a079225bc179059112b668d8263133623f21fec9b5139e0ff2242cd3913a912062468a79062e11fa23acc7909161b340814295852a046c23444558aae14ea220c53d0c35109e67f840c84d7018c0f242518d6a3414128425d89122e1423f425189f2084435a42398946292210cc5bd09b610d210ac42b0421064e0c9832084230b9453c420b879a29320a6c34f0d322a9435b413f96721f8a012c02700820094108407d847201f409f8179145504fe6b28df10016010403e4089891a0c8203ec239196608e403e84f5154e094409f8089041504fe1d98218827737ac09d814d1bd101f66b2823900fa04fc1288149035901f654682510472085410680a9014609746b2807d04d60cf62818469067a37c210ac2391b4e13bc27d825d1aca08e403e8df104d6085212ec17503c608e4542807d1aca28ac6f58b2b04b90f461a786990d6e128432442f1948a34244a187fd0bb6293a12ec4ef09f6085610a82b108d108f625b851f0236115210cc39d0b9506de29e842502e715c419e801a81b70b2c1628c8e80fb01f406d817d04d5036e11c8cb300fa0eac06d80a70152010206dc23900fa0944108817304f2004406b802280fb01f406d8219075a08f465940db80fa08641d7407d80fa21c4044c17504d501f61788b41047232cc03e8441054222dc6f5407d81b608e4659807d04a20bc41dc8b4108d209746b28df105120a2c14381b702820f44044834b8516005c00c8d0506950f4611c80c4872323641e588c2836f32cc06d80c507221234044c089036d0e460628a8509de172c06d850304de07740b6810317ea022438c42f185e208e424b825102922ba206dc0a701b50bc65a0823908d20bc42a4825d07220c0430a82c912250e46234823904ba35946f884270abe0dec558839102d60f440448bf5089b230c1e688e287a312c406143918abe094467b84fb061633ac14a430b9562005c17182f30fee03e2178ca6f04320e2c2e58d15168211a411c825d1aca244c6f8856d08d2109c11c825106520bc4185830f09da13ec242820a84bb059412e437f830a2342178c32905e20c2c14a41a58b0606921b8c2a5050e0c0a1b2c48f09a10d8e1db874e86971b3453c43318aba12b2190cc7f09010c5e0e4819284d7094411e855904f106b624b82a115d10226293808908d106560d6819484bb07c433a41b78ebe0f343b7415997020af45c1410b9956042c6518b90825f04bc5c882c3171904be1638320825713e414a410b8d360af45c540df949e0f34507408f8b8a023a065c523074a0dc2047c08f1371027e3d283cb0f4101ee2f385fd1b0a2a645a1401f8a0e12846c7401d8cc2305c34a400f801e007c4b6400f80f6116c065800f003a027c1d2801f01be141c059852b0c4e15bc085812b196e31840bf806f176d04ae25084a511dd032e03d845b001e007404f825b19d20294050857d003e0e9406f80cb00f5042e095812f072a042c448412f91261e2c19888bc825723041ca88b081971d0c02885070a5618842fe8c9b0542006c09e84531b52060c0bd817d02b22dcc1ca8c0e813f027c065807a813f01ec00f801d013e037c09585070a56189c2b7812f112a1e3456988cc825f007c1bf826b11420d8c3c3412b912622d4460878b0a16073c250882a81bf118c03d409f99d2096c04880a1014a15f43a185070a5618842d1809f01be203c69d888081bf0dfc1968cbb07e5027e4068d3b10fd01ee00e800f013e01ec1d28cd280f7317c03d809f813e007c610409f803e026423a83b7053a236a04cc50706c901ee00e8099082a138466e400f801e00746ee801f0a4e0c5c03d407f8f160f343c8407b803e14bc31085a300fe027c1e6807a813f203469a887e80ff007c007801d01be1a941da852f0c4216bc2d180b900fe0f34409888516c634ec1a3845b0042237203fc78b101a21fc2d5812b1a7601fc04f40df8d4a118c12d8051116e26c406f814f027a0f4400d40df88c637dc6d481cd05ba0c8c672407b902634d4442400f801e007c03d83370696105400e8cfb025e197a03dc01d003e003c19b841509c201ea007c01f001e037c19b8df308ea06dc34040df801e007c12e409f81be027a007c01f07220cdc6f9838504b61a04091800e872314bc31085fd0bce0cdc20a8df500f5))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc0c8848d0a7a0b9c3578c9509020c6c1ba811d07d60ca469f401583220b9c3578c950902000400a80ff1555028e05a81470146090c13782ff1aca051c21881910a8e123429e82e70d5e2b141ce84ed09f6244469f40a3828e0bfc0518191073b0b9c07283c485ff13dc5628191873a0bfa051c0b5002235940a3836904aa064405180f7155600541e18481028e0e82051c3d10146098c46243d181ba123429786210b5e0f44170830114f211fc14b818309620fd43568ab5007e1eaa1fac03f10dd0f46246806518460b9c1d0c2ff05ce0e7635687d885ff1a4417f86a4832312341798a79090211fc0c8830f096212e2008c0111aae02141e98b0d0fed02d612a80b486d3051c1b4439b8f4e0f343d0436984aa0cc429381e3163209641d98afb15ee05fc0388a82828f32cc0bd85128147028c0a3427984aa090c13c42ed902e1ab404141b38aba094c1b441b181d20f2c4198261101903a64088261106d00b663183270ab61234173836919fa0c0c01681b3036213546b082ed01d212aa1c0c39b07021e221cdc39d07120e6a1cec7b704c21e321cdc39b04c21ee43df83350f6d0e6e3c78795066a1e321c0c2610f650dde24e807a86d30b9c58b84e509c60f041e386af01fe12aa1a5c1eb09bd0d06271830a867b208435687a086171abc562849d16ed0bfe1318820821b0b6408642f7884a1d52178c8330d5a1ed2171c4130d610ab66e08b508517122c14541038a7a040a08bc005022d0a566bb82ac8517018c6c842839ad235d212cc527074e1ab41cd425784aa30c2120c32d17d105ce0b9801b09f60ac41bb423b823a30fa069c22d01a508ae1bc839d045e0362114cb3710bd08766a68bad04dd083625686d10556304a0f8ca0b13d20aac4dc416b8e862a420acc4250cb105265bd8d5c826f0a0c69482da81470e7c5ae4005814608ec00240a38146090412c800503e21474582822a81b71a8406d815881531a7418140a3800a08a41788259029201f40028257045233cc6e98c2d0152028c0918137052a0834249816b0afa37c4349834105c60f1c1e08b6901da2ee4181416b8926096461681f104522b740b58ada841b08344d7825f12b1083610687c5134626a448589ad19be061457c8d30841b296c12f87b1041a35ec545420d92a6337c4a641938546110a0b1c2ab0471057e0af8163032505260a482570009052610681490515083e5e4806f164d083610e845f041a001410782f18a4607c45828a84841f0874293820f06f2364c1bd420f843a149c55083af1b26083c00281f1041a01f46798259150a02a42be813703e22a1409185070a52187c66b86210bfa0bdc520834f08f60d0400e82f085ef141c29486210bce357466f8bb304be253a178c25f12910a5614a80258156009214acbd1090d087600281f1041a0a2405740b1843a02c2107c20d041d0a2e00281f1041a2a12144c1650ce9097612f894684a3104c225423f86361d12108c31d19f9083e12c857d0ad90836114800483eb0f3449e41f392860f3449441e592020f3447d41b7963a27e201ac9db1459001601a84630009051e39283991241010e56a86e2800b00d422f807d000a0904489823f008500d603e80050482142403e814700fa0014120803513a906b62d982e70e8900d60d6807d000a00d422d8507029214ac313856f02f606dc6d48bbc836f2a2c12f8261094622220d6c005006a0524263817b0a0606b412c820f09f613bc0f981f51b52107c29e82a308e906b603e8005006a141c295861f19ae18842e684c7052e08fc0488c1b19da0f2c1a9832b070e225a0a3c14704be098444641479b3622820a0c723020b0f2c38f40d78ffa0f343f14035800a0904234800502fe00d40a08db3000900d601a8259000a090403e8177020a083c28482591ace035a082c0a91afa0d2c2844035800a2e94002807d006a09042844035820a00140bb8259041e359c01a8250820b0014102809100fa09044898503028e27542568ced065a04120a3c091084a14f428f84fd06562754082cc5f19da121414e83f281af09645038250814f00640f2404399da317c14e8c1313aa1c1462f8d990a0e0e84355400584b20012012c2110035005e14e8cec8027195c1824005802e00141b4801308ce0ebc6c9401380fa005c28180051a46003c1ad89d4800b004c00b8005014e0ea406b4005802e004c1ad846500fa001401280430419009603e801700260d6c0028465020a024454281230049041600b801306b61194002807d0087079c6768c5f182612b46d186d08027145c00b853d0026123430e402599da317c368829d04b9004e01280050026010c292853d0a06182414885708027004c021cd6d1be1004e0128a85028e083405180130a7a052419e4025800a13e42438df10016009400284f9090e37c4005801700860aec1284043800a13e42438df1035a0014234402582820942002c10508c2001403e83af004a03143824005800a2a140a38137002e0d6c03e81b70026010a0dbc503036e1422002c005051601f400b835b05110a2e22d851f002e11440028def0016004c1ad81f509ea13ec28f837306ee10041ef8d150fee354c17f82f7052900160f98df1000a010e02186ba802f133400b828b00fa119c144c9d50186003a11cc41308922c8c21a414d82560f34684857f0471) (q (ReplayFast.packedGroup 6 0x2f6a1d0cb5f05190e2e325817107150e3612a8568871707dc232822d075e0e2c5c9816d00e2322a1c1c1dd1bc50e060b8821a83ef07dc12a822d1b0232ba1bacbff17f60af45fe41f7845a32cc0fb437184b633320cdc49918f2066a1a4c499084604f422141f98a4607e2197c32b03620cba074c50b071214a431385f70556128c074844e851f05e4221427799f209dc15b828f07810c962ec859c862b09dc60f828506010c4e29e848b19c10c1e35e83f10b39054625084190c2e16c42ff85fb01ba17a431d832b0b3a2b3c0a842ff883e0c82036cd110c4217f42d7806c85ef127416d814c85e7344469684a309860734602406d80da12841e78472854715ac00d8dc7054631e216dc41f0d5d0b3e15082a30cf503be24a825b00a20c9c07783710fa90b2614b8b0c856719c4508421d8a7e123435782e709ee138c275821d09050ac62db8c9908dd07de1d68d1281ff07dc07f4149825a05220b1c12d02c50a9e2098db9182e11ba143c32d045308a46cc42758a2a361c591868284970b9454b4229845217b211ec12d03d62c1a0b9c25501dd0096012801b02e60ac411e42298ba20d4a107c28701e903fe09a895e80032b143578c9515a203fc000420785b6171c30841b1891a2b14173823e8317149c1d34155805e054a08fc2e1023d04fe3f6860e825f14f417b4113831e0a52074c1550435036e27a84e7136d00e629e803880d705f40bc8da8805307dc5a240078052014412d80070022003c29e81df1b52036c312817715de01ac54a40db8052001c008800f03be36a409184311b962dd414b82e105ca0d240bb8179076e141c0978d0c805300440078007005234cc31085e701d20b9c29e84c90d5e13dc20884e3078e18940788abd161900a600280db005210c4008800f000a15ac0b085070a5218840d88c431779036e003845f01b6001c6c983790022001400785070a52187c2ea8621082e10c42b581610362310c1c040f5854a35f457a40db8022003c002848d086215ac07a82a5009e036a07ac011001e33f41ba40db86060b9c1ba40d1809e133a067c0051b960306028825b19d20b2407c4029969e1ab41564007800e00442938431090a0eda00bc18f08a5001e00b800700a236dc5ea80691895005e003805104b600141c68011001e123429e8527086233a407c8085002e092c14683d31b96062c5668aa914ee0304382401780a2096c246853d01a2033c014818b152a019c53b40078022149c00280db0496001c0078431002e0eda014c48d06060c1c32d80fc802f10c42b58ced0e0a0a7465282a51afa00a4103400780220014293800f071a036c13a83af0a0e14b4310859915ce04fc21280070022149c007838d01b610c41db8275075e0014283852d0c4e15bc2e18ae7027e147c246831d098212742dc82a7002e0b42003c011001e15ac1c68527075e2b9c246843102260c1c1078d49054a152c07a8007196a1032089c011001e15ac2938431076e092c025804f00460a9408581130451083e551830681d300140088ced177a0f2c35680e88323123423f800114f1036e1c68011001e10c406d82e71ada15ac0b0832505fe1094639801507ba12c20b0c2e7091a0d5206dc1610022003c00282ff027e14bc313856f063a130424e842518e60bcc246838305ba036c5ed817f00d6083a0b0c0db000a10c41db8011001e0e3417f813f084a123420784090a9603bc0b083df0322030c1528383002e12fa0c8c48d031329a42584161871a036c207854b01de0bfc008800f091a10241898005027e14bc310859907da03fc07c80f7009602842b582b30022003c246838d084a29a42228431076e00142b58025054a058416784b70322062206dc431076e001409f80db063a001409f82dd0a5e189c2e18315053a01c416b4315802233b206dc38d074a10c41db8011001e0bfc29786210b321094222848d0742152c206856b06260e0c15983ed01fe036c5ef82a481b700440078005091a0c0418380db00960c521d0c011001e109422283a101de0044218800f0ad60a921d0c38d074a10c41db80050022003c2468301060e1854025838301b60c560bf817902e206260088507001e11ac114849d062a20ac00b8c6918ea062464042298022003c692818319da2ef41e586ad0352073c41b40db96b6036a09fc13f0d5a08a2110c49d044108fe11f847e873f0b9400d438d802233b41e68042819f033c67443758fb21ab4432413b891a2f6454b82e5027500460028010852b2d6414a436980a2123426882550c010bb6246806305c2047c24682e1061e0c02070c3e30b6603820d6c48d03590b2604283d2832305fc16483b680230044028849b03210966004819a832309540ee84d104de090c30040b5892615746814011828e09640a38011032202d417682550a5e128431085e71b0a0a5c313856f0bfa2d0c26084c305b20c740e68d83060102d605a8dbe86370eac65b42ff8a4e09d6218846880b713a402d41918aba09540f1827481df029457a40b58d5a035a051c38d07320e7c42b4015891a0b9c357839d09621d12008c0b50a8e35941b4848d0a7a051c12a80a3002a13dc275842d084a0044121826f043a0dd424180ef01ee2b5c05080248023051c0c884f705ce2b445b480e70022013c0554015814602d42a38369028e095421880150486) (ReplayFast.packedGroup 6 0xcac1a282a70fb60c7c3e3418b8762004a047c0fb030618fa009c013011e044e1078672811f0bf4009811305220144002808f03160c64340822310a9062e18c86810315023e1488051049e023c09186810316088e2978cdb0591023e14883cd049e36a40e6808f1b7a214429782dd0c420c742f38dcb16ea0a5c1738d8512e9023e6d481cd079a092c111885f011e0ba40f9424f88ee219401a868117d6093a17ec01305fa251412f867285fb004c089829100a20bf423b83210a0e34cc31085e70bfa13144cb82e7161a27fc14b803f13290c8614884770a7e126c00288390d02048c6d481cd1b7a096c2b085510d7e26dc4cb849d09c61aba17ec01302260a4412f82fd06420d06002813286430c6434042fd828a14fc148849b04b606bc2b08551136e339c1a08940859310e416483908523011423d829104be24f2174cccb1ae10a461e68045162a0ff46748923012235c412cc00510b1093e111824b87f60fdc22b422385ba0fe4126420f84be352a0e0cd3b0b4216b40f5825b08a6060c12780dd151106fe002887483772f043f240138026044e5dd825f073503d629c8c9681cf039c1a18ad08027066c2338012802b09840f2401380a2126c00a84ff01ea044c5588bb9002606e6028849b008a096c29f82ef078213b427d8d3d04b218c2089c04504b6372c1078b7481eb0114029853f09fe0f8c19d85b30a362c840dd8da91a9a050c1948dcb05fa025200ac46508c203d400a804d028604d414a404d891e096c0df81b9009a044a00ac053038213dc1738bcb002a0c3c5ba41c187822eac1748b2081eb123c12d805105ce2c3411f842b01e906be6de825f03e5066e23b825f028b24c4354413d8fb2124c61840db8ff20f343ef40a99b8a1bb2045c37d1b69018617081af06c1016e33d8222808b1264280825b00a201144db8ce701b6016c2788545028a078a022c32103361504674825b15120214125804500a21404030813d054226c454b82910bc2022a030c46319d2096c5448085049636a4054817d00c102a66d481c104b62a240228ce9010a066c2a0824b00a2126428080e5173e0cec1df817d015205ec23283ab06f62dca0cdc25b151201142768321028a36a40e0819b01ca042416f8b2082132dd408483c08337118c190825b151233a404281451b5205f412580618fee01842f0800502f62dd41e8819b080a0362125c24b083e12ec628813d002e006a125c2a10495066e12d805101820d240cd43d186522dd2055c0ab03610e4e1898952864305142294313841627720f7c46303dd082e4a9820b04c623c217fc5010625082e5068d8904150a8e1168d4e847b08b456180b3190906561138bf9032a09ba0f1c5010886150c27e41cb8166072c0b383208103020441c41e18486078c0f0823d02fa0f445a9423d82fa01bc03b824303c62e440f0ccb319e107661c18c5103c20e2c5bc82a3045a31440f0838b16f2148c004801903b10786245841f08c6116c0af843a83b3006c33d8b448147028c3b586ad072503de11e89e11a5e259c03e81e11a5e259c03e884f04aa08f44f08d330c4216bc2838497123617d404889b916ca1d3467480f70fa603741318ab5187a22c40c189df180a116c0ec82fe87af14fc54983d913662d2c203423d847a22c4131891a847b246c4e98b3102b226e4002884f0aae13fc28883cb139614fc4db87d304be259c29a825513be2b0411e89d683c3141c295862113ae213c35687d303c2048c6658a9e83c3014424d84d11ae505660ac81e0871b14041c6415987be0f5c4df846502b10c1e0f583f50aca16c20acc9c5138e05644e08d330c3e335c313856f09462a3c1ee895d10560c1c0e6851313790fd60c28bc71a750f7e1eb8463137d0f5e487825f02b210c454789c112ba0f5c4e389130a561ab431387c9045a15bc12981b5158627120dac4a3036a13021ebc90f03d605644e085591b8604b41228d4f0f910e8609686351a690bae62182ea82b311840ac41e1800a211a0acc1e1138a056424e89c70a0e1afc29586270ade36520f0c3a108b626fc0ac849d0952270c22e89c70a0e0f5c29581230c4217f456c818303c225741eec25f121d0e863e48005108e116c4df86ad08c2271a0acc461138e001442381590f92116c35689be82b30e84247845b08c2271c1d083b70a4205940ac43a188c2271c1d083d708b626fa1ebc67913850e8623089c713860014423845b137e04b43e485071a66188431386a70bfa15bc14b849b08be271425084c1085e0f5c5a1430392d2097c48e414f97ae20c209ec14f027a006a180c813079a2032152c3a101f9013e1818301009e0a921c8c681158d076e008800e832319dc461819111ee124c2ae8ce307960f3446c88e318aa345c0ed4191832200ec1c8419187be1e6a01dc44d05ce123429e8b6b1146338401d84e307ba06421efc8f5089a230c250819d079623641ef8b6b0076228a145c62f051635121bbc3270ab6124c1bb84d487db04b453a43df8f360f7c31b853f111e17f40c2825f15b2228c475825507d7157c56043df879e0f6459685528077230c29f82550abe2f8c01d8697063a23d447b88b3158223ac14e85b687a301cc62443c78e1e098439c41bd831a06f21e1c0b705b2083431643af8db61bc4356873a875b2ebc15b43a78a3a11521d2c02302fa))) (q (ReplayFast.packedGroup 6 0x13c6788329061e2f2a029c2e7091a1abc0d8823f0e8a13941e2830f10ba110201dc2e7091a140420f8465047e1d142b083c500c203c422040258026016c002800100ca0794029802500760204230867310a201b2040c0011b4100ee0008013033a016c03281e5000a00940f580530942061429f84450a1e106430b88d1016600ec2ff84ff0a3a08d42f48c8506562e82032c013000a073c12f80cd02662a742508d4b05d61194054405b8002066a029c001176500d6000846708c6001422f8053002600d46a58313074221d2029c47b04be02a201dc001022500d600986ad0266097c012c0810003016c22f80af00b600ec0b28001087607da000c03b00b6059411680af006a014c29f8255002606741f1833b0b6603840fc80250a8e10a4000806515ea046a012c22d1b49000602d803b006a014c07085b3067605941168005015e14840008013033a149c29f8429004a028c1d98329074a060466380d1022d0096116816503f214840b98d2b0049019611681f9000a05540c0828d1a56019201dc001002200ec057c45b00b700d4057855d04aa124c61880010a7e2a342488013033a149c58c80a307662bec116805a815f02d40578000816b0004069850d006a0bdc0098005016a03542958c450c4e15bc06f819f0986098c0f940df8a1a14ac313856f04c607cc06688d10982245c18f893e81ab034c01a8005016a07a4000850d0426125c009819d0a4e0b9c20f82db035a3254145823f0e8a110c0e583ab06f6060c1e280610a56346414b80dd01da18843138bf501aa16bc2e1817f156a2d1c0f9871d0e521c9452e872081a7034c06f80e7800a0c0206fc013000207640028dbf10de04cc1bf881681a700d417b80010a4e039c0ec80b3045a037c0bc81230456193c65b809101a60eca06fc035002606740ec822d01660bdc0298c6f01be0424642819900120442084c03500260004293819f191a06140708b9b0635037e059810901bd044628081991a0a2ed421186cb180a0e2a084c0010a4e04242e48cb705e60eca073c03505ee125c000807f1bee044407385070026237c29581850c4e187c468856f19ae036c46e411180fe09540098411083e0c1c46f40e785ce141c0d68c95047e0f141c2818301ba30a205ac2630265016e008803b866e098c0544001800206fc0028245006a095429f8537092e190429a85590076000400988171b7e0614250805b079a216456c85fd1811016e0c2886d10ae192414e884a80770d04000c0350a7e09540008501007602d46a5403b806a14fc000849101ce284c02d82b304c6076401d405b80260614235800101ce00d402981eb04aa06742508263089a08b422d8313047a143c0cc81111a0a0544004805a81cf00d429f850104aa02d62ac85688003000458a8245006a004c0ce80a90a6a02d40c2853f0c82375c2ac8255094209c45da83b9190902d65798a428003095401a853f01ce14dc0098d4b00022c6c15940018002039c01a82550a7e14dc08e80b5180e1aba08ecc07192902d601a82550a7e14dc1738013033a352c0f58047038e07241ac831707c2047405a8b6909da08941318190816b004c096818907260cbc2878b0e8003095401a853f01ce14dc0098d4b0aba02d46718b1b00020aca084ca49079a2822073c013025a039c2468d4b173a0aca073c53500261524096849301ce042409e84151aba17bc2d481450526118445e4145879a2d8c100835101360d1c62084610eda23741238519143504f60a283cd16150426009812d0462310c08485a70bd6357421c813d028b1184504413d879a0a744e8410984aa34d40f98c090199039e009812d0926152412a824501ce302c06f40e7848a004c096810903e6039c0d34109848a004c0968cdf0bce183424f84c301cf0734663407f90fe0f344424035800a219400980e70d2600d40db845b0d5a0d3a01ac00510ca039c3498013006a1adc343834f03b21a941318144806b001443280e70d26004c0ce846b0d3201fc46886ad006a12441a7407f81ce1a4c35b800510ca0954009854100fe04b41a784630b8200d2073c00510ca004c0ce853508c21adc34c846708ca05340a4834e80ff001403f88648107065c031859080ff2d840a24013800a04f40418693002601fc1c1834f00a2126c43286430d01020e041801301ce151c1168d5481cf004c03f849b04aa30c4073855d02120b7c5ba8a9719e206e2084c01300fe126c02880830a7e0424117822704da0dc2084c05304aa2a2413780e503ad039e04180130a7e01fc028849b05ce039c5868b7500a606cc06b830f031604246c087448317151c151410989f213ac216847913b2114a06bc2e709361abc24184f7031a04245684083827a004c04180111a9604f4009801104c61132041c01300fe0e0c0418336815307d44914083827a004c03f8383162a001467480910cde316a03fc39b0106098c03f4083802608b4009813d0152157406b81bb0fb209bc0e686bf153a127410e808281b712845f986c4815304f40dd87d9002634cc310861f0bfa335c0c580d7016a124c671830b010602a422f80da831704f40dd87d9002609545f2849d0946128406d8cb9010504f6009825509fe14d42ac818b0fb2020c09e839b0a7e035c2b48633082a118406d849f000a091413f81eb0a1e30242f381010866) (q (ReplayFast.packedGroup 6 0xd6048803483373384000411f87d6000202bc00510650156031811e8093124c69b4047808e012402a805714d9065e024839e8323321c1338c4683172a6c00641898506198a0b9c245018105066b48d9882370cfc1b9410995fe295a082c00510c5039e14e8c4e818332cc0004081800a04f202dcd5d102d014e002885a801b0004006846500b50036002801700a61cac0a0871f01b6016c3938105025a00341d1872104ea1184394400d80b6155c27f83d7001a1c8439682750101003606085e70c1a12846068a8b063a003438d405381ce1c9c231805b0aae050420f845900a5039e08280db01ce0a7438f410580b6119c06f872c81cf10c4002801700b606746ba856b0bce183438f83cb0e4614d40b0871b063a0c9c668872c8073096c01c40c19aba0014096801681031174394405b8182046c396804d09461ca4212849d0d5e0502026c0e701021c9c39785071a86013402d40e782361cb439781090c4e15bc260831d0c3e335c07387210d861c8c56f80c0809b1cbc08d872d0212030430f8cd701ce1c8436187230c4e15bc26181cd1b9a0f3c091804c8103046c39680e70e421cbc06d8389020a0204395410581b60424313856f02361cb4082872305b612740b7c3230981046e23180010e4e1cbc08d872b02de016e02d86d882df0424310816b83be0dda08dc4890e4e042430f8cd701ce1c84397805b0db200b439186c3093a15e202dc6ad00b50426699872e81cf039c060c72b01821c9c39784630e5a1c7c06d839501030c8c04040e780021c7c57380e68183001439780170d5a1b6469986270ade1a040918da903be1cb4060812681cf0f2c39140df88ce037c08d83b10212126c06d8461062a039c394825f0e79039e073872104be1cd2073c0e70b3a128c1558c4f00760f546588297053a0c740598cfd0ea5046e06f83b1046a1c12084c5570a360e8c5cc8d0b0e09037e2ab80df0dc2146c1d18d0b17321b6c13086d681bf036c23386eb0dbe0a7462784610dcd036e06d80f70236037c08486dd02d61cc403e80170d5a1d3a084c16b0e62036c07b80df0e9e042400840db80b6037c3a7816f01da34cc313856f01b61d2c35686dd091e0d8c34081230e3a097c39881b5045a2f140b2874882df036c3a5848b0a0214f40008ce102dd037e23284ff02de156406d874b00ca1b7438e807d002e07ac0768a470ccd036e06d846501b6037c1d8816f8e6205ae12f871c82a7119c07b40df8dba001400b80ed02a603dc06f871c82a7119c06dc05b01b603dc231874f01da34cc35686270dba096c24a81df08be2f9c252874881b71d3c06d80ed082a0fa43568a9d024636ac36e40db8e9e10c46998a9d0c4e187c0e6856f19ae036c3a385130e62098408841518bbe11220a6c67d07d9010e2ab804280c3122c0304149891e06f20a2c50b185d04f60478878827712bc63d411d8a0205aa08dc46301d904460768111022f1194000811708c6011408e845b08c603dc69986270ade046c07b825f036a258a099c0790d79047607b82550abe0bfc116845b034a2f9208dc8f90f3e073c6b5845b122d045e4dd8501092e0f2c4e6853f19c20c0a088c11101d9044e12a85368223118c232845b01ee22cc4568d330bba189c2b783cf094601143c48a8b0d7a224418e83f117c622a2084c55d054503b60848961122a03b4000410984be2452078c3a3173103b60768263107e22aa076cd891225039e20984a30c6e18e431d85e70bc615bc6cc836d057a1302070c1650029037e5ee812d1ab5035629c8b7e806f049c01b8ce880871564021407f84be26ba032c2530071016e00280168077128c171860b0981005e03f870100b61c0c00b803b0df9016e03f870100ca1bdc37980d50dfa1bd414e8c4f00b5035603286f500021bcc4f585570dee01fc38084590dfe128c15580e104ee035429c8cc901be02ca070c6f700fe1c0437c8b71064a0cd206ac6f30dee01fc13b80d501bf107c02940d58dfe0aac03f8701094602cc65840b58aae0002032c06509fe1bd400083cb0746155c1eb86f880cb01fc3808703002e141c37e86f3055a14a4313856f00ca205c25080b480cb000437a8ae700c901fe03f801708ce1c0a069c4a10bb5005e00b86f101a30044066cd89000100ee37982ad0a5e189c2b786f5016a127401d82db00c900ee40b849f007502d602286d515161304378831f04aa1bec17f855f0b82205a057c7b104be1f12009c4a10936004a054c0051031023e42f8b37105a023c24b853f0a02217c1e6887319c2365a047c08f1ba9028e12f882c811f000443b8d89000d016604280588103128421f407b864e01ea03fc4630df901961e586f880b7118437f404f87de000201dc45b0dfd005e12f86ee80072a5c172813b0412005c001403584b601440478452803300640058152804b111c5cb40159876005403a817d18e100560378b6c802710540288b01063a0ac2000c01304c6004c0008014802700940738013009e009401a8df7039e1a94000805b089a003c00382e7066e0d8422d849d1b1a00ea02dc05b08c200ea02dc025002601fc0f58a4708ca0cda027c025000205ba01dc0251bc100d60128463066e001c233844c804b000401a81af00b6004c0ce802505ce00ec0b28425192a08ec240403b80b60094000803b05ce004c0ce856b091a) (ReplayFast.packedGroup 6 0x1143fa8497088604540318ab3127606140bc8585005e00ce019893a822b24ec0018a35008a1fd40698a3d030a125c2218115006605dc12a802d000628d425e81790b0a0fac5178329063e320a069c06f0a7a000c51a8497127602360008ce1006500be12a811e800724ec01785fd000628f45ee80130fe9000e01785a30bce000c3fa8005188621aa001c00302460232001c6c1000621ac6658a7c811b01441b28032800710e414b800319d100ce12f8990805f1834019808d00262a5c0938dcb147a0c74260849d1a3e33a40178197010a30ca046c00510d61fd4037893b03d62b2c12f8a3d132214f4246819a806724ec14b80330fea2c440a7403381a6183408c893b00262dd451e847d031e045c251839300660014089886a80672dd417282e10c32014412d86c10066264c04680fb84c62362046c06f0a4204bc043808d01f5045e0698013147a063c306811916ea0b9402882971276130c0e68da9024600cc54d86bb10d5034e14b80d3024624ec0028a9b10d5034e14b893b0c1a114c3fa80d3147a123408b815304c62a2c26182f511b226440e6822d033d054e49d86370c1a045c53c826309822a2c21288d91322082c6c4859d07e228ba0a7c00510d5046614b831d05de299426080c9147a12746398392822f127425181a68227332c0e04111853a00b207bc93308c624e2077c46310cd036e1e5818680df01bc06d817f15de01d45664071858600b2037c06f01b629cc03a8a6a80df036c038806f159103b6160802c81d72564250895681b705f40bd8a7700de2b3205ac17b0511029e25280a6816329542508a56814f128c52c407b831a2ec4309402d805a05cc08b807b12c6097c48b4093846a2bf203dc07b04c6029c3cf807b042602d203dc07b014e02c43cf878901261ecc06d802d01d6044a049c0a70162024a075c02d0a7e1f2c12f883f0f6502c625184bd088a036c01684ff0162096c01c854f01662bf411a80b5805a0ec436840b1816a00b2053c0eb01de03dc053802d0222291c09681e703d621f428e8235016103ae00280a7005a202c40f825f1062030611880c0814f03ac07680050d16029a06dc0db023200140a741198232126c06d81530f6612344b28acb03d623e20a9c543005a15340a9855501ed054e0a9849b0125054e175825f0942123448c414589460baa08cc49701d9045e230802c81df119c01640eb88ca00b206dc173005901ee0a9802d8362036c002800100f603b469986210bce17f4016805b102e141c20a84c50ef6007c07580f71712097c2498327093a0464418402d8362036c000807b01da141c34086ad1a66187c01687d10f8e0d2c075402d824603b40ed86ad1a66189c2b786210b46179c016803701ed01ee0d880db0002118c07b85010862125c077807b001d03be2af825504ae17044e440db800206c408b83b71b1200140a781b1022e03b406d86ad01de03b407b8681024634cc31086270ade168c2f3803681b7045c07681b1000e06c408b80db000103be075825f0f65036e0ce802d81da00b406d855b082e03bc0ac87c7028a097c13987b2833b34cc3108005091203b40ce80011886367419382e70ad60d5208bc11700020bfc36841b1923a06c40008d89115d06c612f8968832704b4635414b8296064a0d7c7a91296073c48141ad9666061a0cfcbbf033e28a45e741ab89160a3a082c1e104f1019628a8240809f06ac027806508ca287a032c00510c601943f4804f0a6a288c58d892e80cb013c2ac84ff020a01945114105809e119c51284650026287a027c105072606b450f80111a6618840278a1b188637443f441ad892e279428080010796285429f8ce1035724bc12f897e830f00140c381ab12e1061e419818712ee00ec4bc8d330c4e15bc31085a300ae06b414b8127024634d447d41ad80ae00ec4bc8d330c4216bc2f384390246114c0c188fb186e2ad201dc03b08c225ca02bc03b12e611840d589710f6a25e4356805683570a6401dc1ab007625e20d5c18712ee06ac3da81d11ad506ae47d8d330c4216bc002883316c2048c0b1c0350be900ee01d846512e100ee4ad818712ee000401d8979026734cc6b586270ade04ca01dc18712ee128c67680051066155c6c583a312d6313c01d8163052e0c746e587b4830f00040f7846302d6119c4bc416b800a0bc44b8409f82ca30fa026c33d124500fe002879f007e000414e8777046e00341cb809b046a11841ad87ab050e1e8a01fc79f053a00143bb87b1072a14bc01f86210f56027c2f38d8508661eb420884d919720c2c1f9849d09f6026c336804c828b1e7c21881450f5a0c9c2b58161013d03ae3cf8005123a03b4356881e817309a403481aa814f098c40f407b84260442016c02d1b1201ec09681ef0f66024e12f879e80f701ec22f8005109a0c9c01f8adf1b3901ee22f802d000a34cc31086270bee01ec096809303de1f42049c02d026204a409685fd0bce10546c2809302d61f3a049c213094a19843a8847104fa03ac0e1858b0126164c2fa818680f734cc3108817109a1294249807a805b02e42188005035a211415685071626205c19383cb109200b417380a702c106b66998b610c422a7c04d890c834f30d41c941638a2a058a0d2c8690fe61ab451941a387ca333a0d0c9ed144d035606a8b86833f2efc0d081a318cd)))) (q (q (ReplayFast.packedGroup 6 0x126c29380470ac201ec0918da9024e0734261849d01ae030c07e80f90062016203dc05104b6126c21a843908220a5c03d8dcb024e0c1434e8143032e038c07c4083800a001c69986210bce01dc0ee8da90246020c02d40db84aa03da04fc3c1000501de0688005013e053c0868d330d5a189c315808f0ade16ec66880770665027e002814f01b6000c0a980071a6618842fe810d011e20740998bdd107a205c212830b09f6027a0a9c6ad029f053c0d6814f000a1de43ce80071a66043430f87c30a0e04cc3df8165030e05645b284250db60c2c119827a829f0434699862b0b76141c12f87af029e09a403b8bec829f043412f81d30f5d04360028153029e34cc30f8ae30bfa179c00081610f5a1ddc3d085071b0a357426f829705360a7c0f6810d062105860a9814f1a66187c002825f02b31e743bc87c1030e141c1a54153800a00045718c43029e17f42f388171b0a0a5c18882d9164a198422f8828829f00040a783270ad610c40b080030796097c0b5414f864e15ac29e848915ba10c419e8161007505361be802c825f134c58a8265025e23ac131894c825f36244d140998936026208fc8f504c6255a08cc25b0c01045637280df0dd5042e096814c82070004081810b046e12b2085c7350206155c0168005106a04144be81870d1e04b41e587b7000614fc069410588ca040e0168005106a261408187350216188430f85a319ae04144be8463092e01144c187b7030e367c1e5800311fa34d403681231302116c03e8233083e0e1c0af827a820b261408586210b5e168c00288350d5a04143db410b805a26146cf8d10820b00d447e4103800a20d469986210b46061c04d8d3b11f901be0378d06807301bc01c40fb80de095a07bc06f088102fe03780be81e301bc08140ef80de2c0a073c06f1a81034e03789b6816f01bc365408780de021a04cc06f19e9024e0378cee811b34cc313856f1b5d01f603e8011000201bc007849719c213cc27484f109ea078c2a282f5016d01f604680030022011403e83cb1a66189c2b7809311821e2c00082ff16de377c22d88bc8127004404680030796000417f88b8811b141c29586270ade004420f807d192a0b9c357849d0306125c0028527005a000417f845b0e8a0f6c06e816f0c4216bc09e8ab50e1a223203ec4630023001c0088c5e8067098445d4011805a00cc03e809300de004412a80990dca00042af84410ee20234393409980221fbc00880990183376445d40998a0e004468886210b462d9457588868127351c000407d9786000201dc3cb000500ce03e8011102a098c4134003800600cc01d889680070004662800280f3042c016403b80760304001403b800600b401980d31316119c4c7807912f600ec23280e7131101e60168033000608d4233898f06b6261c18f80d3131600ec03c8465131101e6016829d019100ce002810504c2000c0198079046e000203cc0330002000c2df89fb08ce118418e83cf11ae36e4469403380f2024c04c812d0066034c077868f005903be04989f3028a27ba049c001012603da069c4610005024e001846101a6000c2ab80f100de034c03c80930006155c01c8467005a28ec51c8a1704ea27ca049c06f0006155c01c84bd0166024c0098a36812701bc00184a3012626da069c06f0006155c1328ab7136d026612f800c80f3000c23280fa8067119c001c003006601e4356811e80f301e42318114806700cc04c80d3008a24ca069c033000634cc31085a3025e026400280ef00f1026601980d30132000a019c7a50066097c3dc40d38066053c069800300f2054c2318115091214f401980010d5a2b7408c41538066263412f8936829f01bc03c814f171e02fc000414f829e00140a9414f829e000a0a9c03304be20da0a7cd33029e188201acd351a76048c01a40d381ee1ee203cc003000a01e406981a5000a034c43480031a66188449c814f8b4604be0f581fd022f048c08940d38066000c08b811f0d5a04bc3dc8d330c4216bc069816311fd04be0018117023e1ab407b81170006047c69986270ade18842d185e701a600da08fc033000a04660828836822f01e408ac033131203ee12f893281a7048c002807901a603ec082c25f104503ee0018b610d0224ca069c00300f2001401989890d0220da03cc03301a6263c019800308b6262c0168187072a165403c8d6a81a7034c12f893881a7011422d80d301ef097c3d240d38006073c12f8d6b126900ce01980d303422f0c01980d30fe20004037803301a624cc0028867000609542af8441011a28c2069c0d10005020e0ee8005180a0da2019c0330106000c1c18431000a095423188690fe628ec07b808d9a6618842d785f50aca30f2041c00100060014041850704aa157c2e08769102e24dc5b289f08107000c283800100c7090c2af8dbb020a2c24206403385fe0002001c003147e00cc2318a34806724ec07d8003147e00cc2ae806305461fd2031c06f0066000c51f8255066228f42ae84930a9e24ec0c28b1b10d606541138ae4805f117c66b83cf0441000e0018a3501a6011401782a1092e28f425087f5097a24ec0c2806308b602cc0418aec80c701bc046402f80de034c51e8003146a01143fa8497005e13c4210841d09960e4c025893b0c2e0614301859f00022ae46708990805f000c51a80d3147a) (q (ReplayFast.packedGroup 6 0xec074803b000a008412f805a8043118c003803b019e00842d385eb04be03946ba8034804300ec12f803b08c6001c06780e5006a04b401081fd0bde2bc2010c59f0b76118c003812d03fa136c05c8437039a179434b802f004100ee002806300ce061c067800108c6001c1e5808d017e2c4401d40cf81d6033c0c340eb819e03a612f801e81cb02fc1e5808c819f118c06740e380061d12061c0c317f5038604d810a81b7102c5948a8681af32f466083bb1871034659f8c2b0162309a067c111000d033665480ed1961032e0768dce81872cbc0768bfc811f023c04f402d85a600b2060c2d1005902de162802c81630b1c01640af859600b2056c2cd005902ae1cb802c814f0c7c01640a5857e00b2050c2ab005902761c7802c81330ed43fb400385ce000a04bc0e50005023e19d8002811b14fc0014055891a015202cc41f03550126046813d00b214fc024408d8092023c02d808d0a7e12f41738b75061e097c031809906510236046808f802201140098006811b035c024c0490005022e0c18a7880af016c13180570002097c6c48062809b04b4175849d186a060c66781a30432166a024c3cb009900de22d800680230044024825f006d001e003812e8107001c075407f800e01fa03ec007015d01ee003839280ef001c3f5406d800e296a034c00713a9019e003890a80c7001c421405b800e20ba02bc0071035013600388608093001c4d6403b800e1f1201bc00712ad00d600387b08063001c4ac401f800e24aa00dc0070d11004600380cd023d003e05380b0800f001c022800e800f004400f800700361cec12f87268037006c28380310796000c29f8001001e02fc1cc8d110c4e15bc31085cd0d3e048c5b2809b000e252c36384dd0c0e049a018c01f000e319200fc0011786003a008c00f008a34cc31085a300360044101809119d2003a008c0110466003c0918da9003b05b410d400f800200d401d801d079e003c00f846300b5007600f800f083e314c25a400f806a007c00e8037001d007601a801f006e00d400f84630796000c0188049003a1ebc3d681d315390076699861f19ae18842fe804d0d0a255424b845b12a2007452884ed09ee13ec1a181830296048408e404d9a66189c2b78ddf039e2a7422d894e80931e74483890903a22a72018c0350796000c69986210c3e168c283801f08c6006c69a8d3b16ca097c0918347069a116c5f4802d092e10440a58443054200c4082804d00921f0404687be809b269c20c89aa809301b44d2873f046603a201bc55f0796000c29f838c806b00d40c38037149601f201bc0351b12061a01ac01f08c6007c22d8d330c4e15bc12f89250f42377c49440218ab6012200fc0050042007c003897104be0132010c0011b12001c060801f802200046c4801b0002007c04e80971a6618842d180070a4e00d4119802d00421ef44818d35024a00dc08184171a4211a201bc507000e0e5469986270b86187c109832d17d200dc4ce8165002a056c2c5856305020aa4169807305a100de699861f0baa001c074808b17de2682010c0350036000400f802d04be001c69986210f52141c119809d012e18ac2dd861f0baa16641e583470006032c496803704d202e403481fb035204040c18411192a2524010841b128e043c0704037800e06bc34b845f079e022c4a34035800e006c00f809b000a1c9c12f83ae803f34cc31085a3003634ec2e681ff0406136c26e806707960d4c0018297006a000400385270f52007c4a5855b064e159c236840e803f34cc313856f000e007c4a48d8919fa194c48140359a6618842e680670796000c29f801b0b4607fc26e8353052e135c26d82031a76189c2b78001000e08cc3d480351296018c00f8903129208446684035864e03bc3ea8d930d2e0c4401680f306d60dd200dc001000a00d4022801b0efa00dc0478057102e2a740e681cf0a26061a02bc005006e023c01a804500361df417f8057039e35ac22d8052803700ec0008035000a00dc047801b079e2c7c40b841f18a600d4000803716ee006e002808f00b6205c00d8067872a00b202dcb591aee0114245841f02960a5409c876108b601f416780ab02be13b4112401b9a22189c2b78b591aee001423584a1153a13040e6831d0a26003c253833908b6006c0908183119e20a412f883c806b00040038005006e209c01a805b0abe036a02dc005011e001c40b8a9d039a144c41d803984be209a01bc0070002118c12c855b000a0f2c0018493104e03ec01ac25f107500c66ac89f70e8602da003c0071a6618842fe841500ee016c34081230bce02b2003c05b0d0234cc31085e7000e189c2b785af0b4601dc01a8036800f016c0ab807b01a2016c0038d330c4216bc2d18077007200d42298ce9031e08cc01880a1014a24a404a831d005a016c69986270b8618842d18395053a0f2c62682d105ae000c098812900ce0b9c041813703da025c0ff408399420bec5e9403980ee126c03d804701a2016c69986210b5e168c293825b00a200d401c81490ac200c4067869d08060e746e4407b9b6201da01bc1231b52077c01b895480b7001469986210bce01ec02d81230bfa205c03b84150159020610a8a6280f701dc29e80830a4e00c40408059817e0002018c077000e03fc69986270ade18842f384bd00ee14f4069805104b6) (ReplayFast.packedGroup 6 0x6c01180bb0016073c60e400b812203a43ef87d70142002a008c001003603a400a80190fbe1f5c00880a1171900660008019013e00c400d80e9039e2dfc0ba816d00b604045b382b9004a04b450040198062006c074800503e228143f18b8d025a0adc00c8b66804f03a400d8035006200541bc80c7017a008c0f88a0b140a1f8c4f4812d1886175c1b382388047027c018801b0046128c50087df188616d2011c09f00ba097c3d0401f8436002200bc009017e087a005cc27188e02ec5fe40098002006c074801500120414005800501c601245e680fa8017006c07480150016004606e8c1f084d002e00d80e90012041406e80d3002a038c0048011179a00c4086801501c600140048011179a005c00d8031002601e41ff831d0016007c36b870b00f60444359400b802a038c3ae81110015007e00a80e3001200445e6801b003e0984041401f802a00240088bcd003600c4009807907fe0c7400a80e3000a005c005868b005d004600a801b001200c4009807907fe0c740748105001600445ca80cb171a2cfc1af80b5003e044413088b4803f02d413088c6802300540718005155e037400b80d3000e055401b812d0022007a005c0e9002a038c62e8c25193e329c1af804f0ec603243b24009801200540718168801305f400a80e3004600f4074800500860ffc1528041004e096c004800b0cfe03fc07c819f0332016407e801501c63094653835f01d9010e00a80e30046001452982a4802b02b40588001002a02d403f80eb01ba01a427585050086017c0688095079e005403f80eb0036004c03e8b55016e02240b380f517e9010e05c804302e203ac02580dd00d21414275801500fe006c009807d011e2d5405b8099061a2fc205cc0eb012a01fa04cc0dd01b6013204acdb9011f0f3c0684043802a02d403f80eb0062006c06c80c5010602540508413094604fc260401581d6012c00d8013002a03a402183e70205010e00a80e5002603ac02580e9156202e40188ceb020e0c24186808f0236026402180fd01ad041e075804b00260ca2081ccf106dd0056075804b0036307c00a81170321034606e840a802b05f40e6816d002a03ac06c80c500fe043c083824c802b03ac025801b183e01fc06e840b079e036406280d1002a085c6dc871280ff0004009801b020601fc4774103802603a4075804b0036307c081807f84c201fa081c8cd118202840a68cac80ff03ac025801b002601fc00080e9183e02d40508cad01eb053404f40eb863a03ac00040ed993e05a45c640d585f6012a058c0e9000102b60818000814b02c405280d501da03d2052c0a5015a2e0a058cb81191e02c4649409d81ba0002021c043013a03c2073c0dd15020452023c0e7008e0f4a08cc0d31005045615a840681cf352410280e681fb03c408880fc800f0454003401180222afa08bc0110419035606a8006822700446cd40f581ea001a06fc0df000d010e0218006821f00441e3410d80223792082c0110785040e1d38006820300440e240ff802212b207ec01118bd03ee008870481f300445de40f1802233b2077c2bb000d03ae16a800681d30d6c00340e59aa2001a071c3a9000d03762ab8006819f14cc00340bf8a3a001a05cc51b000d02de00889a4816b0044081409f8022061a04bc01113410256008873a812700443a0408b802220f2043c01110810216008883a8107004439e40818022267203fc011134d01f6008889c80f7004438340758022226a036c539000d01a629d800680cf00443bc406380221efa030c0110f85016e008826a80af0924003405180222ea45ab404d891a038a025c35d02fa322403a8c4880930f4c6a480070a62011e21e8086808b08d4003403b850a307c5fd80af17fd00de6358c6901da2d9a01ac50f0a22013a018c465000d00be08886de80432cbc05b8bfc803f1b5c096871080371184003401388ce001a008c1470001001e0008147000a015c0088007083e006c010848d002601a412f81870796116c001815f047e0d5c04f40078036001c00f812d00f9007e00d8007002607ac008848d00d2370c03d8521084a059400f83cb00060d5c078401f8026097c0c3401b8022008424680470a7a00140098069009201140f580070226048c69a8dc30b4201ec2d68521084a30cc67480dd010e2ad40c180808023001400980110036012402281eb000e045c6bc401b80220014009802f004201f402b801b00262c6c01b401b802201ec03686170bfa18340e884c28027001400f8067004200bc034805b002600d400d80830062116c175800680630044033821300f610646ef860d0c1e0f2c2fe85e314a219841b682070ea1006e01a805b00ce006c025803100f6128c1758007083e073c6ef860d07961664001808b035100c62468067006a00c402d401b806a019c02d801b091a00c622d804d000d006e246807b09460bac003841f00c21d141e580028027016c00f802f00d2084c12d804500a2001c009807b0a1e128c17c82af024604c46d481cd0986183430785a30bc616940ff8251053607b40e14013808a001c00f802f00d2006c000803100260042018c13502860594028849b04b614f46198ce9023202141198095032e09ec04983cb013d006e034801f003636a40ea8453186602d4556813b0796025c590402f804201fc01840218002))) (q (q (ReplayFast.packedGroup 5 0x15bc66b84c10cba1672001c0170062001c2228033001a003c00a8031000e0024008809b04c2000c0e78da90f25000e000800b0b962fdc001863d01cd006604d822909ba006200bc013002e02ac00f8017015600c40038009021a007428781110826366406485e500e2054200fc0070012007c38b4017800e03c2008c00700a1000e008800b17ee005c001401f84c2024a00ec007003a12942518009002600c4054871711e623a4460809b0222042c3cc80ef0001007613084a30026044a00cc347068a05040ff4003814a000a00bc047000500560bf80028023033c001400f82f6000a006c1770005002e03680028013015c0014007808a000e0098009070200440058003052e044400382ed0032002400d8d270971001e14b80010062006c07480b3001e2e5c05780cd183e012a001c00902ba004400580150002038c05f80290062006c00e801f000e0f2c01080230946000c00b80250332026c642800d030a1dc2001c011001202fc014801b0166000c5e88480804b0054071800519523524601402380020054071800b003600c4008800700420974040402195fe04b404d818a800f03a401a801501c600241bc8007013600840278801065a0d4c6af803e80430024074801506f2128c01087e7065a02841a985cf0ba617dc2d484b3089100866cc83bd007d007e008800b001200c4002801f0f02019c12f803e803f007400080e9003600d40188005003e022c12f8828803f03a400284a3003e00e4042401f9b32104c2f285e70bbe18342248a8b014202d200ec001003600440058031000a00740518086803b03a400a80e301ba001400e8119000e01dc402841301361ebc3c180650b41007600a80e3003e026c00e8108803f1dcc096818a803b03a400a837901360384510832d01420d4c2e785c3018201cc016401980160f2c00bc01100aa006c02684f9002d004600080dd00d60574069400b800200c400d80e9000a027c005885910be014c42984a3006a104c050836d047217cc2f181230bce183c6cc8a8b052e049c3be400b8016000406e801b01de02cc0958afd01a5002e000809f0062006c00a80e300161d643ae8757028a1b7a005c001013e00c400d80e9001600443ef87dd0fc61f5c20980a106da17e42dd8d008023000400d80e90022006400e801f0076008406a80c2803f00240ae80dd0062006c00a80e3017e001401580f301ee01ba00ec001002200640118009003a007a011c00901d202fc0148031003600140aa87ff0076030a00fc0110302071c0cf401182e2007a005c0010062006c074801501c6009c008817d02f20eb400581f1140a064c3f1400b813e) (ReplayFast.packedGroup 3 0x6242e580d300c5000e000801b0101000601880070022002c04e8013002a005c2e580010006003447488c10136044408580d30f310036000800b002a005c2e58013013a00c40088261013e025c088818901a60182001c001001a003c0098031000e0024008875d0e2e1dcc08886651b521baa000c031000e0024008801d0006006403d871105d6037c00040198032000c01880070012004408680070012044434580c901be029c08740198006001c00483c88007002c00a80170b96027400380110006007c0888018803f007404f82eb01a609843c54003803a02740058031000e00440008003013e01d457585a70b42)) (q (ReplayFast.packedGroup 1 0x2600480110002044400683cb011a002c0108794801b0984001400b813a034a001c09d0006027c00080110016006c0048007002a020c03e81110156) (ReplayFast.packedGroup 0 0x14018801b00120004001800704c222f2004c00700060004004826111c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22862 : (runProg 6 (evenMask 217) (s22862,get4 s22862 0) p22862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h8 h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s22862 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5298,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5774 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2486,(R Z7133 u28 28),Z2486,Z2486⟩,Z3806⟩,⟨⟨(R u1 Z396 1),(R Z5422 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1669 1),Z6012,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2767,(R Z7644 u28 28),Z2767,Z2767⟩,(R Z4402 u93 93)⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u95 95),(R Z5514 u93 93),(R (R (R Z754 u75 75) u80 80) u95 95),(R (R (R Z754 u75 75) u80 80) u95 95)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6632,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u126 (R u121 Z2996 121) 126),Z4796⟩,⟨⟨(R u84 Z1017 84),Z5621,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2246,Z6831,Z2246,Z2246⟩,Z3437,Z5202⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5330 u93 93) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1391 u75 75),Z5804,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2541 121),(R Z7241 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R u78 Z467 78),Z5440,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u102 Z1744 102),Z6148,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u63 Z2827 63),(R Z7742 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4506 u100 100)⟩,⟨⟨Z859,(R (R Z5544 u93 93) u106 106),Z859,Z859⟩,⟨(R u8 Z2048 8),Z6724,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u121 Z3059 121),(R Z4817 u93 93)⟩,⟨⟨Z1079,Z5640,Z1079,Z1079⟩,⟨Z2262,Z6860,Z2262,Z2262⟩,Z3563,(R (R Z5225 u93 93) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5349,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u84 Z1435 84),Z5838,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2602 116),(R Z7439 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3990⟩,⟨⟨Z551,(R Z5470 u106 106),Z551,Z551⟩,⟨Z1822,Z6292,Z1822,Z1822⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7812,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4644⟩,⟨⟨(R u84 Z901 84),(R Z5568 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2126 121),(R Z6756 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3195 126),Z4835⟩,⟨⟨(R u71 Z1158 71),(R Z5675 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2342 u110 110),(R (R Z6902 u75 75) u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3651,Z5243⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5380 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5956,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7485 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4230⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u15 15),Z5491,(R (R (R Z623 u5 5) u14 14) u15 15),(R (R (R Z623 u5 5) u14 14) u15 15)⟩,⟨(R u102 Z1900 102),Z6448,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2949 121),Z4775⟩,⟨⟨(R u84 Z947 84),(R Z5592 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2209,(R Z6792 u80 80),Z2209,Z2209⟩,(R Z3315 u127 127),Z4869⟩,⟨⟨Z1223,(R Z5705 u100 100),Z1223,Z1223⟩,⟨Z2438,(R Z7075 u80 80),Z2438,Z2438⟩,Z3762,(R Z5273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1328,(R Z5779 u106 106),Z1328,Z1328⟩,⟨(R (R Z2502 u80 80) u110 110),Z7148,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3825⟩,⟨⟨(R u65 Z422 65),(R Z5426 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),Z6028,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2800 126),(R Z7692 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4416 u93 93)⟩,⟨⟨Z811,(R Z5518 u93 93),Z811,Z811⟩,⟨(R u71 Z2007 71),Z6656,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57),(R Z4801 u100 100)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5626,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2250,Z6836,Z2250,Z2250⟩,Z3498,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5335 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1422 84),Z5818,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),(R (R Z7251 u28 28) u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨(R u78 Z483 78),(R Z5447 u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1767,(R (R Z6194 u28 28) u75 75),Z1767,Z1767⟩,⟨Z2852,(R Z7747 u28 28),Z2852,Z2852⟩,(R Z4570 u106 106)⟩,⟨⟨Z873,(R (R Z5548 u93 93) u106 106),Z873,Z873⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6731 u75 75),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4821 u93 93)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5645,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2287,Z6865,Z2287,Z2287⟩,Z3570,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5355 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1440 84),Z5843,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2634 u52 52),(R (R Z7448 u28 28) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4014⟩,⟨⟨Z564,Z5476,Z564,Z564⟩,⟨Z1829,(R Z6306 u80 80),Z1829,Z1829⟩,⟨(R u116 Z2910 116),Z7829,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4666⟩,⟨⟨(R u84 Z905 84),(R Z5573 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2145,(R Z6761 u75 75),Z2145,Z2145⟩,(R u126 Z3201 126),(R Z4844 u100 100)⟩,⟨⟨(R u71 Z1171 71),(R Z5683 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6942 u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3668,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5394,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5968,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7523 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4286⟩,⟨⟨Z638,Z5496,Z638,Z638⟩,⟨Z1911,Z6476,Z1911,Z1911⟩,(R u121 Z2954 121),Z4780⟩,⟨⟨(R u84 Z997 84),(R Z5596 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2216,Z6802,Z2216,Z2216⟩,Z3325,Z4879⟩,⟨⟨(R u57 Z1239 57),(R Z5758 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2451 u127 127),Z7095,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3778,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1340,(R Z5784 u106 106),Z1340,Z1340⟩,⟨Z2507,(R (R Z7178 u28 28) u75 75),Z2507,Z2507⟩,Z3829⟩,⟨⟨Z440,(R Z5431 u100 100),Z440,Z440⟩,⟨(R u65 Z1703 65),Z6056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),Z7707,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4450⟩,⟨⟨(R u1 Z825 1),(R (R Z5524 u93 93) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2016 71),Z6713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3030 57) 63),Z4807⟩,⟨⟨Z1062,Z5630,Z1062,Z1062⟩,⟨Z2254,(R Z6843 u28 28),Z2254,Z2254⟩,Z3506,Z5215⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5340 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1427,Z5824,Z1427,Z1427⟩,⟨Z2560,(R Z7271 u75 75),Z2560,Z2560⟩,Z3875⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5451 u100 100),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1805,(R Z6232 u75 75),Z1805,Z1805⟩,⟨Z2864,(R Z7753 u28 28),Z2864,Z2864⟩,Z4590⟩,⟨⟨Z884,(R Z5559 u93 93),Z884,Z884⟩,⟨(R u57 Z2091 57),Z6740,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u116 Z3105 116),(R Z4826 u100 100)⟩,⟨⟨Z1110,(R (R Z5663 u100 100) u106 106),Z1110,Z1110⟩,⟨(R Z2293 u100 100),Z6875,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3594,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5361 u100 100),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u126 Z1539 126),Z5848,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2645 116),(R Z7463 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4030⟩,⟨⟨Z588,Z5481,Z588,Z588⟩,⟨(R Z1839 u52 52),(R Z6320 u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2921 116),Z4710⟩,⟨⟨Z910,(R Z5578 u93 93),Z910,Z910⟩,⟨(R u46 Z2154 46),(R Z6782 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u63 (R u31 Z3231 31) 63),(R Z4859 u106 106)⟩,⟨⟨(R u8 Z1198 8),(R Z5689 u100 100),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u63 Z2404 63),(R Z6994 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3713,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5399,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1654 u95 95),Z5984,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7578 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4342⟩,⟨⟨(R u78 Z686 78),Z5501,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u102 Z1953 102),(R Z6496 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u121 Z2958 121),Z4786⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5611 u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z2238 u75 75),Z6811,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3337,Z4890⟩,⟨⟨(R u121 Z1265 121),(R Z5764 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2456 46),Z7120,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3784,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1365 u28 28),Z5794,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R Z7203 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨Z455,Z5436,Z455,Z455⟩,⟨Z1715,Z6084,Z1715,Z1715⟩,⟨(R u126 Z2816 126),Z7715,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u65 Z847 65),(R (R Z5528 u93 93) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z6719,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3034 57),Z4811⟩,⟨⟨(R Z1074 u93 93),Z5635,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2258,Z6856,Z2258,Z2258⟩,Z3528,Z5219⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5345,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1431 84),Z5829,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7373,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3883⟩,⟨⟨Z546,(R Z5466 u106 106),Z546,Z546⟩,⟨(R Z1816 u100 100),Z6268,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2876 u127 127),Z7798,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4614⟩,⟨⟨(R u84 Z894 84),(R Z5563 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2099 57),Z6745,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u116 Z3117 116),Z4831⟩,⟨⟨Z1125,(R (R Z5669 u100 100) u106 106),Z1125,Z1125⟩,⟨(R u46 Z2304 46),Z6888,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3617,Z5239⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5376 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5857,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u116 Z2694 116),(R Z7470 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4202⟩,⟨⟨(R (R Z597 u75 75) u80 80),Z5486,(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨Z1871,(R Z6348 u80 80),Z1871,Z1871⟩,(R u57 Z2945 57),(R Z4770 u93 93)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5584 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2196,(R Z6787 u80 80),Z2196,Z2196⟩,(R u126 Z3303 126),(R Z4863 u106 106)⟩,⟨⟨(R u84 Z1213 84),(R Z5696 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2428,(R Z7045 u75 75),Z2428,Z2428⟩,Z3722,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5415,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R Z1658 u80 80),(R Z5992 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2758,(R Z7594 u28 28),Z2758,Z2758⟩,(R Z4370 u93 93)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5509 u93 93) u100 100),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u102 Z1962 102),(R Z6552 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z2962 121),Z4791⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5615 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,Z3424,Z5195⟩,⟨⟨(R u121 Z1277 121),(R Z5769 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2467 46),Z7127,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3792,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5775 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2488,(R Z7136 u28 28),Z2488,Z2488⟩,Z3809⟩,⟨⟨(R u1 Z398 1),(R Z5423 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z6014,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2769,(R Z7647 u28 28),Z2769,Z2769⟩,(R Z4410 u93 93)⟩,⟨⟨(R u8 Z775 8),(R Z5515 u93 93),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6636,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u126 (R u121 Z2998 121) 126),Z4797⟩,⟨⟨Z1023,Z5622,Z1023,Z1023⟩,⟨Z2247,Z6832,Z2247,Z2247⟩,Z3441,Z5205⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5332 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1392 u75 75) u95 95),Z5807,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u121 Z2542 121),(R Z7244 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨(R u78 Z472 78),Z5441,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u102 Z1757 102),Z6168,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2830 63),(R Z7743 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4554 u106 106)⟩,⟨⟨Z864,(R (R Z5545 u93 93) u106 106),Z864,Z864⟩,⟨(R u8 Z2049 8),Z6725,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u121 Z3060 121),(R Z4818 u93 93)⟩,⟨⟨Z1082,Z5641,Z1082,Z1082⟩,⟨Z2274,Z6862,Z2274,Z2274⟩,Z3564,(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1437 84),Z5839,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2611,(R Z7440 u80 80),Z2611,Z2611⟩,(R Z3994 u93 93)⟩,⟨⟨Z553,(R Z5471 u106 106),Z553,Z553⟩,⟨Z1823,(R Z6296 u80 80),Z1823,Z1823⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7814,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4650⟩,⟨⟨(R u84 Z902 84),(R Z5569 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2128 121),(R Z6757 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3197 126),(R (R Z4839 u100 100) u106 106)⟩,⟨⟨(R u71 Z1161 71),(R Z5676 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2344 u110 110),(R Z6935 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3656,Z5244⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5385,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5958,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7489,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4238⟩,⟨⟨(R u78 Z626 78),Z5492,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u102 Z1902 102),Z6452,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2951 121),Z4777⟩,⟨⟨(R u84 Z948 84),(R Z5593 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2210,Z6794,Z2210,Z2210⟩,Z3319,Z4870⟩,⟨⟨(R u84 Z1226 84),(R Z5754 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2440,(R Z7077 u80 80),Z2440,Z2440⟩,Z3763,(R Z5274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5315 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1336,(R Z5780 u106 106),Z1336,Z1336⟩,⟨(R (R Z2503 u80 80) u110 110),Z7153,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3826⟩,⟨⟨(R u65 Z430 65),(R Z5427 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2803 126),(R Z7693 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5519 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),Z6664,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3021 57),(R Z4803 u106 106)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5627,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2251,(R Z6840 u28 28),Z2251,Z2251⟩,Z3500,(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5336 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1424,Z5819,Z1424,Z1424⟩,⟨(R u121 Z2550 121),(R (R Z7253 u28 28) u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3864⟩,⟨⟨(R Z490 u106 106),(R Z5448 u100 100),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1773,(R Z6202 u75 75),Z1773,Z1773⟩,⟨Z2854,(R Z7749 u28 28),Z2854,Z2854⟩,(R Z4574 u106 106)⟩,⟨⟨Z881,(R (R Z5549 u93 93) u106 106),Z881,Z881⟩,⟨Z2083,(R Z6733 u80 80),Z2083,Z2083⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4822 u93 93)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5647,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6866,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3572,(R Z5230 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5356 u100 100),Z247,Z247⟩,⟨Z1443,Z5844,Z1443,Z1443⟩,⟨(R Z2635 u52 52),(R (R Z7449 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4018⟩,⟨⟨(R Z570 u28 28),Z5477,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1831,(R Z6308 u80 80),Z1831,Z1831⟩,⟨(R u116 Z2911 116),Z7843,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4678⟩,⟨⟨(R u84 Z906 84),(R Z5574 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z2147 46),(R Z6769 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 Z3203 126),(R Z4845 u100 100)⟩,⟨⟨(R u71 Z1174 71),(R Z5684 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6949 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3670,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5395,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1643,(R Z5970 u80 80),Z1643,Z1643⟩,⟨Z2719,(R Z7524 u28 28),Z2719,Z2719⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z651 u93 93),Z5497,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1914,Z6484,Z1914,Z1914⟩,(R u121 Z2955 121),Z4781⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5608 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2220,Z6807,Z2220,Z2220⟩,Z3326,Z4883⟩,⟨⟨(R u57 Z1242 57),(R Z5759 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2452 u127 127),Z7096,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3780,Z5282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,(R Z5786 u106 106),Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨Z443,(R Z5433 u106 106),Z443,Z443⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7708,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4454⟩,⟨⟨(R u1 Z827 1),(R (R Z5525 u93 93) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),(R Z6714 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3031 57) 63),Z4808⟩,⟨⟨(R Z1070 u93 93),Z5632,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2255,(R Z6844 u28 28),Z2255,Z2255⟩,Z3519,Z5216⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5342 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1428 84),Z5825,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7273 u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5452 u100 100),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R Z1813 u100 100),(R Z6236 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2872 u127 127),(R Z7759 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4594⟩,⟨⟨(R Z887 u20 20),(R Z5560 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2093 57),Z6741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u116 Z3106 116),(R Z4828 u106 106)⟩,⟨⟨Z1116,(R (R Z5665 u100 100) u106 106),Z1116,Z1116⟩,⟨(R (R Z2294 u100 100) u106 106),Z6877,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3613,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5373 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1541 126),Z5850,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2646 116),(R Z7464 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4038⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5483,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R Z1842 u52 52),(R Z6328 u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z2923 116),Z4722⟩,⟨⟨Z915,(R Z5579 u93 93),Z915,Z915⟩,⟨(R Z2160 u58 58),(R (R Z6783 u28 28) u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4860 u106 106)⟩,⟨⟨(R u8 Z1202 8),(R Z5690 u100 100),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u63 Z2407 63),(R Z6995 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3715,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5400,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R Z1655 u80 80) u95 95),Z5986,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7584,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4350⟩,⟨⟨(R u78 Z695 78),Z5503,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u102 Z1954 102),Z6506,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2959 121),(R Z4787 u100 100)⟩,⟨⟨(R u84 Z1008 84),(R Z5612 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2239 u75 75),Z6813,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3341,Z4891⟩,⟨⟨(R u121 Z1270 121),(R Z5765 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2459,Z7121,Z2459,Z2459⟩,Z3786,Z5289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5325,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1388 u75 75) u95 95),Z5797,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u57 Z2524 57),(R Z7219 u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3837⟩,⟨⟨Z456,Z5437,Z456,Z456⟩,⟨Z1720,Z6092,Z1720,Z1720⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7723,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5529 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),Z6720,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3047 121),(R Z4813 u93 93)⟩,⟨⟨(R Z1075 u93 93),Z5636,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2259,Z6857,Z2259,Z2259⟩,Z3530,Z5220⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5346,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1432,Z5832,Z1432,Z1432⟩,⟨(R u116 Z2587 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3884⟩,⟨⟨Z547,(R Z5467 u106 106),Z547,Z547⟩,⟨Z1817,Z6272,Z1817,Z1817⟩,⟨(R Z2877 u127 127),Z7799,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4630⟩,⟨⟨Z895,(R Z5564 u93 93),Z895,Z895⟩,⟨(R u121 Z2121 121),(R (R Z6749 u75 75) u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3120,Z4832⟩,⟨⟨Z1126,(R (R Z5670 u100 100) u106 106),Z1126,Z1126⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,Z3619,Z5240⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5377 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5864,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7471 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4206 u100 100)⟩,⟨⟨(R Z598 u80 80),Z5488,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),Z6356,(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,(R u57 Z2946 57),Z4771⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5588 u100 100) u106 106),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2198,(R Z6788 u80 80),Z2198,Z2198⟩,(R u126 Z3304 126),(R Z4864 u106 106)⟩,⟨⟨Z1217,(R Z5698 u100 100),Z1217,Z1217⟩,⟨Z2429,(R Z7046 u75 75),Z2429,Z2429⟩,Z3753,(R Z5270 u106 106)⟩⟩,⟨⟨⟨Z387,(R Z5418 u93 93),Z387,Z387⟩,⟨(R u1 Z1663 1),Z6004,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,Z7608,Z2761,Z2761⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5511 u93 93) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u102 Z1963 102),(R Z6554 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2963 121),Z4792⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5617,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2243,Z6824,Z2243,Z2243⟩,Z3427,(R Z5196 u100 100)⟩,⟨⟨Z1296,(R Z5770 u106 106),Z1296,Z1296⟩,⟨(R u46 Z2469 46),(R Z7129 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3801,Z5294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5304,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,(R Z5776 u106 106),Z1317,Z1317⟩,⟨Z2497,Z7145,Z2497,Z2497⟩,Z3823⟩,⟨⟨(R u65 Z418 65),(R Z5424 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z6016,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2770,(R Z7651 u28 28),Z2770,Z2770⟩,(R Z4412 u93 93)⟩,⟨⟨Z777,(R Z5516 u93 93),Z777,Z777⟩,⟨(R (R u102 Z1975 102) u110 110),Z6642,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3018,(R Z4799 u93 93)⟩,⟨⟨Z1032,Z5623,Z1032,Z1032⟩,⟨Z2248,Z6834,Z2248,Z2248⟩,Z3447,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5333 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1393 u75 75) u95 95),Z5808,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u121 Z2544 121),(R (R Z7249 u28 28) u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3861⟩,⟨⟨(R u78 Z477 78),(R (R Z5444 u100 100) u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6176 u75 75) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2836 63),(R Z7744 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4558 u106 106)⟩,⟨⟨Z869,(R (R Z5546 u93 93) u106 106),Z869,Z869⟩,⟨(R u102 Z2058 102),Z6726,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z3069 u127 127),(R Z4819 u93 93)⟩,⟨⟨Z1088,Z5643,Z1088,Z1088⟩,⟨Z2275,Z6863,Z2275,Z2275⟩,Z3566,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5353 u100 100) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1438 84),Z5840,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2613,(R (R Z7445 u28 28) u80 80),Z2613,Z2613⟩,(R Z4002 u100 100)⟩,⟨⟨Z555,Z5474,Z555,Z555⟩,⟨Z1825,(R Z6300 u80 80),Z1825,Z1825⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7823,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4654⟩,⟨⟨(R u84 Z903 84),(R Z5570 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z2141 46),(R Z6759 u75 75),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3199 126),(R Z4840 u100 100)⟩,⟨⟨(R u71 Z1165 71),(R Z5677 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2345 u110 110),(R (R Z6936 u28 28) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3658,Z5245⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5390,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7502 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4246⟩,⟨⟨(R u78 Z629 78),Z5494,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u102 Z1903 102),(R Z6456 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2952 121),Z4778⟩,⟨⟨(R u84 Z952 84),(R Z5594 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2213,Z6795,Z2213,Z2213⟩,Z3321,Z4873⟩,⟨⟨(R Z1232 u72 72),(R Z5756 u106 106),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2448 u127 127),(R Z7078 u80 80),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3775,(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5317 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1337,(R Z5781 u106 106),Z1337,Z1337⟩,⟨(R (R Z2504 u80 80) u110 110),Z7154,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3827⟩,⟨⟨(R u65 Z431 65),(R Z5428 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z6044 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7696 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z4430 u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),Z6680,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57),Z4804⟩,⟨⟨Z1053,Z5628,Z1053,Z1053⟩,⟨Z2252,(R Z6841 u28 28),Z2252,Z2252⟩,Z3503,Z5213⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5337 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1425 84),Z5820,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2551 121),(R (R Z7254 u28 28) u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3866⟩,⟨⟨Z497,(R Z5449 u100 100),Z497,Z497⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6212 u75 75),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2855,(R Z7750 u28 28),Z2855,Z2855⟩,(R Z4578 u106 106)⟩,⟨⟨Z882,(R Z5553 u93 93),Z882,Z882⟩,⟨(R u57 Z2086 57),Z6737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4823 u93 93)⟩,⟨⟨Z1103,Z5648,Z1103,Z1103⟩,⟨(R (R Z2290 u100 100) u106 106),Z6869,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3589,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5358 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u31 Z1461 31),Z5845,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2637 u52 52),(R (R Z7450 u28 28) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4022⟩,⟨⟨(R Z572 u28 28),Z5478,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1833,(R (R Z6310 u28 28) u80 80),Z1833,Z1833⟩,Z2914,Z4682⟩,⟨⟨Z907,(R Z5575 u93 93),Z907,Z907⟩,⟨(R u46 Z2149 46),(R Z6779 u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3208 126),(R Z4846 u100 100)⟩,⟨⟨Z1182,(R Z5685 u100 100),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6972 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3708,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5397,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1650,(R Z5972 u80 80),Z1650,Z1650⟩,⟨Z2735,(R Z7527 u28 28),Z2735,Z2735⟩,(R Z4330 u106 106)⟩,⟨⟨(R u78 Z683 78),Z5499,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1923,Z6492,Z1923,Z1923⟩,(R u121 Z2956 121),Z4782⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5609 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2221,(R Z6808 u28 28),Z2221,Z2221⟩,Z3327,Z4884⟩,⟨⟨(R u57 Z1245 57),(R Z5762 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2453 u127 127),Z7101,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3782,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,Z5791,Z1355,Z1355⟩,⟨(R u57 Z2512 57),(R (R Z7197 u75 75) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3832⟩,⟨⟨Z444,Z5434,Z444,Z444⟩,⟨Z1706,(R Z6062 u28 28),Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z7713,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4458⟩,⟨⟨(R u65 Z843 65),(R (R Z5526 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R Z6716 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57),Z4809⟩,⟨⟨Z1072,Z5633,Z1072,Z1072⟩,⟨Z2256,(R Z6845 u28 28),Z2256,Z2256⟩,Z3521,Z5217⟩⟩,⟨⟨⟨Z87,Z5343,Z87,Z87⟩,⟨(R u84 Z1429 84),Z5826,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7275 u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R Z517 u3 3),(R Z5464 u106 106),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1814 u100 100),Z6248,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2873 u127 127),(R Z7763 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4598⟩,⟨⟨(R u84 Z891 84),(R Z5561 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u57 Z2095 57),Z6743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3115 116),Z4829⟩,⟨⟨Z1123,(R (R Z5666 u100 100) u106 106),Z1123,Z1123⟩,⟨Z2295,Z6878,Z2295,Z2295⟩,Z3615,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5374 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5853,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2665,(R Z7465 u80 80),Z2665,Z2665⟩,Z4042⟩,⟨⟨(R (R Z594 u75 75) u80 80),Z5484,(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R Z1843 u52 52),(R Z6332 u80 80),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2928,Z4768⟩,⟨⟨Z917,(R Z5581 u93 93),Z917,Z917⟩,⟨Z2189,(R Z6785 u80 80),Z2189,Z2189⟩,(R u126 Z3301 126),(R Z4861 u106 106)⟩,⟨⟨(R u84 Z1209 84),(R Z5691 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u63 Z2413 63),(R Z6997 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3716,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z5401,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R Z1656 u80 80) u95 95),Z5988,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4362⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5504,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u102 Z1957 102),Z6516,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2960 121),(R Z4789 u106 106)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5613 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z2240 u75 75),Z6814,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3412,Z4898⟩,⟨⟨(R u121 Z1271 121),(R Z5766 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2461,Z7123,Z2461,Z2461⟩,Z3787,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5327 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1389 u95 95),Z5800,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2535 121),(R (R Z7238 u28 28) u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨Z460,Z5438,Z460,Z460⟩,⟨Z1726,(R Z6112 u80 80),Z1726,Z1726⟩,⟨Z2825,Z7727,Z2825,Z2825⟩,(R Z4482 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5530 u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,(R Z6721 u28 28),Z2030,Z2030⟩,(R u121 Z3048 121),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨Z1076,Z5638,Z1076,Z1076⟩,⟨Z2260,Z6858,Z2260,Z2260⟩,Z3531,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z141,Z5347,Z141,Z141⟩,⟨Z1433,Z5833,Z1433,Z1433⟩,⟨(R u116 Z2589 116),(R Z7436 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3885⟩,⟨⟨Z548,(R Z5468 u106 106),Z548,Z548⟩,⟨Z1819,Z6276,Z1819,Z1819⟩,⟨Z2878,Z7804,Z2878,Z2878⟩,Z4638⟩,⟨⟨Z897,(R Z5566 u93 93),Z897,Z897⟩,⟨(R u121 Z2123 121),(R Z6753 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3155 121) 126),Z4833⟩,⟨⟨Z1127,(R Z5673 u100 100),Z1127,Z1127⟩,⟨Z2336,Z6890,Z2336,Z2336⟩,Z3620,Z5241⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5378 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u31 Z1554 31),Z5866,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u116 Z2697 116),(R Z7479 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4214 u106 106)⟩,⟨⟨Z599,Z5489,Z599,Z599⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),Z6408,(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,(R u57 Z2947 57),(R Z4772 u100 100)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5589 u100 100),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2204,(R Z6789 u80 80),Z2204,Z2204⟩,(R u126 Z3305 126),(R Z4865 u106 106)⟩,⟨⟨(R u84 Z1219 84),(R Z5699 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2431,(R Z7049 u75 75),Z2431,Z2431⟩,Z3756,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5419 u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z6008,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2764,Z7623,Z2764,Z2764⟩,(R Z4390 u93 93)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5512 u93 93),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u102 Z1966 102),(R Z6568 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2964 121),Z4793⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5619,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2244,Z6828,Z2244,Z2244⟩,Z3428,(R Z5198 u106 106)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5771 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2479 u64 64),(R Z7130 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3803,Z5295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5313 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1325,(R Z5777 u106 106),Z1325,Z1325⟩,⟨(R Z2501 u110 110),Z7147,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3824⟩,⟨⟨(R u65 Z421 65),(R Z5425 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),Z6020,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2771,(R Z7690 u28 28),Z2771,Z2771⟩,(R Z4414 u93 93)⟩,⟨⟨(R u8 Z778 8),(R Z5517 u93 93),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6644,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u63 (R u57 Z3019 57) 63),Z4800⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5625,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2249,Z6835,Z2249,Z2249⟩,Z3488,Z5209⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5334 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1421,Z5817,Z1421,Z1421⟩,⟨(R u121 Z2547 121),(R (R Z7250 u28 28) u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨(R u78 Z478 78),(R Z5446 u100 100),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1765,(R Z6192 u75 75),Z1765,Z1765⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z7745 u28 28),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4562 u106 106)⟩,⟨⟨Z871,(R (R Z5547 u93 93) u106 106),Z871,Z871⟩,⟨(R u102 Z2070 102),Z6727,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3071,(R Z4820 u93 93)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5644,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2278,Z6864,Z2278,Z2278⟩,Z3568,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5354 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1439,Z5841,Z1439,Z1439⟩,⟨Z2632,(R (R Z7446 u28 28) u80 80),Z2632,Z2632⟩,(R Z4010 u106 106)⟩,⟨⟨Z557,Z5475,Z557,Z557⟩,⟨Z1827,(R Z6304 u80 80),Z1827,Z1827⟩,⟨(R u116 Z2909 116),Z7827,(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4662⟩,⟨⟨(R u84 Z904 84),(R Z5572 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z2143 46),(R Z6760 u75 75),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3200 126),(R Z4842 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z5678 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2346 u110 110),(R Z6940 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3663,(R (R Z5248 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5391,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u31 Z1614 31),(R Z5964 u75 75),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7512 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u78 Z632 78),Z5495,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u102 Z1905 102),Z6472,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2953 121),Z4779⟩,⟨⟨Z969,(R Z5595 u100 100),Z969,Z969⟩,⟨Z2214,(R Z6796 u28 28),Z2214,Z2214⟩,Z3323,Z4874⟩,⟨⟨Z1235,(R Z5757 u106 106),Z1235,Z1235⟩,⟨(R Z2450 u127 127),(R Z7079 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3776,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1339,(R Z5783 u106 106),Z1339,Z1339⟩,⟨(R (R Z2506 u80 80) u110 110),Z7155,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3828⟩,⟨⟨(R Z436 u75 75),(R Z5429 u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1700 65),Z6048,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2807 126),Z7705,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4434⟩,⟨⟨(R u1 Z823 1),(R (R Z5523 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),Z6688,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3029 57) 63),Z4806⟩,⟨⟨Z1056,Z5629,Z1056,Z1056⟩,⟨Z2253,(R Z6842 u28 28),Z2253,Z2253⟩,Z3505,Z5214⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5338 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1426,Z5821,Z1426,Z1426⟩,⟨Z2556,(R Z7267 u75 75),Z2556,Z2556⟩,Z3868⟩,⟨⟨Z503,(R Z5450 u100 100),Z503,Z503⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6220 u75 75),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2863,(R Z7751 u28 28),Z2863,Z2863⟩,(R Z4582 u106 106)⟩,⟨⟨Z883,(R Z5554 u93 93),Z883,Z883⟩,⟨(R u57 Z2089 57),(R Z6738 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4824 u93 93)⟩,⟨⟨Z1105,Z5650,Z1105,Z1105⟩,⟨(R (R Z2292 u100 100) u106 106),Z6874,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3591,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5360 u100 100),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5847,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2638 u52 52),(R Z7461 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4026⟩,⟨⟨Z587,Z5479,Z587,Z587⟩,⟨Z1836,(R (R Z6312 u28 28) u80 80),Z1836,Z1836⟩,(R u116 Z2916 116),Z4702⟩,⟨⟨Z909,(R Z5577 u93 93),Z909,Z909⟩,⟨Z2151,(R Z6780 u80 80),Z2151,Z2151⟩,(R u126 (R Z3210 u110 110) 126),(R Z4847 u100 100)⟩,⟨⟨Z1197,(R Z5687 u100 100),Z1197,Z1197⟩,⟨Z2401,(R Z6982 u28 28),Z2401,Z2401⟩,Z3712,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5398,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1653 u80 80) u95 95),Z5980,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7530 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4338⟩,⟨⟨(R u78 Z684 78),Z5500,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u102 Z1951 102),(R Z6494 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2957 121),(R Z4785 u93 93)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5610 u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z2237 u75 75),Z6810,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3335,Z4887⟩,⟨⟨(R u57 Z1248 57),(R Z5763 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z7106,Z2454,Z2454⟩,Z3783,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u31 Z1358 31),Z5793,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u57 Z2515 57),(R (R Z7198 u75 75) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3833⟩,⟨⟨Z450,Z5435,Z450,Z450⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7714,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4462⟩,⟨⟨(R u65 Z845 65),(R (R Z5527 u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),Z6717,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57),Z4810⟩,⟨⟨(R Z1073 u93 93),Z5634,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2257,(R Z6847 u28 28),Z2257,Z2257⟩,Z3524,Z5218⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5344,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1430,Z5828,Z1430,Z1430⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7283 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5465 u106 106),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1815 u100 100),Z6252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2875 u127 127),(R Z7765 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4610⟩,⟨⟨(R u84 Z892 84),(R Z5562 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z2097 57),Z6744,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3116,Z4830⟩,⟨⟨Z1124,(R (R Z5668 u100 100) u106 106),Z1124,Z1124⟩,⟨(R u46 Z2299 46),Z6880,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3616,Z5238⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5375 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1544 126),Z5854,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2693 116),(R Z7469 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4198 u93 93)⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z5485,(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R Z1844 u52 52),(R Z6336 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z2941 57),Z4769⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5582 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2194,(R Z6786 u80 80),Z2194,Z2194⟩,(R u126 Z3302 126),(R Z4862 u106 106)⟩,⟨⟨Z1210,(R Z5695 u100 100),Z1210,Z1210⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z7043 u28 28) u75 75),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3718,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z5405,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z5990 u28 28),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R Z2745 u61 61),(R Z7593 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4364⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5506,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u102 Z1960 102),Z6518,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z2961 121),Z4790⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5614 u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2241 u75 75),Z6818,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3417,(R Z5194 u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z5768 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2465 46),Z7124,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3789,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5328 u93 93) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1390 u75 75) u95 95),Z5802,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u121 Z2538 121),(R Z7240 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3858⟩,⟨⟨(R Z462 u14 14),Z5439,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1732,Z6138,Z1732,Z1732⟩,⟨Z2826,(R Z7741 u28 28),Z2826,Z2826⟩,(R Z4486 u100 100)⟩,⟨⟨(R u65 Z856 65),(R (R Z5543 u93 93) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2047,Z6723,Z2047,Z2047⟩,(R u121 Z3058 121),(R (R Z4816 u93 93) u106 106)⟩,⟨⟨Z1077,Z5639,Z1077,Z1077⟩,⟨Z2261,Z6859,Z2261,Z2261⟩,Z3534,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5348,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1434 84),Z5835,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2598 116),(R Z7437 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3986⟩,⟨⟨Z550,(R Z5469 u106 106),Z550,Z550⟩,⟨Z1820,Z6284,Z1820,Z1820⟩,⟨Z2888,Z7808,Z2888,Z2888⟩,Z4642⟩,⟨⟨Z899,(R Z5567 u93 93),Z899,Z899⟩,⟨(R u121 Z2125 121),(R (R Z6754 u28 28) u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z3156 121) 126),Z4834⟩,⟨⟨Z1128,(R Z5674 u100 100),Z1128,Z1128⟩,⟨Z2339,(R Z6891 u28 28),Z2339,Z2339⟩,Z3645,Z5242⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5379 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5869,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7480 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4218⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),Z5490,(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R u102 Z1899 102),Z6428,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4774 u106 106)⟩,⟨⟨(R u84 Z945 84),(R Z5591 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2207,(R Z6790 u80 80),Z2207,Z2207⟩,(R u126 Z3306 126),(R Z4866 u106 106)⟩,⟨⟨(R u84 Z1221 84),(R Z5702 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2434,(R (R Z7072 u28 28) u80 80),Z2434,Z2434⟩,Z3757,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5421 u93 93) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1668 1),Z6010,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2766,(R Z7633 u28 28),Z2766,Z2766⟩,(R Z4392 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5513 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1969 102),Z6614,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 (R u121 Z2992 121) 126),Z4794⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5620,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2245,(R Z6829 u28 28),Z2245,Z2245⟩,Z3430,Z5201⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5772 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2485,(R Z7132 u28 28),Z2485,Z2485⟩,Z3805,Z5296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22862 ok22862)
