import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s37913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 810731501850624024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 7896107283534492270646) (lf 4362592287) (lf 4362592287)) (node (lf 65428391780391) (lf 138000521166896) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15369412773) (lf 774704903854850076) (lf 15369412773) (lf 15369412773)) (node (lf 15503794371) (lf 9150611986836148224064) (lf 15503794371) (lf 15503794371)) (node (lf 7449927727) (lf 6272559594774731063308) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 94565113888779) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 9150620974244193681436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 131948912394330) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 738672808166719510) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805780629) (lf 123151745499143) (lf 10805780629) (lf 10805780629)) (node (lf 12148170915) (lf 1116987273641803820) (lf 12148170915) (lf 12148170915)) (node (lf 745501) (lf 1130494776001740822) (lf 745501) (lf 745501)) (node (lf 3277079) (lf 6494019617145101828134) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 9150404799263056248856) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015575691422) (lf 1035927976699183158) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904835916005) (lf 138004280197194) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647175) (lf 1008889885857349643) (lf 647175) (lf 647175)) (node (lf 15503515811) (lf 7084369465202851627036) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 1035937872303833160) (lf 14027399365) (lf 14027399365)) (node (lf 141303419363505) (lf 6272613637970259607564) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12147925139) (lf 1026919677798285323) (lf 12147925139) (lf 12147925139)) (node (lf 7449600047) (lf 7896026213243641315372) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906933904) (lf 1080990361923174502) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 210014640521278) (lf 1044957169407737878) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1286173) (lf 1080987063388209163) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 8412580087702768582708) (lf 1499191) (lf 1499191)) (node (lf 123160269340878) (lf 1130514567479771162) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 8781505959779352690736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 17248559265) (lf 1080963973644107830) (lf 17248559265) (lf 17248559265)) (node (lf 16175145161) (lf 5534689829625983565832) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 864776894657298439) (lf 1187857) (lf 1187857)) (node (lf 1908901) (lf 864776897476165660) (lf 1908901) (lf 1908901)) (node (lf 14027415749) (lf 1117002666804592712) (lf 14027415749) (lf 14027415749)) (node (lf 679987) (lf 127552744783884) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 1026920777309929479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446957) (lf 900814489514475564) (lf 62126769446957) (lf 62126769446957)) (node (lf 1605780) (lf 137997836812296) (lf 1605780) (lf 1605780)) (node (lf 3285391) (lf 792718202718519322) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 136348770959466) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581239) (lf 963869283418030132) (lf 1581239) (lf 1581239)) (node (lf 141302345375905) (lf 1130534359092019232) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260721) (lf 1044949475913236548) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205143287027277830) (lf 3375481) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 29140078338053) (lf 1008889886529028120) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530236715075) (lf 8855401031261475225664) (lf 55530236715075) (lf 55530236715075)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 95668988559498) (lf 9150548916650155622428) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 9150611998930776129622) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 765693306419363860) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 105560230330379) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766673) (lf 94565114265644) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882073) (lf 1130534357749841932) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 7674701306558673305632) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 6641602569237720039448) (lf 2080595991) (lf 2080595991)) (node (lf 4228210715) (lf 9150611980239078457396) (lf 4228210715) (lf 4228210715)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331)) (lf 3522875)))) (node (node (node (node (lf 286727) (lf 3277139) (lf 286727) (lf 286727)) (node (lf 35736342732825) (lf 810731502924365848) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592311) (lf 8486403093894271664182) (lf 4362592311) (lf 4362592311)) (node (lf 15638257891) (lf 1130511271360757822) (lf 15638257891) (lf 15638257891))) (node (node (lf 10537279629) (lf 774702708119928856) (lf 10537279629) (lf 10537279629)) (node (lf 125905692565637) (lf 8855211860285916020764) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909071) (lf 1080969471202246720) (lf 15503909071) (lf 15503909071)) (node (lf 131957436235982) (lf 675616915825278988) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 12013756563) (lf 12013756563)) (node (lf 8707709974640019669132) (lf 6715425585324827770924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 1026943867457142880) (lf 15101206735) (lf 15101206735)) (node (lf 17249018089) (lf 8781415873493153955862) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 125351037190155) (lf 1269787) (lf 1269787)) (node (lf 819754100241744018) (lf 7896026217641687826484) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690034775) (lf 1130514567211335702) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 936839987864404006) (lf 3195163) (lf 3195163)))) (node (node (node (lf 873787397950750852) (lf 3375461) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 106113677893777) (lf 8265006119719660945432) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028272) (lf 8412724203990356328502) (lf 175926223028272) (lf 175926223028272)) (node (lf 132506789404873) (lf 1130534362313244752) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723245044590002182) (lf 1035911484024225803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 8412724213885960978504) (lf 14027399305) (lf 14027399305)) (node (lf 141303419314385) (lf 6494019602851450667020) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147957909) (lf 98963160465419) (lf 12147957909) (lf 12147957909)) (node (lf 16040468655) (lf 8486322023603420708908) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 1130480481410842632) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 6493974574551758274586) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 1035953265466703883) (lf 15944730714125) (lf 15944730714125)) (node (lf 11437512784544503578662) (lf 7896107282434980642868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 138004279803930) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 1044957171152568368) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 8486466127796380549144) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 900825484630753344) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 6051207670890045292552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 85767946993675) (lf 5435957261) (lf 5435957261)) (node (lf 15637815433) (lf 900805693421453340) (lf 15637815433) (lf 15637815433)) (node (lf 15906513093) (lf 1035945568885227606) (lf 15906513093) (lf 15906513093)) (node (lf 2023603) (lf 6272568606372032331796) (lf 2023603) (lf 2023603))) (node (node (lf 118209782161559) (lf 100064887128118) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124835161333678124) (lf 900814490588217388) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 1130485979237498892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 8191210137324945391642) (lf 3416479) (lf 3416479))) (node (node (lf 103914654638221) (lf 6641530511643681980440) (lf 103914654638221) (lf 103914654638221)) (node (lf 2039991) (lf 1026919677798596660) (lf 2039991) (lf 2039991)) (node (lf 1153045214564843680) (lf 1130507971080994852) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424565) (lf 1071967769371279434) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 10773132750418740527108) (lf 1026904285038542872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 1035933474257322048) (lf 1614019) (lf 1614019)) (node (lf 62129856929839) (lf 7010555456314998652936) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027202705) (lf 819749699509993516) (lf 14027202705) (lf 14027202705)) (node (lf 24741897609229) (lf 85769021243420) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712335) (lf 1080981565830152278) (lf 1712335) (lf 1712335)) (node (lf 7986798679) (lf 127553281654804) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233365) (lf 963880277192015879) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174817457) (lf 8486511174787770613804) (lf 16174817457) (lf 16174817457)) (node (lf 66526426767385) (lf 1130493676355878932) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 909815091565248544) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 7895981166252251250712) (lf 6375596055) (lf 6375596055)) (node (lf 172626681348122) (lf 1080962874132480052) (lf 172626681348122) (lf 172626681348122)) (node (lf 195719848542244) (lf 1130507971483648042) (lf 195719848542244) (lf 195719848542244)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 35736342700049) (lf 7379517368183718068248) (lf 35736342700049) (lf 35736342700049)) (node (lf 516143) (lf 963870381855916086) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1130525565012131902) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611119757) (lf 819738698689216523) (lf 11611119757) (lf 11611119757)) (node (lf 56628540137507) (lf 7379508363183486566428) (lf 56628540137507) (lf 56628540137507)) (node (lf 126458200178888) (lf 8265105225299742343240) (lf 126458200178888) (lf 126458200178888)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29138736029715) (lf 900818886352863239) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 810742496966901804) (lf 3288719399) (lf 3288719399)) (node (lf 16174948553) (lf 1117015860944126048) (lf 16174948553) (lf 16174948553)) (node (lf 2056381) (lf 1044939577221431318) (lf 2056381) (lf 2056381))) (node (node (lf 6107160603) (lf 9329000538) (lf 6107160603) (lf 6107160603)) (node (lf 169328347856916) (lf 8486322028001467220020) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087639) (lf 138004279771158) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 7453340383171314171946) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 9150449835259330035736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575613) (lf 9150593966940080570422) (lf 12953575613) (lf 12953575613)) (node (lf 15638257865) (lf 138004280361054) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695889) (lf 1080947480969019403) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 8855256896282189807644) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014896) (lf 1044928581433901068) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6641530511650192507012) (lf 1116991672963498036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 7896071249239915102252) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 1130491476527284232) (lf 1728659) (lf 1728659)) (node (lf 1157561459784024256) (lf 6272640667264605274138) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2214830101) (lf 1117018059967332363) (lf 2214830101) (lf 2214830101)) (node (lf 12282388647) (lf 8486403092794760036404) (lf 12282388647) (lf 12282388647)) (node (lf 53332690018385) (lf 1130496975696117792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 936853182003937342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 1008889885857890328) (lf 12013854883) (lf 12013854883)) (node (lf 1614019) (lf 900825485704495168) (lf 1614019) (lf 1614019)) (node (lf 1630361895557480490) (lf 1044917586049024008) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 1026906483658555403) (lf 3288604689) (lf 3288604689)) (node (lf 3154485291) (lf 900805694495195164) (lf 3154485291) (lf 3154485291)) (node (lf 114362766885004) (lf 8412724221582542372950) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795))) (node (node (lf 963857191877664914) (lf 900825483422728199) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702701) (lf 8265105209906579554348) (lf 11879702701) (lf 11879702701)) (node (lf 16577716439) (lf 1130494775330652172) (lf 16577716439) (lf 16577716439)) (node (lf 3547567) (lf 7674584212968361459744) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 7895909108658213191704) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1482905) (lf 8412724202890844700724) (lf 1482905) (lf 1482905)) (node (lf 7181475939) (lf 138004279885860) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 127558247759960) (lf 3408183) (lf 3408183)))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 12148056227) (lf 9150620972045170425880) (lf 12148056227) (lf 12148056227)) (node (lf 15369576645) (lf 8412724209487914467392) (lf 15369576645) (lf 15369576645)) (node (lf 7584211023) (lf 8781505937789120135176) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 963864887586111532) (lf 1812111379) (lf 1812111379)) (node (lf 1351104630041640972) (lf 8486511165991677591580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 1080987063388209242) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 6272613643467817746454) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573011789929414664) (lf 1035937872303685643) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 6107586635) (lf 1130507970007253012) (lf 6107586635) (lf 6107586635)) (node (lf 3293455) (lf 1044957170078826528) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 8486276976612030644248) (lf 12819112095) (lf 12819112095)) (node (lf 12953559197) (lf 7896071254737473241142) (lf 12953559197) (lf 12953559197)) (node (lf 125909316706469) (lf 138000118513706) (lf 125909316706469) (lf 125909316706469)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 8412535036313332006936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105565935550638) (lf 963870382929657910) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 253969) (lf 900803493189845003) (lf 253969) (lf 253969)) (node (lf 10847144912192639614982) (lf 8412526031313100505116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 8855401035659521736776) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713584) (lf 7674539165976971395084) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182728842672787832836) (lf 98965375369268) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243499) (lf 8855247897879028072492) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 9150621013826612281444) (lf 16174948497) (lf 16174948497)) (node (lf 140754267504828) (lf 8191264178321450680342) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 711654513434574986) (lf 1026943867054456843) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12148170901) (lf 7379562419573154644020) (lf 12148170901) (lf 12148170901)) (node (lf 6376054815) (lf 1130494776270176282) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 8781505956480817807402) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 8412616101106624823320) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 9150611981338590085174) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016101) (lf 6051162634893771505672) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433759) (lf 774704907143184412) (lf 1433759) (lf 1433759)) (node (lf 1908903) (lf 864776896402423836) (lf 1908903) (lf 1908903)) (node (lf 12175328513094792527882) (lf 9150611991234194735176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818463007429755056) (lf 7453340366678639755276) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 47832447049751) (lf 100061598367755) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 1720516) (lf 1130500272620437512) (lf 1720516) (lf 1720516)) (node (lf 3219847) (lf 7674611231267590848538) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397525) (lf 1117019159478976523) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 963869282344288308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 1130517866417356832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 127556100227134) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (node (lf 8338730055520019054755) (lf 1080947480969560088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 16175177901) (lf 720650713075810312) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 85771235967004) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 8265105201110486532124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 6272631656766815633428) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1008911876090232843) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 9150548925446248644652) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 1130514566540247052) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 8781415878990712094752) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 8486204919017992585240) (lf 2214846491) (lf 2214846491)) (node (lf 16711688345) (lf 9150593965840568942644) (lf 16711688345) (lf 16711688345)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 12148121765) (lf 6715389547731715719196) (lf 12148121765) (lf 12148121765)) (node (lf 1876165) (lf 9150593972437638709312) (lf 1876165) (lf 1876165)) (node (lf 61030076833839) (lf 1044949471886704648) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 1008900880973791243) (lf 5570256915) (lf 5570256915)) (node (lf 95119232770189) (lf 1026906484061798428) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1117018059967332442) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 8191075027137100775446) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 1035945568885194759) (lf 10268893333) (lf 10268893333)) (node (lf 450611) (lf 1035922479409578028) (lf 450611) (lf 450611)) (node (lf 52232909905947) (lf 1130534358286712852) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 7674701308757696561188) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 6715425574329711493144) (lf 14966579355) (lf 14966579355)) (node (lf 864795044384964764) (lf 8486367065097252634678) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1062975421309026468) (lf 1130507971886301232) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408201))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8264952076524132401176) (lf 1318945) (lf 1318945)) (node (lf 532543) (lf 900819987072614454) (lf 532543) (lf 532543)) (node (lf 1612353545167495266) (lf 1130525564072607792) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 9887652997286160605194) (lf 9329000455) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15369281669) (lf 8264916049926136627228) (lf 15369281669) (lf 15369281669)) (node (lf 15503843529) (lf 1035933474525855808) (lf 15503843529) (lf 15503843529)) (node (lf 110620845065368920025317422) (lf 7010429357724455305228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 94567328989228) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 1080949679992946716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 136347495776346) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161176) (lf 747680007421476886) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268876937) (lf 123151745499147) (lf 10268876937) (lf 10268876937)) (node (lf 12148170899) (lf 9150666019036560490540) (lf 12148170899) (lf 12148170899)) (node (lf 794653) (lf 1130496975025029142) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 7674701309857208188966) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 7379562404179991855128) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 100062672404534) (lf 1581121) (lf 1581121)) (node (lf 128108608659657) (lf 1130534361910591562) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385055) (lf 1008889888743620632) (lf 385055) (lf 385055)) (node (lf 12282355879) (lf 7379517370382741323804) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 109958277054536) (lf 15638012101) (lf 15638012101)) (node (lf 132507191877809) (lf 720652912099065868) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339658901) (lf 1026919680415924276) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 819749696221659180) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1117019159479009382) (lf 1728595) (lf 1728595)) (node (lf 210014103650366) (lf 1071984264730230806) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888236565) (lf 1117015860944044039) (lf 18143888236565) (lf 18143888236565)) (node (lf 30239992635415) (lf 864790091615698996) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269340830) (lf 1130517866014703642) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227943) (lf 909823887658270768) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 963853889181499416) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 1116992771199942710) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712016073) (lf 5903624711100845686792) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 1140957193) (lf 1140957193)) (node (lf 15637717129) (lf 8855301932278463594524) (lf 15637717129) (lf 15637717129)) (node (lf 14027415693) (lf 9150666034429723279432) (lf 14027415693) (lf 14027415693)) (node (lf 1666396739890462770) (lf 1071933684510818316) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279848181766) (lf 1026920777309929483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62125695672337) (lf 8265042159511796252716) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 1130525561388253192) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 1044931880908357658) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 1117024657037197323) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953510041) (lf 8855401024664405458996) (lf 12953510041) (lf 12953510041)) (node (lf 140752589668560) (lf 1130494776941264932) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309873) (lf 127556502880324) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490069641) (lf 3408249) (lf 13490069641) (lf 13490069641)) (node (lf 55528894341157) (lf 8855446045267516456984) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715013) (lf 9150548936441364922432) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856929895) (lf 738665111585325064) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 810742494416699403) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 1008892084881145884) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1035945569153761366) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 7010555462912068419604) (lf 974951) (lf 974951))) (node (node (lf 48930482233367) (lf 105562445267008) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607917) (lf 1080958476085837868) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 1130485979774369812) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 855771896036704288) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 6715389545532692463640) (lf 4228112411) (lf 4228112411)) (node (lf 172627486720042) (lf 1035926877456089140) (lf 172627486720042) (lf 172627486720042)) (node (lf 1035953273856082082) (lf 138004279902246) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 8855247886883911794712) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592287) (lf 900819988146356278) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 1130514569895690302) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611021453) (lf 810731499300257799) (lf 11611021453) (lf 11611021453)) (node (lf 125906229436549) (lf 9150359765465805717532) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661570236610) (lf 1116998268758081600) (lf 117661570236610) (lf 117661570236610)) (node (lf 131957436235950) (lf 8191029985643268849676) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 819754091852234763) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 7084360466799689891884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 8855464099248444571744) (lf 16174948559) (lf 16174948559)) (node (lf 140754200477928) (lf 792716003695263766) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2080612379) (lf 126450683035659) (lf 2080612379) (lf 2080612379)) (node (lf 1482805) (lf 819754094268170292) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 1130517865746268182) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 127554489614374) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 8412580072309605793816) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028256) (lf 8486511180285328752694) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175145191) (lf 138003608223832) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187979) (lf 83569997447175) (lf 1187979) (lf 1187979)) (node (lf 1035927981531652258) (lf 8412535038512355262492) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455598217) (lf 8486511190180933402696) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789224625) (lf 7010528436916257636364) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10537312389) (lf 98965375500340) (lf 10537312389) (lf 10537312389)) (node (lf 11745452199) (lf 819749697295401004) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 1130484879457419272) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952545) (lf 720660608680460314) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946378261) (lf 1080989262411497479) (lf 1946378261) (lf 1946378261)) (node (lf 11437512784544503578646) (lf 900818887560986676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338137) (lf 1130534358689366042) (lf 6510338137) (lf 6510338137)) (node (lf 3195179) (lf 909831584239665214) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 963853890255241240) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 8265042170506912530496) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098570) (lf 7010438362724686807048) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731785) (lf 85771235835932) (lf 2214731785) (lf 2214731785)) (node (lf 1908873) (lf 8265042150715703230492) (lf 1908873) (lf 1908873)) (node (lf 14027366541) (lf 117654858448982) (lf 14027366541) (lf 14027366541)) (node (lf 2056419) (lf 7010438369321756573716) (lf 2056419) (lf 2056419))) (node (node (lf 118209782145171) (lf 1080963973643681803) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795126800) (lf 8855337969871575646252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557713788950) (lf 1130488178260787212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3449251) (lf 936833390794637338) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 6715317487938654404632) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711606425) (lf 98963160776756) (lf 16711606425) (lf 16711606425)) (node (lf 140752589553824) (lf 1130514568150859812) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473717) (lf 127557308186704) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 10773348927599370608674) (lf 8855464059666025971736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369543875) (lf 105560230543424) (lf 15369543875) (lf 15369543875)) (node (lf 7584211047) (lf 8781442887394336833544) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252833928) (lf 864785690750451723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 1080949679992815644) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1117010363385987158) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 6272586621870053474326) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 963880277192015883) (lf 48929945329673) (lf 48929945329673)) (node (lf 16174686353) (lf 1008900881645305900) (lf 16174686353) (lf 16174686353)) (node (lf 6376087635) (lf 1130494775867523092) (lf 6376087635) (lf 6376087635)) (node (lf 3211535) (lf 1044949473497317408) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 774702704831594520) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371210584090) (lf 1116991671688314932) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1603336999258325028) (lf 1130511270018580522) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 7896026202248525037592) (lf 53330676293657) (lf 53330676293657)) (node (lf 516127) (lf 8265105215404137693238) (lf 516127) (lf 516127)) (node (lf 16040911075) (lf 138004280098878) (lf 16040911075) (lf 16040911075))) (node (node (lf 6346382602072256233604) (lf 819738704393715736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628540203047) (lf 7896017197248293535772) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200178882) (lf 8412679177889687191624) (lf 126458200178882) (lf 126458200178882)) (node (lf 1974385) (lf 6493947545257412608012) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 900818886352863243) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 8264952087519248678956) (lf 4228259887) (lf 4228259887)) (node (lf 14027399313) (lf 9150666047623862812768) (lf 14027399313) (lf 14027399313)) (node (lf 2105581) (lf 882787996242837526) (lf 2105581) (lf 2105581))) (node (node (lf 6107127827) (lf 136347495645195) (lf 6107127827) (lf 6107127827)) (node (lf 1387137825643986964) (lf 819754095341912116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087631) (lf 1130534358420930582) (lf 6376087631) (lf 6376087631)) (node (lf 3211553) (lf 855777393594843178) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 7896107267041817853976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575601) (lf 8486529194683838267446) (lf 12953575601) (lf 12953575601)) (node (lf 136905372803301) (lf 1130534363252768862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302667) (lf 1116976278524854279) (lf 1302667) (lf 1302667)) (node (lf 15637733541) (lf 9150404801462079504412) (lf 15637733541) (lf 15637733541)) (node (lf 58829979639883) (lf 8486529204579442917448) (lf 58829979639883) (lf 58829979639883)) (node (lf 8892402629997261095088) (lf 8781415867995595816972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 864791188308672523) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 864785692495446060) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1130493675550572552) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 747682206444732442) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 126450951569415) (lf 2214830093) (lf 2214830093)) (node (lf 12819292327) (lf 900818888634728500) (lf 12819292327) (lf 12819292327)) (node (lf 53332690018337) (lf 1130500274231050272) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 8191291221909447508030) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 1026904284635807768) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8855337980866691924032) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 693629115311538184) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436088337) (lf 1035913683047514123) (lf 5436088337) (lf 5436088337)) (node (lf 58827026571307) (lf 8855337961075482624028) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756332376204) (lf 8486511197877514797142) (lf 129756332376204) (lf 129756332376204)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763))) (node (node (lf 963870386017198226) (lf 963875879145439243) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030849709) (lf 8412679162496524402732) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038103) (lf 1130496974353940492) (lf 14967038103) (lf 14967038103)) (node (lf 3383707) (lf 738678305724858400) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 702645110793535512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2039989) (lf 8486511179185817124916) (lf 2039989) (lf 2039989)) (node (lf 6778806339) (lf 1130534359360454692) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 130857453863000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 15369281699) (lf 1080947480969691160) (lf 15369281699) (lf 15369281699)) (node (lf 13490495621) (lf 8486511185782886891584) (lf 13490495621) (lf 13490495621)) (node (lf 7584210991) (lf 1044942874816839688) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 94564040146951) (lf 5570207763) (lf 5570207763)) (node (lf 1351106279510409228) (lf 1008892085552283676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 1117015860944044122) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7010483406417541988374) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421438472) (lf 1117002668079775816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 3691421747) (lf 1026915280154820652) (lf 3691421747) (lf 3691421747)) (node (lf 6107586587) (lf 1130514567077117972) (lf 6107586587) (lf 6107586587)) (node (lf 3178773) (lf 6272640672762163413028) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 774702705905336344) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 864791190053584950) (lf 12685058221) (lf 12685058221)) (node (lf 1062977070778040516) (lf 1130525563669954602) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 8486322012608304431128) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 105565935550622) (lf 9150548930943806783542) (lf 105565935550622) (lf 105565935550622)) (node (lf 16577781927) (lf 1130517869235929162) (lf 16577781927) (lf 16577781927))) (node (node (lf 253963) (lf 900803497686532120) (lf 253963) (lf 253963)) (node (lf 10847144912193109417990) (lf 810733701947621404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 9150548940839411433544) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723467824) (lf 693631314334793740) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268876947) (lf 1008905279020367879) (lf 10268876947) (lf 10268876947)) (node (lf 7449468971) (lf 9150395803058917769260) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353737) (lf 1080989262411546724) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449862207) (lf 936831191771381782) (lf 7449862207) (lf 7449862207))) (node (node (lf 86871888846986) (lf 1035951066443415563) (lf 86871888846986) (lf 86871888846986)) (node (lf 12685058197) (lf 7896071253637961613364) (lf 12685058197) (lf 12685058197)) (node (lf 105784551419033653416149022) (lf 1130496975293464602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 127554758049834) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 8486403077401597247512) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953559201) (lf 1035927976967716918) (lf 12953559201) (lf 12953559201)) (node (lf 15638241481) (lf 6272523563778688778248) (lf 15638241481) (lf 15638241481))) (node (node (lf 1695903) (lf 810733698323546123) (lf 1695903) (lf 1695903)) (node (lf 1450149) (lf 8265006121918684200988) (lf 1450149) (lf 1450149)) (node (lf 12175328519692063694858) (lf 1035937872572366920) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974947) (lf 855760900920426508) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 100064886997046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622125) (lf 8855301941074556616748) (lf 35737416622125) (lf 35737416622125)) (node (lf 1720468) (lf 1130507969201946632) (lf 1720468) (lf 1720468)) (node (lf 3227907) (lf 765696604954247194) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 131948912394247) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953510069) (lf 8265105214304626065460) (lf 12953510069) (lf 12953510069)) (node (lf 141302345490641) (lf 137999447425056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 1071961172301512766) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3424627) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351717) (lf 1116976278525394968) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8412679173491640680512) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 1044923083607244808) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 1080949679992307723) (lf 11879456909) (lf 11879456909)) (node (lf 783720904639398026) (lf 8412679153700431380508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 8486529212276024311894) (lf 5436465227) (lf 5436465227)) (node (lf 991351) (lf 6272640663966070390804) (lf 991351) (lf 991351))) (node (node (lf 18143619768341) (lf 1026926274868150283) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 1008900880974168108) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348761) (lf 1130517865075179532) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293449) (lf 792721501253402656) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 702645111867277336) (lf 2214846487) (lf 2214846487)) (node (lf 2039961) (lf 8486529193584326639668) (lf 2039961) (lf 2039961)) (node (lf 15369789635) (lf 1130514568285077542) (lf 15369789635) (lf 15369789635)) (lf 3440955))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 11611185285) (lf 7084324429206577840156) (lf 11611185285) (lf 11611185285)) (node (lf 1613957) (lf 8486529200181396406336) (lf 1613957) (lf 1613957)) (node (lf 7449960527) (lf 127552476348424) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 1008900883859898412) (lf 10134659219) (lf 10134659219)) (node (lf 103915460059277) (lf 8855464061865049227292) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 126450951569498) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 1044923084546768918) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88520954929289) (lf 1035945568885194763) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405347) (lf 8855473077860397006892) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 1130488178931875862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 8781505953182282924068) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 7084360455804573614104) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 864791191127326774) (lf 1564735) (lf 1564735)) (node (lf 1062977070777794724) (lf 1130511270421233712) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 8412526029114077249560) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211759) (lf 8265042165009354391606) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219110) (lf 138004279984176) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652997285959254020) (lf 702645114081869848) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 99517413499013) (lf 8412490002516081475612) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909065) (lf 8855473088855513284672) (lf 15503909065) (lf 15503909065)) (node (lf 132507192058063) (lf 5682272791614206427148) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 1080958476085461003) (lf 12013723795) (lf 12013723795)) (node (lf 8707655931444491223180) (lf 1116978477548781596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078771728) (lf 1117024657037197402) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 25233924184) (lf 6494019608349008805910) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805780617) (lf 123154631229530) (lf 10805780617) (lf 10805780617)) (node (lf 12282388643) (lf 7084369478396991160372) (lf 12282388643) (lf 12282388643)) (node (lf 191321466421276) (lf 1130500273559961622) (lf 191321466421276) (lf 191321466421276)) (node (lf 3490073) (lf 1044939578295173158) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 7896071238244798824472) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 1080963973643976758) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638257893) (lf 1130525566220091472) (lf 15638257893) (lf 15638257893))) (node (node (lf 647199) (lf 1026904284635267083) (lf 647199) (lf 647199)) (node (lf 15503646887) (lf 7896026204447548293148) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 1080973869248626760) (lf 13490495625) (lf 13490495625)) (node (lf 132507057856721) (lf 6272640659568023879692) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537345173) (lf 1035926877187244043) (lf 10537345173) (lf 10537345173)) (node (lf 11879702695) (lf 8264961094718503436332) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 9150666050922397696102) (lf 6107619411) (lf 6107619411)) (node (lf 17249018097) (lf 6051252716781923729434) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307581975) (lf 8855301945472603127860) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 137999044771866) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 936845485422542896) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 10000375941) (lf 10000375941)) (node (lf 3422871587) (lf 8265105198911463276568) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595480224) (lf 9150666024534118629430) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9150666052579048063176) (lf 666607517547266056) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214731789) (lf 963856087935844363) (lf 2214731789) (lf 2214731789)) (node (lf 1450121) (lf 9150449837458353291292) (lf 1450121) (lf 1450121)) (node (lf 13624713357) (lf 1008923970718351446) (lf 13624713357) (lf 13624713357)) (node (lf 2056439) (lf 5682272796012252938260) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446929) (lf 8412616112101741101100) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775720983) (lf 138004279656456) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7453340374375221149722) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1117024658312331376) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688375) (lf 9150548929844295155764) (lf 16711688375) (lf 16711688375)) (node (lf 123709957996704) (lf 1130496975964553252) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 936859779073704010) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490135177) (lf 3424633) (lf 13490135177) (lf 13490135177)) (node (lf 55528357404677) (lf 9150593950447406153752) (lf 55528357404677) (lf 55528357404677)) (node (lf 1459205866317692932) (lf 1008911876090445888) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584211051) (lf 6494019600652427411464) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879587985) (lf 810742500255236140) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 1026906483659063324) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 8855473100950141190230) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 7453340371076686266388) (lf 974935) (lf 974935))) (node (node (lf 48929945346057) (lf 1080969471201902603) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030833297) (lf 1116987273641672748) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287234073) (lf 1130488178797658132) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 8191210140623480274976) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 7084324427007554584600) (lf 6375596059) (lf 6375596059)) (node (lf 172627486720026) (lf 8855473082258443518004) (lf 172627486720026) (lf 172627486720026)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 35736342732817) (lf 9150395792063801491480) (lf 35736342732817) (lf 35736342732817)) (node (lf 4228309039) (lf 8855337975369133785142) (lf 4228309039) (lf 4228309039)) (node (lf 131407277777063) (lf 1130517868430622782) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10537246853) (lf 810731499300257803) (lf 10537246853) (lf 10537246853)) (node (lf 8412526040113556504708) (lf 6715425576528734748700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457663258818) (lf 9150666030031676768320) (lf 126457663258818) (lf 126457663258818)) (node (lf 131957436039342) (lf 5903651734897633214476) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7748434236364146507923) (lf 819754097556504628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 7379508371979579588652) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 9150612004428334268512) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105595) (lf 855766398478565398) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 7114276871) (lf 1946378259) (lf 1946378259)) (node (lf 29140480991253) (lf 8264961099116549947444) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338135) (lf 137998776336406) (lf 6510338135) (lf 6510338135)) (node (lf 3277083) (lf 7010555475006696325162) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 864774698452910104) (lf 123708011454621) (lf 123708011454621)) (node (lf 1441187619047604256) (lf 1008906379203444790) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904835915977) (lf 16846225496) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302673) (lf 83569997447179) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 8486322014807327686684) (lf 11879637157) (lf 11879637157)) (node (lf 128106595131529) (lf 1008916274808094792) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419117745) (lf 765688908372852748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147990677) (lf 1080962874132037643) (lf 12147990677) (lf 12147990677)) (node (lf 12819226795) (lf 9150404810258172526636) (lf 12819226795) (lf 12819226795)) (node (lf 1761491) (lf 1130485978969063432) (lf 1761491) (lf 1761491)) (node (lf 17248952513) (lf 6272631660065350516762) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946378253) (lf 1080989262411497483) (lf 1946378253) (lf 1946378253)) (node (lf 11437512780695877238806) (lf 8265042163909842763828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338129) (lf 1130493677161185312) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 8191264200311683235902) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 8855401009271242670104) (lf 15235063971) (lf 15235063971)) (node (lf 5570650179) (lf 8412616123096857378880) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545429098538) (lf 675614716802023432) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881714614408) (lf 8412616103305648078876) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906513037) (lf 1080981565830021206) (lf 15906513037) (lf 15906513037)) (node (lf 2056403) (lf 675621313871790100) (lf 2056403) (lf 2056403))) (node (node (lf 118209782210711) (lf 1116992771199516683) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645491191824) (lf 9150485875051465343020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856315822102) (lf 1130491476795719692) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3482023) (lf 127553684307994) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 7084252369413516525592) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581237) (lf 1080962874132348980) (lf 1581237) (lf 1581237)) (node (lf 1859683) (lf 1130517866685792292) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1071971067906162768) (lf 3522869) (lf 3522869)))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 10773348923200854310916) (lf 9150611964845915668504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 1080969471202115648) (lf 15369543875) (lf 15369543875)) (node (lf 62129856897103) (lf 7674701293364533772296) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 900814488306286599) (lf 1204243) (lf 1204243)) (node (lf 1351106279510458404) (lf 1116978477548650524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 1026943867054456922) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 693636811892932630) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233353) (lf 1008916274136809479) (lf 48930482233353) (lf 48930482233353)) (node (lf 132504104607889) (lf 8855446056262632734764) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087627) (lf 1130496974890811412) (lf 6376087627) (lf 6376087627)) (node (lf 3244303) (lf 127554086961184) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 8264916047727113371672) (lf 10805829787) (lf 10805829787)) (node (lf 12953559221) (lf 9150666023434607001652) (lf 12953559221) (lf 12953559221)) (node (lf 195719848296484) (lf 1130514568553513002) (lf 195719848296484) (lf 195719848296484)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 819738701105381400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4228309039) (lf 8412679167994082541622) (lf 4228309039) (lf 4228309039)) (node (lf 15504007335) (lf 1130534361105285182) (lf 15504007335) (lf 15504007335))) (node (node (lf 139275) (lf 864774695634010123) (lf 139275) (lf 139275)) (node (lf 10846928735012479320070) (lf 810733700873879580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 8486466154184659615816) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 7010456379322219577356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 963869282075574283) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 8412526040109193527340) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 1035953265735155812) (lf 16175079633) (lf 16175079633)) (node (lf 2105533) (lf 8191237156723686408214) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 136348770959450) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 169328347742228) (lf 8855256909476329340980) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087583) (lf 1130491477735243802) (lf 6376087583) (lf 6376087583)) (node (lf 3244321) (lf 8191210146121038413866) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773784) (lf 900803494398197784) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575585) (lf 1026920777712959542) (lf 12953575585) (lf 12953575585)) (node (lf 16175145189) (lf 138004683096174) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433739) (lf 1116976279800709144) (lf 1433739) (lf 1433739)) (node (lf 1450151) (lf 7379562406379015110684) (lf 1450151) (lf 1450151)) (node (lf 58829979607107) (lf 1026930673317609544) (lf 58829979607107) (lf 58829979607107)) (node (lf 9445818464107209818288) (lf 7010555458514021908492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238650343447) (lf 900819985864507399) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 8265006130714777223212) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 6494019610548032061466) (lf 3187075) (lf 3187075))) (node (node (lf 1946329101) (lf 126450951569419) (lf 1946329101) (lf 1946329101)) (node (lf 12819292311) (lf 8855337974269622157364) (lf 12819292311) (lf 12819292311)) (node (lf 53332689952801) (lf 1130507970812559392) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 1044949475510583358) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 1035911484024766488) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 6051252706886319079432) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 85769020735495) (lf 5436219409) (lf 5436219409)) (node (lf 7181017131) (lf 9150485866255372320796) (lf 7181017131) (lf 7181017131)) (node (lf 129755929673868) (lf 1008923971389489238) (lf 129755929673868) (lf 129755929673868)) (node (lf 1728691) (lf 6272613642368306118676) (lf 1728691) (lf 1728691))) (node (node (lf 963870386419859607) (lf 963875882702389312) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12953460911) (lf 8486466138791496826924) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 1130500272888872972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 747685504979615776) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413179532) (lf 8264843990133075312664) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581209) (lf 1008905279691817012) (lf 1581209) (lf 1581209)) (node (lf 6778806307) (lf 1130496976098770982) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 1071984269562069086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 125905692565667) (lf 1116976278525526040) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 1008911876761583680) (lf 15369576645) (lf 15369576645)) (node (lf 7449960551) (lf 909801897425715208) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 94567328858156) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 8855446047466539712540) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 125351439925338) (lf 1827023) (lf 1827023)) (node (lf 16577781975) (lf 7674566193072293806102) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929301) (lf 117653784674311) (lf 88520954929301) (lf 88520954929301)) (node (lf 434227) (lf 8855464070661142249516) (lf 434227) (lf 434227)) (node (lf 6107521051) (lf 1130517865612050452) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 7010528450110397169700) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 8855211858086892765208) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 1062977070778040484) (lf 138004279935018) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3178845) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 819738702179123224) (lf 88521357631641) (lf 88521357631641)) (node (lf 105565935485086) (lf 1008906378532306998) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870068535266394278) (lf 138002265997386) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385035) (lf 83568923705351) (lf 385035) (lf 385035)) (node (lf 88859811120685952352403462) (lf 8855247889082935050268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1008916274136957000) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192074449) (lf 8191048000041778364428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339626131) (lf 1008905279020367883) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 7084369473998944649260) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1117018059967381604) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014640652382) (lf 1044949472826228758) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85772310036618) (lf 123152416636939) (lf 85772310036618) (lf 85772310036618)) (node (lf 12148056213) (lf 864790090541957172) (lf 12148056213) (lf 12148056213)) (node (lf 123710025162959) (lf 1130500273828397082) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309861) (lf 7674701315354766327856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 900803495471939608) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 8855473083357955145782) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803273) (lf 6493884492663606050824) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1695919) (lf 810733704162213916) (lf 1695919) (lf 1695919)) (node (lf 11879620745) (lf 8412580074508629049372) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 8855473093253559795784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1044939576550342668) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 1008906378532012043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 9150449846254446313516) (lf 62126769446959) (lf 62126769446959)) (node (lf 14094467220) (lf 1130514566271811592) (lf 14094467220) (lf 14094467220)) (node (lf 3252619) (lf 8191120065332397817882) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638235) (lf 131948912394251) (lf 103914654638235) (lf 103914654638235)) (node (lf 1499317) (lf 8412679166894570913844) (lf 1499317) (lf 1499317)) (node (lf 123710025113761) (lf 1130525562998865952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 1044957172092092478) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760533807327459983364) (lf 3539315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528357404707) (lf 8412724187497681911832) (lf 55528357404707) (lf 55528357404707)) (node (lf 1859779) (lf 8486466149786613104704) (lf 1859779) (lf 1859779)) (node (lf 15906676909) (lf 6272631650169745866760) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 1116978477548142599) (lf 14026940557) (lf 14026940557)) (node (lf 95669055742090) (lf 8486466129995403804700) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 1026938369899003990) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 6494019607249497178132) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1026926277485690944) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686289) (lf 1026915279752085548) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1130525561656688652) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 1044931881311010848) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 8855139800492854706200) (lf 4228128799) (lf 4228128799)) (node (lf 1116998272919437464) (lf 1026919678201331764) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15369789603) (lf 1130517866820010022) (lf 15369789603) (lf 15369789603)) (lf 3473723))) (node (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369347237) (lf 7379472334386467536924) (lf 15369347237) (lf 15369347237)) (node (lf 15369543813) (lf 1026926275271098432) (lf 15369543813) (lf 15369543813)) (node (lf 7449960495) (lf 5534689831825006821388) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 1026915282369413164) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 1080990361923141722) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 6272631657866327261206) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 1035945571368353878) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 9150620983040286703660) (lf 417811) (lf 417811)) (node (lf 12765570287405265141786) (lf 1130491477466808342) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 1044949473765752868) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 7379508360984463310872) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 8855301946572114755638) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 8486313005409049673752) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 8412616117599299239990) (lf 35738356211743) (lf 35738356211743)) (node (lf 1612353544697692198) (lf 1130534360165761072) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 95118293082253) (lf 774702701744422923) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 774704904928591900) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909059) (lf 9150620994035402981440) (lf 15503909059) (lf 15503909059)) (node (lf 132507192058031) (lf 6272568601973985820684) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486540) (lf 9150666010240467468316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130793) (lf 765694405930991638) (lf 16712130793) (lf 16712130793))) (node (node (lf 720660063086346376) (lf 125351037190151) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388627) (lf 7379517383576880857140) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 1130507970141470742) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 8781505954281794551846) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 864774697379168280) (lf 123705863938201) (lf 123705863938201)) (node (lf 1441187619047604256) (lf 1116992771199811638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136905372803303) (lf 138004280246352) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647215) (lf 1026904287253135384) (lf 647215) (lf 647215)) (node (lf 127005875298467) (lf 819740900128636956) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 1117002666804461640) (lf 15638077641) (lf 15638077641)) (node (lf 132507057660081) (lf 1044926382410612748) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876933) (lf 98963160465415) (lf 10268876933) (lf 10268876933)) (node (lf 12819243183) (lf 8412535047308448284716) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 1117024657037197418) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 6272613645666841002010) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830107) (lf 1117015862219309152) (lf 2214830107) (lf 2214830107)) (node (lf 65424633159703) (lf 9150449850652492824628) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609909481630) (lf 1130525562596212762) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309863) (lf 127555160703024) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 8412679151501408124952) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 7896107289032050409536) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 5903633718300100444168) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473613) (lf 85767946993671) (lf 3288473613) (lf 3288473613)) (node (lf 1908913) (lf 7896107269240841109532) (lf 1908913) (lf 1908913)) (node (lf 15906463885) (lf 1026938369496268886) (lf 15906463885) (lf 15906463885)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 118208171548823) (lf 100062672109579) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215908654132681342992) (lf 8486403088396713525292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856315822162) (lf 1130534357481406472) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3326211) (lf 855768597501820954) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 6346382606463792283672) (lf 103914654638229) (lf 103914654638229)) (node (lf 1499289) (lf 1008905279020679220) (lf 1499289) (lf 1499289)) (node (lf 140752589668512) (lf 1130500274499485732) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391797) (lf 127556905533514) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900803498022609028) (lf 3449251) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 55528894275589) (lf 8486529178191163850776) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495683) (lf 1026926274868363328) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929871) (lf 8781415865796572561416) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027071633) (lf 819749693805658123) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 1035913683048022044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 9150621006130030886998) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 1044939577087213588) (lf 974903) (lf 974903))) (node (node (lf 18143619751945) (lf 1116998268757737483) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953460881) (lf 8412724198492798189612) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 1130491477332590612) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 1044939577892519968) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 7379472332187444281368) (lf 4228112407) (lf 4228112407)) (node (lf 172627486654490) (lf 9150620987438333214772) (lf 172627486654490) (lf 172627486654490)) (node (lf 195719848542276) (lf 1130500274902138922) (lf 195719848542276) (lf 195719848542276)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 7084369463003828371480) (lf 53330676293661) (lf 53330676293661)) (node (lf 516151) (lf 9150485880549023481910) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 138001460691006) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 810731505138958360) (lf 11610988677) (lf 11610988677)) (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 126458200129730) (lf 963880277460566088) (lf 126458200129730) (lf 126458200129730)) (node (lf 1080995317645164718) (lf 6051225687487578062860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220629) (lf 864790088797028363) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 7896017206044386557996) (lf 3288719403) (lf 3288719403)) (node (lf 15101206729) (lf 9150621011627589025888) (lf 15101206729) (lf 15101206729)) (node (lf 2056429) (lf 8191210135125922136086) (lf 2056429) (lf 2056429))) (node (node (lf 6107144219) (lf 7114276875) (lf 6107144219) (lf 6107144219)) (node (lf 169328347856932) (lf 8412535051706494795828) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510338079) (lf 1130525562327777302) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 1044931881982099498) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 8855301930079440338968) (lf 123708011454617) (lf 123708011454617)) (node (lf 175926222913568) (lf 8855446061760190873654) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712016103) (lf 138004682096728) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433745) (lf 83572212711448) (lf 1433745) (lf 1433745)) (node (lf 1368229) (lf 819740901202378780) (lf 1368229) (lf 1368229)) (node (lf 1044949476249731208) (lf 8855446071655795523656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9445818464107210014928) (lf 8191120057635816423436) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147925125) (lf 1116991671687872523) (lf 12147925125) (lf 12147925125)) (node (lf 16040452267) (lf 7379562415175108132908) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1130488177992351752) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 6493992588950267789338) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 1080989264223535204) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292339) (lf 8412616116499787612212) (lf 12819292339) (lf 12819292339)) (node (lf 6510338081) (lf 1130494776672829472) (lf 6510338081) (lf 6510338081)) (node (lf 3260715) (lf 1044946176975650878) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 9150548914451132366872) (lf 11476983971) (lf 11476983971)) (node (lf 6644392003) (lf 8486403099391829803072) (lf 6644392003) (lf 6644392003)) (node (lf 1630363545428901930) (lf 8191029983444245594120) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 1008892087766876188) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 8486403079600620503068) (lf 1400875) (lf 1400875)) (node (lf 129756332376260) (lf 1117010363385856086) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056371) (lf 6051225691885624573972) (lf 2056371) (lf 2056371))) (node (node (lf 819742003801809042) (lf 1116992772475125814) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11216124835161333678096) (lf 963864884297777196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038163) (lf 1130493675819008012) (lf 14967038163) (lf 14967038163)) (node (lf 3514795) (lf 1071941381092212762) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413228692) (lf 7379400274593406222360) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953493657) (lf 1116991671688183860) (lf 12953493657) (lf 12953493657)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 1044957173300052048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 11611185315) (lf 1035911484293300248) (lf 11611185315) (lf 11611185315)) (node (lf 1646789) (lf 1116998268757950528) (lf 1646789) (lf 1646789)) (node (lf 62129856897071) (lf 855758701897170952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 963864884028997643) (lf 1543675923) (lf 1543675923)) (node (lf 1351106279510458380) (lf 8412724189696705167388) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695947) (lf 123152416637018) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 6051252714582900473878) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454868) (lf 1008916277022687304) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8855301943827497320592) (lf 9150593961442522431532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087579) (lf 1130500273425743892) (lf 6376087579) (lf 6376087579)) (node (lf 3260687) (lf 1071944679627096096) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 8412490000317058220056) (lf 10805829783) (lf 10805829783)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425541) (lf 1130517867088445482) (lf 128108474425541) (lf 128108474425541)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 8264961083723387158552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864796144030826654) (lf 8486466144289054965814) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577847527) (lf 1130525565414785092) (lf 16577847527) (lf 16577847527))) (node (node (lf 139271) (lf 900803493189844999) (lf 139271) (lf 139271)) (node (lf 10847144907794593103878) (lf 8264952078723155656732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 963880278534307912) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317723713616) (lf 7453178237092054122508) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 83417800140907063963435012) (lf 98962086723595) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 810742498040643628) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 8855473108646722584676) (lf 15101206673) (lf 15101206673)) (node (lf 1941693) (lf 1044942875756363798) (lf 1941693) (lf 1941693))) (node (node (lf 87421711769747) (lf 1026943867054456839) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058227) (lf 9150404814656219037748) (lf 12685058227) (lf 12685058227)) (node (lf 6376054863) (lf 1130493676758532122) (lf 6376054863) (lf 6376054863)) (node (lf 3277089) (lf 1044939578563608618) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 8265042148516679974936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17248559295) (lf 8855464076158700388406) (lf 17248559295) (lf 17248559295)) (node (lf 136904835899593) (lf 5682227753418909384712) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695883) (lf 774704900767711243) (lf 1695883) (lf 1695883)) (node (lf 1368201) (lf 7896071240443822080028) (lf 1368201) (lf 1368201)) (node (lf 12175256455500754599946) (lf 8855464086054305038408) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464106941382832) (lf 1044931879968833548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447000599) (lf 900819985864507403) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 8412580083304722071596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 1130496974085505032) (lf 14161584277) (lf 14161584277)) (node (lf 3195139) (lf 7010528444612839030810) (lf 3195139) (lf 3195139))) (node (node (lf 10477894764999764770828) (lf 1080990361923141643) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642742935) (lf 9150485879449511854132) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 1130514567882424352) (lf 6510223393) (lf 6510223393)) (node (lf 3457325) (lf 999903577189843006) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 83569997987864) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 963875879414054976) (lf 15235326147) (lf 15235326147)) (node (lf 1974509) (lf 7010483398720960593928) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 85769020735499) (lf 9731940489) (lf 9731940489)) (node (lf 7181033515) (lf 963856088204754972) (lf 7181033515) (lf 7181033515)) (node (lf 129756332327052) (lf 8855446079352376918102) (lf 129756332327052) (lf 129756332327052)) (node (lf 1126035161941164210) (lf 720657310145576980) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 963870386419851410) (lf 105559156588555) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16174686383) (lf 963864885371519020) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 1130507969470382092) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 765699903489130528) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 8412417942723020161048) (lf 1302559) (lf 1302559)) (node (lf 2040001) (lf 8855446060660679245876) (lf 2040001) (lf 2040001)) (node (lf 7181492323) (lf 1130500274633703462) (lf 7181492323) (lf 7181492323)) (lf 3359035))) (node (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 125906229436579) (lf 9150666008041444212760) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495621) (lf 8855446067257749012544) (lf 13490495621) (lf 13490495621)) (node (lf 61030076833871) (lf 936823495189987336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570224147) (lf 1008900880973791239) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 1080989262411497562) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 720658409657204758) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 117653784674315) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 9150611975841031946284) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 1130525562193559572) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 1044928583044513828) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 9150359763266782461976) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 1044961022799544484) (lf 1130534359763107882) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3195229) (lf 1335435) (lf 1335435)) (node (lf 106113677910173) (lf 8855256894083166552088) (lf 106113677910173) (lf 106113677910173)) (node (lf 864796144030826654) (lf 1026920777310224438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 132506789404901) (lf 1130525565817438282) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 253959) (lf 83572212580376) (lf 253959) (lf 253959)) (node (lf 12282290339) (lf 9150395794262824747036) (lf 12282290339) (lf 12282290339)) (node (lf 1477224663142137864) (lf 1026930672914874440) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507192074417) (lf 8781343810401557757964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312403) (lf 1008905281906409524) (lf 10537312403) (lf 10537312403)) (node (lf 7449468967) (lf 7379517379178834346028) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 210014640652350) (lf 127553415872534) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 86871821664394) (lf 123154631311456) (lf 86871821664394) (lf 86871821664394)) (node (lf 846776247694688404) (lf 8265006135112823734324) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123710025162911) (lf 1130507970409906202) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162407) (lf 1044939578966261808) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 8855337958876459368472) (lf 2617548835) (lf 2617548835)) (node (lf 12953460897) (lf 9150620988537844842550) (lf 12953460897) (lf 12953460897)) (node (lf 16712081641) (lf 630578720528236552) (lf 16712081641) (lf 16712081641))) (node (node (lf 927837191354318986) (lf 819740903416971292) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1351817) (lf 8486367050803601473564) (lf 1351817) (lf 1351817)) (node (lf 113263322349706) (lf 1080973869248757832) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 909804096448970764) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279848181778) (lf 1008906381418037302) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35737416605713) (lf 7896107278036934131756) (lf 35737416605713) (lf 35737416605713)) (node (lf 14094467220) (lf 1130517864806744072) (lf 14094467220) (lf 14094467220)) (node (lf 3260675) (lf 8781415875692177211418) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 136347495776267) (lf 86322065875085) (lf 86322065875085)) (node (lf 12282405017) (lf 8486466143189543338036) (lf 12282405017) (lf 12282405017)) (node (lf 141302345490593) (lf 138004279853088) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244337) (lf 1071984267414585406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528894275619) (lf 8486511163792654336024) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 963875880487796800) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677))) (node (node (lf 10805715081) (lf 1116978477548142603) (lf 10805715081) (lf 10805715081)) (node (lf 94569476931722) (lf 963856089278496796) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 8855464093750886432854) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 7010528441314304147476) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346069) (lf 1035933474257109003) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174686381) (lf 1035922479141044268) (lf 16174686381) (lf 16174686381)) (node (lf 48934106505241) (lf 138004279689228) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 7453340377673756033056) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 9150287705672744402968) (lf 6375612447) (lf 6375612447)) (node (lf 4228276267) (lf 8855464075059188760628) (lf 4228276267) (lf 4228276267)) (node (lf 15504007363) (lf 137999850078246) (lf 15504007363) (lf 15504007363)) (lf 3506491))) (node (node (node (lf 9887580933094851559428) (lf 3506559) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148056197) (lf 7895981168451274506268) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 8855464081656258527296) (lf 15369543813) (lf 15369543813)) (node (lf 7449927759) (lf 5682263784414951669772) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 1035922479140667403) (lf 12013707411) (lf 12013707411)) (node (lf 103915728511117) (lf 1035913683316555804) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 1117019159478976602) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716307161176) (lf 7674584207470803320854) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954912905) (lf 1117010363385823243) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405043) (lf 1080958476085968940) (lf 12282405043) (lf 12282405043)) (node (lf 794715) (lf 1130493676490096662) (lf 794715) (lf 794715)) (node (lf 3227927) (lf 1071946878650351652) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 7896017195049270280216) (lf 14966841503) (lf 14966841503)) (node (lf 4362592303) (lf 9150449851752004452406) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365607) (lf 1130517867491098672) (lf 61029808365607) (lf 61029808365607)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p37913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200604f90b51bee01bc05780b501720c3419883271bca381c12182e505ce374c6b08047012606844008419084610d46e090d121a70afc6a350d1a19605640b381611af2364c867c0fb029d432e06890ad00aa08543c887950f2e1cd439e87410ed21e7c3ac87c101520a5c030805b069e17f427f80331c52403470c4801815e02d485a8df7013e0c9c70382e51ba60b9c6b0804701260cc46f28243061a0e841da8d93057e351c8648dc10376071440050c980aa0a543cf87350eaa033485690c702c2000c02d50c780aa058409d90b7852a42663c088490f4920066d580f503c201546bc82bf1a8e057401780cd05af04ec02d877b10de1d5204fd0b710020b5c20c83b5216e200416b8419013e42d46fb83fb1b26430c1e483c70dca2d944f5871f1fd63f9a400c8f511e6027c85a8df7015a07fc0fd81f703e238cc6c98dab01ea200484942d7a18e108c85a8df7216e2d8416b88f511e6027c0379098a16f42d485b8df6a13302bc05e83271c0e4264862c4351b8142f643b8856a16b01dc85a50b7a16e108c86290bd013e01bc8648e33219a02bc05a80bd061a0cc41938de51c0e015486550c980de42dc21190c5217a027c86490cd876a1082864d095016a0c341988327214e37947038dab00aa42942bd909d018e432471150b7a16e4312864ce2909863582862d0bd013e364c8628e332192107405e832d0b4e37dc2a190c3a186423607680f5211943268628e331b26014c85e809f0846432405780b5017a0c34193832d1c0e37dc03790cba13242746e0900b1c51432685e90c6a03301e480c50c59b26014c85e809f212a164484980710af636ac03a819f216a03b46fb90c308464314863c3c10841431603a819b013e02bc05e830d064e381c84c90a51b82031c0dd8d60a187014c20c841d07420c3419881451bca43063c18243052a1d143d350bf845a172285ec1ff03ee38cc6d5857b212542ee43c883d90e620f285cc7a701521d143b850b7876a106285ac32d05b942ce8058e32813f42b46e0809f1b5607846c990b1876a42be21a8418813f42b46e081d70136026403a819b037206840dd8d791ac200d403e875f0e721ef48568dc103ae028c04c809f083a108c21c83471c0d42b60eb81d903b636ac6c990a980ea429a0c5c2430529027e0eb80a3013e02d405e8331065a42a46f28df71c66090c2d385a50a86062c20c83a1052a1e943a08781215a36ac0cf80ed020603f46c98d790282057c71750ad83c242ae1da8d928317075c8558dab03b23704116819103162a02855c19b033e08b40818dc103b6364a854c1e903ca364c6d590a78206067a852c347214702a4850c7bb213f21bc3b4509d81aa0d1c3dd87350ed202a426d9092a13303441a387bb0f821cd43a087690f2e02a484a8e330b4a16a410c81a12132066c6d5509b8be60b042fc48019b56370484c909500da1c442bd8b6105ae2a040ca81d10f121e3439c87410ed6200425b80a90892034c70c84cb1c5142660d081a3034a35e46b09097808a024a84ac4e1212740cc7114851815a02bc210474d8e9a21423a9c6db0ea61c7a848c4790be5423e36586c5054a1872846d0891b55422e23a8538a11301d40cf508789ea169a7f6c6db1fd9414e27a85c288371b6c3804419883602e420c47d5866a1a4405d841c8ea31d443ea4253a0a61f5a128c25104a61b5a842c62d0e15420e83287538ea621d2840c08909ad41fe36e86fea0fb1b6c390504da09a1f5a83dc37520f31c0c83bc39120eb218c3e3c8730f8d1d2e432874b0fd210a23a9c75310c21c0a839c6e90a8d41c62378538a0df043c1c8506d821e14ea825c725209541ae36d8702a0d3093401450678ea61f92830c52d20c141963738720a0c7084c2155061825a14ea82fc7530fca10aa82ec42b0756416e3f287cf90ee1f3a82cc52d20af049429d47c98f9210ac3a587e8a0ab21d4829c8770f8941461b9839090b704dc1d5478590b61b0a3a7c74f0f09413e40c88270fbd413643b8860a097189c38550498c7a1c2a823c22d0b9541163a587d30755202e43b880a86db219c3e4435986da0d6405f5043826e1522108c345042210ba820c32b05b540fe32d8479099d40f6393870a8fe3119400987f110de1cca81dc71d0d2e40e643a8877109540de373903588120ea2819c07909de116425f503182ea03ec098502f869640b63cf902b90de1eea814c3ef0e31409e24686f5091505fe06f817f00cd409624690238c12183e30786d6a04302dc014424d8496093436b501f8dea13bc246501d89de122a80dc0791a86406627884bea02f1c2c37786f10925405627c80be8477136c2824235847602b411a501389d61482808c5bb0e31403e2aa86f5201b13a425085a388a212322d0c5a301761682805c1f30b7a13ac2d2500989d212a4246500781c612ae2558066a00b13a4254848aa0070a2c13b8028a0031b847ffc5670e053ff61fb87189ff71b347fcc3f10e313fde19782dc9feb1c042f48ff390c63fc6439882a9fdf1b3428ec65f0e311436286851d017d3fb6380871f1fd721847f4c87710e93f9e36f85610e053f9637087029fc714bc29880289fc3199c33480a89fbf0d0434d4fdd86f20ff41f14fdb849e0cac1554fd99fb215642ae8c4a9fb3311c2b18c589faf3f5c600856318253f5e2ac855d1809) (ReplayFast.packedGroup 6 0xe8414a87a50e821e043d1873d0eda355403580c909be02a40eb8b7f215236740f28e0300aa01ac26f831f0f461cf43b680c90152075c88cc4f521c7154c2d34b7f83ae0e846eb80551b0a43f40ed81e9211220046d98e0301da03f48718d6f0a8605040af8e00812f0cc404b83b383ae43aa050cb7b0cea2dfa04bc09f2232025c19890c7063601bc87290b506620abc1d982b70832108421181ff03f602841b080091a9a35246a790d91a510d866d98dc71a7243646c2400980de0b9c063800881430284271903306c1446604b90e5216a434a88bc77f0275445607680f521aa366a889d0331b41444602d800302751d1606a84df0e890d361a680a8a207440c26f8d3ea21f21c43de4097855e025a886d1070151442e42f877ea213322433a8c848c531c3c38686290d61441e3bf910590be1db2881c315215634fc3a2c0a90d2a0d363b8834d0e8a1f0a880c2b31b51002618a8347214a1eec00480530e6a360c3d4903305b219246c450ff80da01bc6cd50ab81aa033469f446b88d617ca04bc331012e42aa87ecd9d03c2361287dcd9b03c2360a87ac073038a425a25cc7fd097143c6437877a812f1c44387833100e643bc181809f015a075c0ff81fb03ee07c4869806f0636025c6e38d7f1b2e36b46e780d109ca43c486d8161056e34ca878c0730342068c04980451ad1025e04f833100e643bc869831b00de07c40fd81ff03ae025c6d98d851c06139486c82b71a71436e02990daa1b3014c01880cb02c2427e02d83b78152427c3aa4097813e0cc403990ef21a6090418d806f03e207dc0fd81ff03ae1c44387830305ca025c1d9841908460d1c3dd90330e6a1ea416c86491b12014c1b04097812e034406a83b71b72130c6db50d3857237d21dbc31b00de138c3248b6105b21eac39c876b015203446ca857b1b790d8618d806f1bfa372c6db8e1f05ca034427290a4813f1c44387809f21b201cc1db83610662434c18190ef849e0b82869c361215b10cc8614361876e374c6f2823f00aa027c17187110e1e0d8404c80a303ae42b46e084391c0e0c0c1968421083a0e8421190f086c337941b08e07064e434c877809f21b20bdc6fb831700de01540ff8e33212a02a43b6873d0f46062c868c3a121a1434e1b08e070872370406582c51a8d4346219841886c30edc6e98de5047e4364039809f05c61c44387833906060cb4170802321aa36ac0368361218a03448638dc086c30cb486c807306c2136484a80bf03fe38ca862c31100aa02a4852876d08461cf420c87a307420a521dbd0d9013e0b8c17c82fd1bee381c037830f076e075c0ff81fb03e238cc6c98dc1212a014c06880a90eda1cf43d190c51bca4294864c18b08460e8420c50c5876e075c86c809f05f237dc03782fd1c0e0c3c0ff8e33212a07ec6c9805303e2370406880a90ed21cd43dd82e3068e108c861c3b308310ede1db90b3866242ae1d98420876f0edc0d088011b56436404f82f91bee42ac6e090c7086a42c405e8d9303c2430c71785430a8a43d2855d0d9013e0bf470382bf1a8e033417c8df71bca090c02a83b7034220046d5830f00de0b8c85690c90832108c1a3909d0f7638a439a84cb09861ccc70c8e23006611240c68012a11b42748528e29212a42ca1dbd0ab02b243648688dc121ee36ac86983a1057e351c028809f05fa381c17c8df7061e431439a877b0f3e062c6f283b71b26423487cc1e102754316855815921b2027c17e8e07057e351c066805121a237043aa805b005e06046bc50aba1a60e8486c809f05fa381c15f8d47019a01448688dc105f237dc1878361218a10741188331038a37946bc818b005e1e7c39a875500b6057485550c5a1a2431287bc1bb1001434e86890af1b81434686890d2a1eb169c71950d1a1b2027c17c8df721d60cc46f2824305fa381c187806f2192106421190d0a193436404f82fd1c0e0be46fb8243061e0e8486490aaa1e30d1c8168294a1d710841e0841ca1b3436405990f4a1b3358404f90e508723704062806b0e221c3c8758df7061243d40ff81fb03ee38cc6c98dab034a43640b090f0a1b3014c84a90ad21b202a418b82ad1bc943d604f90e521e70c9c87750f1857a351a877c433083943b64388788a1d7358404f90e50872370406290ad064e01ac17182f505c2374c0118027006e43546d581a500fa1d7439a878721d6107405d81ff03f612fc7198d931c4603d42bd8194a1d7027c21990e58e221c3c183830b00ee0cb48734361813e1c4438780ab015a02bc20e836121ca0c1c874c30b21cf092417050e58116027a871c1f10b4e168405e822d08394386438876a887307c419384390839437e3c88216a1b303d402990d8a1bb02a484f8790900301d40cd409fa16a37dc40090c71b82027c703843308320e841da83b31b2637940298243062e0aec16282951ba6351c3cf80310196058486bc7350eaa016a863c1f1086a107204fd0b51bee027c1728dd305ce35840238073061e20046e090ad057e351c86b81a1012602b4428819b07420ed41d98dab1b26379407a8243218d435e02880d1215a0c3c03790d703fe07ec0fb8e331b2636ac84a816121b703d405490d98ed21dac3b687350e721cf43c887890efe085c0ca85890279435e187806f084210741da83b30846364c6f281610486432a86ac1f72111)) (q (ReplayFast.packedGroup 6 0x2648a68d8300ee0cb416e82e1218e0b8c011823d1afa43540688d7b03b243128a6c071062a19241218d9105960b046968d7f019a0b9489f82d90cd6452e3d5910fa21e0d2a8a4c5451995451e1728d4e82ff01040bf5141988219ac61d5129805e016a87ec09f012e02640bd90fd1baa19246c087110e1e44a46d7843508320f1c1e483bd1bc60b2c1608d350606370c1728b8113e62c5c36d815d06ea41de83b8700a253027c04b809902f636042718071062a378c0ed82cb058234d486c8dc2a1fb36042718071062a01dc19682dd05c2008c13790d51b8636640f090c71b5e436469a82cb1bc505ee0fd90fd02f544168198ddaa14721c43af4749a1460d2a24fc4c30d6905ee04f8097093e05ec04c9033220a12e671082e50582372a24fc17b03f642a487f8099012e027c324849f1b3236a425c82e50582365a25cc1fb215236a41218055062a0b643d487ab0e6a1ce43dd87a103160e8420c8423068e03341658d2e893f027c0bd81fb0972025c24f86490e9244646f047498bfa1c3c38686cd0af619ac68086b5201a14e224fc09f02f619240fd90a921fe12e404c83fb0bfe127c3a482e50aea1c3c386866b1a021ac431f86351a0633d42f4907d217b3fa4414482ba23238923fcd1191ab91d2612180550c920c5416c87a90f561cd439c87bb0f42062c1d08419084619ac1a446018d8642f4414449f8972027c2ff860102f6192427181fb215243fc04c87110e1e1c340f2857b0cd6340435886b50c7e18d432084fb1a0633d46519141019a127c8948b60893f1b3417285e910561d243fc849f228b117c29c5141848643141728ff482f707ec85490ff0972027c04c8315012e37546cd8055206644640bd8ded1be6138c0f2857b01521da43b5876d0e6a1ce439e87bb0ffa1e8c8a0829522870e8420c84230cd60d3a8a0d0331bda138c67d511f808e024a25cc1fb2152027c04c8315012e40cc88c84b9223e37546f98d9b1bda1394038817b00aa07ec88c8df303ca450405490a50eda108c39e84190f460e8414d417b8182034406a80cd018e36c46f78d3702f6354a8a0c1fb223237cc2bd81e500e2015485482e3228202a406080d5019a031c6f78d371aa644bc2548176a28301c402a876b0eda1ce439e87fd0f460a5c67dc011096d12e60fd91192152027c04c8315012e12e48828649227e366467d8de0a27f01bc02a82430e8244f616c87a1227721c43d54cfb813e025c04c81fb0972441432482cf0e221c3c36586c50af633ec5b0861d22530b04181510580de07ec88c9033215236846ed8e1f03ca090c27290c50182034406a80cd018e36dc70d8d3d1ab205ee0bd89b3807e26362548066897301bc88c903321520c5417182e505ce26cc34a8341068612e46d08ddb1c3e079402a874109ca42e22c7d1050f4512e627186490972163c02a913d1319163e2718649097201bc894858f0e7a1e8c3a08dc30582378a2c7c0730eda02a40f2858f03be16546cb8da319de3654635804701ba08b404944b980de35746f08e2500aa1d0426587a11c2e1ce422484b89367446485483152276138c3248683108e1cf43d189b31bc226ee02a874093671c3c38689bb0d6218ac4d9913f19f526ee4dd8d01227f1d0489ec57b1b3144ee88c9033062a376c70f80550e8213943d1873d108e0b543415139858236a289bc665014144a60378d511a9635748948740a26b07640d29133815201fc898c76910de1d72897c073007e024a0bbc711225a019c0bd8177039d44b6388803f0082074a895cb790cca2dea894c7a303ca1cf4893c76d0151447e0fd90fd865a4332858c4ad0a7142be3668538a14f13c42d34b7f847a0b823a0c243052d02668538099223e34e406590b11b650d86324857b0975026685380c101322dfc04f80971bae0c7c02a8d8506c244b46f38243223e34e40658db321ee42bc6ce829501ea1e943a08781027605640ae8d6f086a07141184361a14e026404a809f223a025c6eb831f03e20d82853c09f223a025c6eb831f214e075c0fd81f703e236740368360a14f2dfc03980971bae027c895912d1bce43ac05e9127214e43f2893c243223a0c7c02a90a91b3a449c14b85fd1c0a40cc8948dfd015219243b587390ffa438c701857b097a19ac2238d010c821232893d0a91b3a447418f80550f461cf43b69127015144b619690eaa25701b40378d9d1bce4496844832d2247008c17050fda23a0c7c02a80a90eda1cf43d190fd215e0d8670282c105960d8287ec055052a062c11e8de7065a0b82857c3a1215d429e03990a721fa446e87b8db296ff027c88e80971bae0c7c02a90e51aaa42d40358de716fe10648919125223602a421080b5017a429c6d991291b0a43f40f488011c0608b42d250a783b2076c6ce90a71b0944a68548d9d224f07948718e02a24b090c035831f0ed61ce43d58e05206637f432482d905d20b046e3512396fe10646aa80c5086a36ca5bfc0971bae439485a8de70486355404f911d063e01541d082950f461cf43b68b7f223701ac0eb81f1015203146d94b7fa23637fc6eb90e5216a379c121831f00aa0e8414a87a50e821e043d1873d0eda3554035911d16fe02a406191219a72447e1658e04a23b138c8198dfc96ff2dfc8548d9d03ca0764701900b1b65446e6eb90e5216a379c121831f00aa) (q (ReplayFast.packedGroup 6 0x45e21efc3c1077a2e8c1318c7c86fb103c3ba807507be0fec38886cf0d8a1c34201837d04b60abc15d83b917f645e41eb83d5088a310c50e81ed071e1b6c0cd87cd045a1fbc616886d1ffd0df61be83bd079a2fea1bec7750e221b2c386870f06fa2e4c5fd83d707aa310c50e86db22fa0b9413182e9186a17d416384451aaa460e0f690f6a2fb1b346bf838f0f9a1fbc436870302ca15a46998c0b094a14e21bec6cf0d961b1438783b907820f2415c82a51746322c2fa8c830db631f413185cf1fe90ac61f283e706fa0de41ba82d1055b0ab415891771a5e42a616282bf1b3a0b946cb42b185c6367c69d87751b0e42a46ab80d7225e45fc0dd8d711b6a056c3ba8d8701ae44bc0dd8db503b645fc6b8805302761dec3c0886f10921dcc3d28117031600e46ec82b11b9142a617482e71b920af46fc42ada2fa367c03a87751b0e42a46da81ed033e43dc07e8d571ae2030c0ae82aca1531dd46c380cb02c20ab23bac1f521510ab68c0805105c6016c3aa875710de21c43cf87750316376408b8d5705d20b9c6e482ad1bf1045e03a917f1ae2045c0d0819b033a02b400b8092a2ff01d48bf518180ea00b40178d571ae245fe07e81bf033945f6028806f22e645dc8bc841d03ae07ec0ff81f11af6369c6ca80cb02c204ec3c088490ede02a48bdc4e1222545e61e083cd172545de8b9917583ee43aa8b9c335064e02628b8c379081e0f9287ac0d921e921d643b887520f945be3ba88710ead45b61ba83e522d71f5c43b88610e0145a66cd86491b41165626c84f309da13e42ca90a501aa389470d857b1b4516560c885951b4d459e27680bea2cb0c3c1888dd4876742d419c83b301320cd486390cd21d602ec0eb81f703fe1a4434690ff0d2618646c08dd51b5e3784029830f01a240cc3a484e11bb5458e2709104a19b07ec866516181ae44ba862c0fd21a9425e05680b3212d0ece8a791610766457c19a90c7216a43ac86280ad018e03540688d4d136636e26b4cd6902b635fa8b0c3b322be0cd486390b50bfe431619a831100aa43ac05d81ff0d1a1a4c0fb90ff218a1d248ae84e11be50ed60fd83b4a18b0cd418880550486431426c86910d1a17f4349902f0e810ece8af83350765457e19c8098876b0ed40a744b986ea12e28a3c2d9015243843d55125a24a451c6a9515da06637b28adc423069d4556016807ea29b217c3d151439b0635b469b912b82ba04ea894c0cd018e34a2892c2eb05ce371287ec85f0eb1387602a91289a9f01a4036806f1b3237540fb91248e7b138c882473980a602a48838144868703b407a87388133025c1a1809922091cd606a80a881330d0c04c82c11a9d12e61c7825307c905ee43b87d681431a54713409989720d0c04c8097013e1c3c38686cb0d8a05ec358861d1ba21c3c3888e210e6a0c0c05086631bea0b9489540a181420b946fa473580f20cb41708027097e02ec875417b80aa12e41a1817b013e026418a82cb206636246e58d3d047e033401890fd0e7a0d2c33182970f3e1cd43aa805b02ca387239ec0550f761efc39a873d0f3e1d6414a805b0742058420c84351b6d43f617182e5216a37b2864c45309ad12e61a1817b0972211e8198d888973025c04c8343108e432420c83a1013e014c81984b88e7343546cc44b980de0c546ed824303161e8439c87ab09720b62864c09f206637b46ed8077065a0b7417090c7083a0b8c11e8db703ae07fc0fb80d11c3e3684272806d2189211e1a1817b108e43246c48d8300f243f2864c8470686026404b809f2066432287ec32d05c2009c25f83c121f702ec21050c99bda376c03b832d05ba0b8486382e3004608f46db90d5078203440ed8da1084201b40ff90c509ca387a423c343086a211c6a7d0331c41211e1a18097220a026416585ff058201bc1a1809f062a43241728683a066372a2ffc0d1019a34c21a1c0991a9e03440668343086a454a1a1cd4f21fa43ec121809f0c920154271807101320c54387870d08320e841e4818b0f421e8c39c873d0f56211c16c82e5067e0d0c6458c890d061b6c35886350bfe3fd463e4d4f813e43ec324914d21fa138c0388099062a450c0eb81db03c2432417282e722aa456c1608d9721ee353a8adcd5f21ee36a28accc830cd644228aacdbf058236b2864c24300aa0b643d487ab0e6a1ce43dd87a121920d1a8a7c3d5078e10628a1c055062a02a43b4876d0e6a1cf43dd87a30e82450c0c55115a0ea1c0287dd14d013e138c0388099062a453c85a90fb1b62445469b82cb1be944560ed90d922a943ee04f809902f601c427190fd229a453c8ad9159216a445402a831503e2431c21a80af017a10641d083c70462068487d90f71aa60bac8aa50fb80e243ec6cd80a90ed61db439c873d0f121dfc0ca81450af6150c2d38df2a2b742d406080d101aa03340638db11bde34dc6a981f1086a061401f80670a1e08e28acd0b522b6076c87d91591b61456e862823f22ab45546e25159a16a07dc84480fd1ada20040d08055062a10d487b84191aa60e8401a807d0eba1d7c39a87390f3e1ef414d91578cd60d2a8a7c7110e1e453c1819155858237d28a7d0e500e60b8c8a690fd013e138c0388099065a0b848638023047a43548a790c501a203348a9cd3122a30b2c6df514f83b607846ca514da1fa027c271807102f6) (ReplayFast.packedGroup 6 0x465e2709195a06636da8c8c4cb1c49463e43c87d990e61f628bbc0510196076c10a813b22161e523d7c8490f5d45d60b38d7ca27b20943b242fd80e6036c17e911ea21f08bc2e550ef8f521fa2195c24f06560b8286ec8250e8543363ba80bb03f21a346c7905f8e36364a817d0dd043140ae424876e9b7736ec6be816d1a5936ee0b281631a6121966c68dbb02c23502409c6a30d19204643988128faf164470847aba0be1f5a3d4c86710c916566cf87751b0d1436408882710fd066e0ad839082ef0dd41c84117822e4334817859502ee1dd42868df91b0e014c3d48db503b6066c05c80bb03f238443d58de905c243bc01382491bb212fc6e483111c1601c427090d91fab3f5469d47ab861e1eac70a86910bfa44fc30c8dd88f5713943d5419b8eea14346c387a91b6a076c0298df90b2a1c440cf819b004a03f40ea902b1bd2443c89e8e150f56136427184bf1c151eae187806f01a202a43b588711c261eac15c82d90486376289ec4f70e1a1c3c05f868d0d22037431586b8a21f37e46f4830f00de034405e913d0666376489f82430bfa0b6434487ab0d26443a89ec33722030ae4709502b812244e27eac2cb1c251ea62ca850d0eea361c0298df903da067c0cd90f70046009407e81a11aae35c403580c7006a01f43af875d10e221bc3b587bd0f523f5417080bd061a0cbc25f834b1c2a382c34a84e31c1a02a480581e91c213f566ab806b1bf237a418782d9048609046ec8963855e37224a3cdf90e221c34211844503da067c0cd90f7004603f40d08d571ae201ac063803500fa1d7c43887bd068e0c34187874585c237a2286c7750b2a1c4436586c50e1a1c3c286918f231a11140f6819f033643dc011822d060e0c2c17082af058202f4197861d0b4a1ac42078c23185a45042c58fd48a1b165438886cf0d8a1c3c1dc82a321de0abc1e083030b2505de8178d9f0a1a05dc209c423231905de08b902f1b3e14348c790cd1b3a0c4c388870f02ee366c87f89630606366415f82431a5e0b6406687a920560d1a0bbc70d0e2243348178d9f0a1a463422281771b3a045c195832f1b3236ac02a8313081e104c38d89471b4e1d148058da28a1b05dc05c90cd1b3a40bc6cf8313022e1b3c36283a1054636641dc850d065e36ac481c71b2321164e2018b388a1b01546cd90ff048644f40c54177a05e367c86681170e221c344818d9902ee143422283c10b25240e6cf859521de258c481840307822ce2481c7110e1e240a4b1cd9f0e221c3c8c78903a2020c0a286c117219a165481787110e1a0a3c0bb8423088a0f0428645958e221c3c03b8073060e240a2c9c1ef03e6088c6bd8da7074a308c2c58c2c8a1b01548668d9d205e367c18981170a1a251c61191930f3e21bc3dd83470182035405f8da30b2a402c6d5871b1b4d1436817840f1b3d05de2c98d9522ea40bc8bb8d99219a36746cf8117231a0f1c4b180c1019a03540638231047234bc6d18d4b02ee01cc2864963a31a0e84189840312c5464e02a919292c701544b183470f7e217c3d1919383160a545bf8d9a8b2745d481791771b3201548668d9d1b3e0c4c08b81dd084a03444b08c6b214a164c8c8d1191b4d45d6817917722ea07bc6ca51779b3e1b3c36283b9231945d60eb8d9900aa43346ce902f1b3e0c4c08b86cf0d8a1094068896118d6463485283b90b2607f46d3502fa19a045c8b9809922ee36748ba8d9900aa0c448c88419083a1f541d080bb03e217f43468d9505361a4c068902ea323433408b91771b3a45d42118d99062201548b990eb218e075c0ff8d951b4e03448198da100e2138485251758766439403991730e221c3c87782af0605433608b919122e645d48665191a19a1b3c3628775056a0ee48c2918d06b6463e2078b2aa31b103c2018bfaa30b0b1c709514f8852419e83387d6a19b0b1c6d450a989d613c426943dfa0ea0e3a1bec70d0e1e0b4628a86b485630d3c3498688855b1b942c68720822f0ab48b982e3216a045c15887d710ee1f14875914f218e43340eb81f703fe36546bd8d9b21fe369c16890a91a5e058450e8a57077a164c50490d922f10ab608b837d05621f5c43b87e5055a37e415d8dc908520f7a156c11706fa367c3ba8d8705c644e46f482d105621f5c43b87c505ca0b9c6ab917f1ae203bc156917986ea0e3a08bc37d05621f5c43b87c505c60e841bc9179230a44e46f482d1022e37648c3c2af056a37241728df8822f0e848c282e3227237a403787751b0e045c17282e91bf2355c1628d3b230e075c0fc81ed1c2236d486c918b89c246268198e0aa30f036c3ba8d8700ea067c87b80251b6a076c86c84d9017e12fc194916f9c16138c70a513980ea44e208bc07505c637241c782bf057634ec6fc81171aae0b9c6f4824905bd045e06691810eea361c8bf8d7101de057470e916f022d46168b9917d83ee10828bcc37907420df415887d710ee1f141718d9f216a45cc20c84211b3607ec0f88d7b1b2a453c1e684332152367469782e502c20e3c504437d881e0df289cc2df05ba008c05c908886fb0ac43eb887710c2100c1be4fff847a0b7a1bec37d07820f2420d8c8a86fb2fec1eb841b18850ac6158837d07d20de41ba840322f22e8c1de8bfa86fb0df420784032272365c1728d9d07bf1b2c38782c70bea0f7c5fd8c3504c6)))) (q (q (ReplayFast.packedGroup 6 0xa6614c85fd0d21417e0d2807c8c3337dc17a8dd2880b05840eb80cb05af0c5c0064247848e1c44101800b03a20b4e028816103ae0b4c8d2877b10de1d543c088490f4a058406581d7017602e4028800d00b60c4418b831f000a00c48738299237a17f43488df685a70584065800b03ae02e40068311062e36748de8d9a848f002c0d08161019604cc0eb80511b3201b407a91a50f021dfc424885f0ede1e2c0ca910500da075c36786c50af637840ff83b91bb2104c1ff84b30151002e0eb80bb017202cc0fb81f903da002c82f824705a637646f08daf23c2375489c82e105c6008c013819d097e06846ed8071080605848ef91b3042a45dc3cb91b1109235ac3b1917f00fa3542169c0bb017246ac20282d723ba0b4a16bc06f00e24572169d1ab048e417c0f681f703ae01441698de91b62032c0b0861901521db416b885f0006445a30cd1ab017602e419091991bed0b5e82f81ed235636c40b080cb1b7d0b4e82f81ed03ee1dd40eb80b300a21864169917502c236d43b08d67063200b407e80a9033a1da40d0886f0eba01f417390cc85a71864123905f03ee075c02882d30006460409d831922190b4e30c824720be075c059805105a6067407682d68c3307b402b80cb0bfe030c30c8db285a707b402b82d323a207dc16990d903ae472e028909ea1b30c641878df885a707dc0eb80bb0172014416986191b7e02a486bc3190636466470a4dbf80a2435a3b0cd4d22fe359a30cc189022e07b405d80b90196033c6dc8d4d098636fc6db42d38342062408b81d700a2030c30c82d3213d1866061824720be07dc0eb80bb00a201f48d387610ebe125442f88710efe1dac0a180a90a860c6418d8e150c321242202d1ab048e417c0f681f903ee075c0288e111b7a37cc065806f0632101405487690eda21bc42f87910efe472c21282b51c0510160fc8404848f417c00581ed03f207dc0eb82471bc238446de91ab1be601bc18c82af1b9e4364202c40523c740cc70f4405817602e427191991c65091e82f800b03da07dc0eb80bb017202cc0288247236637646d7816122c6477c8f08dd522720b841718023004e067425f81a11bb601c420288710ebe01f46a891bd1bae109418990a4880b1dac3c980a9080a08528f0c00b23be458c82f81ed1b5e05840fb8dd92366075c028806f0632427a8efc02d005e35448bf8d6a848f02ec05c824723bb13948cc9094a39b0c846fb50cd856a36ca6dfc64910263702341c425069d091e1238dbf055e1a0a6dfc1f7048e46248d590d300de417c0f681d70632436415c8dbe848f46ac82f8189022e07b40fb81d700e2091c3248de91b620c8415790d91b89091e1d090cd048e1864155c2af1ba5091e05d80b905561a441238dd2a19b01c48d5905f03da07dc0eb80bb017243348ccc6190d21433670a8dc11bee0c6486c505f8eea07e46c781f71b0e002c6c0905f1b22027605d80b90c1a1a42005c1ed03f207dc3ba81d70172014404e800b1afa361c6c780cb063a211c86691cd01521db442f87a316ff02e4059818b052a2dfc6c150cd8eea07dc0058d87063a07b46be80cb013a1b3c362828f07720144388870d088a361421289332199002e0f68057001646648e8c0cb0bfe36ca8ccc09d03da07e43ba81d700a2474418e800d22ea05846b38dbd22fe353403591db0f4e20948cc51db817202cc0c5829523a72dfc6d8400d80a2444441287a7052a003400282d6801702740f681f903ae02e4059805123a20c748e9800b1b7a058488888250f4e062c14a91d996fe37ca888c0510eb61e0c88851d3a3a20c7404e81ed03ae02e402880cb018635348bf91bd1ace36c40ae80ef0316426409d400ba3a20c7404e81d7017602e402891d310921dbc3d282950536002c2fe80a90d22475e2729094a3a7474404e91d723a647622c7c58f053547660f680bb01721c6c6e091d50d19475e3cb878123a202743ba81f70d9e1b1414783b903da02ec05c84030e362fcc8e583690d1a37028e8c09d03ee07b40fc81d7016601448c08db51c22032c0b0805b0eaa1d64437885f0ef61e5409d814301da16348e851d59b7e1a7c6e051d38f2e1e040eb80b300a2058409d814301da16248e8c19d0342085a8e5c1d7016601440b0813b042a03b48e5409d813a07dc3ba840f1b0d43363ba81ed1afa07dc6c3842503f2363c42381d7017202a43b4886f0f760d3c34990cca39f362c4098d92a1af435c3b451cd80de01ac6c191c9a37a3522423c4e1108d02760f681f7017202cc02883a5230236d4065816100b61d543ab886f10e21da43af91c9013a0c4418b8df91bd244e48de82e105c6355c011807d239706840ce51c983ee07b46da80cb03f238440eb80512066382c03884e10151471e6fc83a51b09438600980a921c21cda873cdc71bce01dc87351c5a38636aa17ac24905e9470e1f08df68feb217c3fa51c184920c1a8dfc0fb076946f603982f705b946ee34f868ca37344c405451b78ed602a28dac3290d5d46ce06580c31b5e460c6a851b181e203bc6cc87751b0146be6f391ad87c237e28d5c07706550bd603b82f505bd45d60ae917490cb36ec43251a9831e294a8d3c051018601f402e90fd0ec1469607a813aa34707dc8d0c327083940ae81580a8a33f03f40ea519d82d605946b1519b880610a28ccc7710152) (ReplayFast.packedGroup 6 0x370c1d18311062e0c7c3e191c687471d1403681d7017601441d18e0d019e137405487690ed61db4437887110be1d543fe87a3052e17f48198e0b0af612dc2238007074f123424a805e8747370c1d383a30e8a03d40998051089e0a5c3d388252066382c2708426889f02ec36286cd0bfa384c25385550921109e03681d700a21dc43a180a9019a441421380130fce1134227885990e621643614dc38e8a075c0288dc3052a1e9c4128783234a05947074dc3817602e40598311062e0c7c6fc87c39bd238543e182dc9a9f018401580bb0172431c20c83a106860c4418b831f1b6636c46e090b50f870d7c346434380a204cc0eb8057068513f670890c71b791036036831d017202cc02883e1031e37cc17082dd237a08f41718d5d052a030c016807d227a1e9a202c3a5063a04cc0eb805100ae07cc1a1c865234a1e0442487a523b5091e6d381f31b29018601580b91b5e431c6ec8403005636bc0f98de122c602e409990c71bb21b3c36283b90016366403681d7017602cc02880611bca1a3434982471baa0b8416e802705c612fc6ed857b05320d8c6eb80cd06260d3214cc40f17e5091e0158daf0172431c6ec800b07c23662030c02b1b5e07cc6f080b9218e017638d8dd88057017403090d100c2091c02e802b03fe37848b183431a9e002c6cc81610196075c05d80b900a246948bb877b0f02069443788491aa21e443b791bd043602a46ea85b5063637744098de480c30174123802b017602e404c86910c16378a015c1610196014414c840d080a1e543cb885f10921d643bf87a30ede1f0402d816103ae0144001813d0a86058406580bb0172014403084950056439c18b87410bfa1242015c02d000a000401580cb03ae02ec05c805106221f0c1a780a9052e0684349866d0d1a432a202c29903fe058406581d700a2086c10a81a1080a1dec3c0886f10921d543dd876f0f4a016c0158001000a00b401987c31c0616d427e47c383ae02ec05680b901660c441a3834f01520a5c17186930cda024c3468d6089fb35546fd84cb1bfd10160eb80cb02c2085410d829903fe002c0288dc300da03d40d28405027a1efc3e1858d10be20947018d5d0eb21dc4188805b00c202a401984fd2322385a6e1cda70b663692206c29902c2032c00581d7017202cc02882d30eaa1d64437885f0ef61e543df821b042a10146ce8311068e0b8c17282dd1b3510160d081ff03ae03d40d181a5027a16347018d5d1aee0c441a382e3212d0a66868829885a7014482f405d848e0584065800b03ae01441698405219a10346cf8df901ea46948bb877b03420694437910d1aae1d5402e82fd00623722206c1d705a610140b080cb063a0032202c2d30016091c0b080cb017236646ec80f5080a45dc6e18d5085a7002c1238161019602e41698d991bb210146a8840d1b8706840d18d6b212e370c87ec3e11ba9370e1718051237a0be46eb8dc3062600c41a3805b0ec743f43df440d880a35440058d99048e058406581d7017202cc10a8797081a0f844248dd50f820b748de82e3068e375a202c00b1b3201b412381610196075c05c80b3034a08543cb83e1109237543b182dd05c600b403e42d38406002c0b080cb03ae02ec02887110e1a0e946cf874500da03d416981a1080a0854222879510be1cec3ac877f027a150c8aa805d00261254223848aa2ab00c415d8dc885a7002c1d28d9f00da1d14065813303ae02b40598051221a45547069165005600b401880331aae3724704809305fa0b8c26291c71c160c4426d90a4848f058406581330016075c0288423048e0e8420c82d3074a367c0368405221a1d148aa8e0d22ca00b401880331aae372470482fd098a471c705831109b60ede1db8060a2cb002c6cf80f5040604cc10081610196075c028870d00ba1d54437877b027a150c2e585a0a2ab44340058d9f01ea01b410181330402058406581d7017602cc028910500ba1d5443787330ef6004c09e84470a8612fc2d08e0b0b524552882c02d006644146ab51558016367c03680cb03ae014402e87550eb221bc42f87330f2a004c10b844922ca38223a2c0b9016608f41218744a21b12548aa8e0d221a382424d8e0ea2ab1274707510d8016367c07a806d02c2032c0eb8051221a04f43bd886f0eba459426591551aad45960d284cb1aad443605d8543222d101600583a108320e946cf80f502c2032c0eb80bb00a2068488682170f2a217c3ac877f080a04f424a85431c1e126c704911788a2122a886c7110406002c0e883a108320e946cf80f5026608040b081d700a216a42d08543027a1dec4378755080a383c2dc8e0d093644162658e08880b0584065805100c10b4e2118247074210642048dd8848f0584065800b03ae014412382991b3201b48d2877b0f0221bc42487550ede0b4c05484051b86417e018805a880b032c05680b300a2016c015802d1aa20bf40498dd705f2459216bc02d20bd0b4e8b18de103fe100c6ec429982c2032c00581d7219a0b4c6ce82991b2e0bd416b8d9a85330584065800b03ae02ec05c8051047e0034888831f104a36ac3d3829885a7075c86682d302c2032c02891a50ef621bc3aa84051aaa00b402d50cd82c2032c188800c880b01440b081d7234a1e0442487a50ef621bc3aa80cb017602e4202800d00b60c7c00280310c32)) (q (ReplayFast.packedGroup 6 0x1d143e18dd1232e13f26e8c0cd019e36cc3518db88f8702e4059823d04861f0a3a2c0cb00da00247f080bb0172017434885fd0d1a075c0288745047e13f426e8dd100c21a8c7134745819601b40048fe1017602e402e868d0d26075c02887451ba240b40548425212b42841a74dd1817602e434880b309c237442128e17047a090c170915ca05b002c02e902d1b3a01846d4502d817602e402e86910e8a37463058e048e8b01846e882f507c237d2004cfe1017602e402e86910bfa0d0c0f781fb005600240eb80510b2a36d43a28e1100da032c8c584fc9fc302ec05c805d0d1a0d0c0fd80b31fc20c7418883171bd210146fc4fe1817602e402e868d068607ec0598dd906320c4c6ea8dd7080b0d7c16e405d868607ec02e82d785ae0c7c1908dd885af379418e8e1480bb10141a181ef03f600ac00581d7017202cc028805d1b56370470a8e33212a01b4054876910de1d5416b8df705c209246e982d302da38ba423c36908890b5e00583e11b550176202834303f600ac005805d1bc238446d382d721190e8e27191e285af002c6d3806d03ae02ec05c80b300a20b84013823d049212fc6e78e1f0062138c423405d880a0d0c0fd82d707463f8402e902d03f61c6c3a2502d89ca075c028806d01521da443787bb03f613f438d80b9016637a46fc82dd05c6455a7f0c34303f6002c38d8d9e87471c34388834303f607bc16b844509ca002c0eb806f074636646cf8d951b3a090c212902c85af1394202800b05ae045c6cc8fe1206645a27f0c00b03ae02ec05c80b300a20b848de8027047a352c035802d108f02a41d3c4fd0ed217f44378755074d0b5e1a181ef03f60b5c38d8db485af139420281d700a201b405483a30ed221bc3ae834303f61c6c03680b9016637a416e91bd05c60b5c6ab43a389ca10140eb805100da02a43b588710ffa1e241a181ef03f640cc03684e503ae103438d8e0b0af619241d1440d87c236d2202c34303de07ec00580b9019603340618d951b6a36cc6a691bd07c236c21a1c02b0012002c0eb80b9016601446bd8d811b1e01b41a18847080a360c1708027081a364c18f8fe109fa033406191c91b093f8605d86c50d9a17f45bfc55509251036004800b1af600ac6c780b3017602e42028d831b020b74423834300da075c02886910d1a17f420684fd06220d7c6c244fda1720a5a202c0090056363c4238d810686002c6bd806d03ae02ec05c8051062e10146c986910d1a17f414b87a7104a1dc4054840d819a033c6c286a31b1510160048d81062e00ac6c78847001635ec03681d7017201448198d890af6192438d8d87218e35f406580a90ed621c43c487fd074712f400781a70329018605d80b9237500ae00481fd03fe361c0f98d7d005610946c282c71b2100ae00481fd1b020d0c0058d7b00da07fc6c3831d03e635f406586cf0d8a0ee40eb80bb0172014401582970bfa0e8c3488d851b2640cc6c484e301521da4437875d00c10e8e1a1800b1af601b46be80cb1b0e075c02887110e1a0ce4222918d1c2e364c33b902c868702e4059823d04860b846c1402b80a200240fe81ff1b0e002c6bd8d8103e635f4065802b00da0c7436786c50772075c05d80b90e221c343d3879f104a21bc3b887bb0686471c222834f231a1a4c7f0868d1b250d0e0fe8009001635ec0ff8d870f4e20943b2806180c20f846c14061801607f46bd806d03e635f406580b901660b748de82e305ae3522015c06d063a075c05d80b901662dfc3d3879f104a21bc3b887bb01520f846c182e105ba009c17184bf068e36246c284e309b6473a004c6cf0d8a04cc0158061074600241fd83a5077213f41a18405074a0fec099800b0402103407a83a5063a02ec05c80b300a20f8484b829b052a17f411e869105c2432e38d8df6a12f075c3d388250f0605142c685910532088c60e4dfb89c64652206c3fb00160804701843f081a0a621a1c02b00c20e8c00483a509fa0c7402880cd1a9e0d0c2028dfb1c6510161d2840509f937ee036831d1bf642361f08df29bf7075c05d80b901660b8416e802705c612fc85284e31c3d0d0e028831d074a03346a784fd00da002c0eb80b901660d0c38d908d238a370e17182dc9a9f02ec05c86910d1a17f43498dfb053513f618e800b017602e4059824723261e7c43787bb0e3636ac346869309fa3674066834e89fb02ec05c868d00161a7c6d440098016353c6cf802b1b6a01843a281330172109c27e83a300a2370c00490971c2a432c8e380cd1c2d432e05d80b90d1a02cc8198e0b0af631ac1af82dd16660b546f450978016367c03687450266075c272902d230a471a82fc6491bd140b618f8051019a02a43b4876d10de217c3dd87a3069e0a5c34986630bfa4562004c00b1b3e01b43a281d7015a02e40598051043e10fc8e380cd0622385c70a84e5214a0b8c16e8de900120b946ab911f1b91385e18880bb01721a4434685fd0d260a5c6fdd02d069d353e05c802b0746018400580bb218e36546a78dfb06220c5c18f8db31b62370485a83630d1937ee05d80b9016601442198db3019a113c6e086910d1a17f4349834f0f7e217c3d182970e82474a3e1c2e11b61113e3308098874700ac00580b90806109c1d18d9f218e3652213c1f303fe36d21d1c0b9026600ac20184fd0846018405d80b31a9e) (q (ReplayFast.packedGroup 6 0x20ac6c5519180a200aa8c3d1191b2544f60f1806d22791036028840ca2ef0144003805e9c031a4430686b88c3313ac27c8e28856740cc0f18dcf00124594159861909be138c6e491191c3601dc1958e2720161cf41d28db7219a37f419187388c330acc19081e31b9e01b4004805101521db442f877f0c3246ac88c84f51b06169c07a8543027a05946f8461985660c8403681e300a202a43b6885f0efe373c0048ddf0aea446427a86191b11377e0048051223213d46c085a701ea150c09e81651bbd050e02891c71c0236140b281428e731c3427a85a5017e03a407285ca88270c8403681e30012375488c84f50c32360a159cdcf22ca0fec00486cf0d8a37dc71180770656379439c84db0966446471483b91b26402c20980f5074a37040c782b28e7337dc03b832b1bca0fec16b81e300da002488c84f51b2618662d380f5074a150c39c42d38eda217c3d1876910de1d546fb8077065637941fd82d70012014430c8323047e0b4c170829502b2008c1d083a5029e364a8b2c4f922ca46ac19991758d2218346fa5165801213e40f190d122aa44648a48dd51be2360c8acc16522af0e94006515586260c746eb51498e1a1c3c197868d0d22182c2c986b8a1a313e42d385430b4a078c036870d06720ca434686a32232172c07280bf00ee37b46ea90d11b060c7426d913d81ea0e9439c511f864646f2856d0ad012d441603c9104a21b114c06d84d6a20b139c07480be9c2b027c70a5101805a020287fc71b1c450e9e028807706560b846ed8027047a092418f8dcb015200c41d34dcfa06615bc2ba8e1e8017014419582e11bc2092418e800b1b9d432e06680c31aa9164e388870f00ee0b7417080bf0492164a6e2c693069d258e17283b28b270374185442780ee0cbc170802709e612fa206c691005717f427e400b815200c42c94009817202ec005802b019a030c06780091b3a352c6d184c31026109a004c40d03e207cc6e2800907c23842004cdc5017202ec004919912c640cc20681f303e207bc36286cd07c2361c70a8e0b0c9215548a48e0e9b8b02e405d8009233210340f981f12356432a4b1c40d03e600248d5896303e20f846e250cb9bd2432c6f950e78e36387a86bcdf31aa637bc2bd84c31bd943466f386a31bdd103601580cd019600246d990ad0056032c00491ab081a36c2861c3e11b0d42e625b915ca05b40cc7058fe18c9212ea713cd9309c63622702d0d7235637a48cc809c9b9345742718df68eb302743ac4dc59c2240cc2bd8e0a92c745742bd8df28eb337a418d8e148e8b02ec05680b30e1e024c00d8049097e133a2c9c76910de1d5402f44bd80a2058409e402b80120ad40154427801246ac0058361822e45a46d542ab8c9212f204ec3192399017607a813c805700ac70282b9001100ae00480bb0172466400491ab012e0184015800b00a201748e280510016002401580972356018402e82ab013a192438d91e303e64652155c11707c202766d881f30e3637ca02ed1ab21fe075c2138d9f1c2a37a4708918b01521dac43887fd06c24622015c009017602e4015868d012e0174212910080bb00ac00480bb01721a3404b870d0e22080c222805d013a46ac030800b0b2647140058009235643fc0eb80510555164e0058009235643fc0eb80511c2a0aae33890a4813b00248d5809d1bd20b944b1409d868202ec05c868d001246ac005809d231a47141529158813b02ec05c868d001246ac3328df705ca0aaa02ec70d0e22080c00480bb017200ac3468097088a46ac005805d013a31b464482d51bee366c6f4871b0326063c2078df303fa360c159c16122ed02768d58425230e37a202ec009235602ec05c802b0d1a025c030870d0e22080c222800b03ae014402e90ff069a322433d91c51c2901762128e1500ba138c8c4405d801600248d590ff03ae01443a4402b840600248d587110e1a1c3c015805d012e1ac42228061013a0acc181409d8d26002c00491ab21fe075c028874502c205b43ac8df10b260b9404e47599c2207f46c347458d2600248d587590e89164e21283e10b260d3433d8daa8eb30144018805b0eb2217c3df834b0d060b946f44745801246ac00587451b92365c1f08dc48e8b0acc00443438ed202a204ec009013a07f41578dce813b05841578d7e80bb002405d80b9233100ae00480bb01724774349800b001246ac87f81d700a21c34387802b012e1ac403091ab05660172015c00b001246ac87f81d700a200ac03082af00b9018686c83131bd1017605487490ed221bc3dd86831bd20b946e4402b8012027400591ab21fe075c02890c3084600ac1879095015100ae00491ab1be9002600581d7017602e4028802b068607ec0f7805d0d1a1a4c7f080091b3236bc6ec8de122c601b406580a90ed221bc3dd80610d06375a030c00900ba01846f140099fc202ec05c805d0d2217f41a181ef0056002c059805100121d146d38dbd00da032c81690b91c06109470b823d0486389a85cc0bb01721a343518e25214340cc26d8e1ea05b075c054876d10be1e8c05c80b309fa1d048ec4e2785c237ca3a2cfe1017602e402e86910bfa0d0c0f7800b03ae02cc02887451b2a032c8bd8dd105c2009c11e84bf09fa01c46d04dd1a1fe366c12184fc8e8b3f8405d80b900ba1a442fe868d068607bc0eb805100da) (ReplayFast.packedGroup 6 0x1c3c35a8e2520660b5c05e80b700da01448598e151c161a5468087490c920b8c16e8de8a16712ec27a80bd016e42cc17082dd047a0b8c861916ea1a31c6c6f050c380da0144054876d10be1e8c8528409052942ce25d8e27a11a1c6c8e14e25801612ec03680511bf2381c8d781e3064201dc19580a91bae1db442f877f1c4a050e71380090b4e154c2a181429c4b002c27a8e26897713ec25d800b09ee474a25dc4fb001612ec27b8e008977002427b84bb1bd7078c0f083a321c6361a25dd0a109ee002c04b806d001201446f58dd9206645241888e0b1bd202a4121876b232221c434487fd0d261d2416a84ba9bd70f84005870d09f61c3c85986b921420c4c27b90b91c4a182c24a8499091a11446f550b980124522859c3e109ee1a24346832f0c1637d2850c00b001213dc8a491aea0bf1a5467e502d9bf23f867038e278e36380a700c70d0e1e3802712c06d00a202a43b6885f0f461da443787bb0eaa37546f491e900be17f40028689052a1a4c1fe834e9b9f382c3248d0099fb340433a8cfc856713d46e782b31c0b1c6c8464dcf89ee13a47144dbb8b961692409c54300a2154c6c18df101ea059409e473980e601e4269458fa05a38521d1c1e303ca3842005c2b5001243cc005402b8b1e02a2005c00b005638341d184d9081a383a1d1c00b00563834036800900a20e8c70891cd09d6076420685a705ae150c054876d2232217c6c3877f23c10e8e005802b1c1a03a404b806d001201440f283a3081a0b5c70a80a90ed621c43fe90331c161ce405f83231fc11ce603b905f1321103619488128747002c01582b389d23832015c00b012e002436786c503c600ac26c83a30b4a0acc2d4903322320ee47138403081a1cf41d2867b1845103602b8e29232638bc805877b1b76370443791e4874710348eb83a31c65103626c83290d1a40cc3518e2509c2386a015c1e300da0024028802b05660b5c054876d10be1dfc6ef802b001613d40f1806d00a2002415982d701521da443787910b4a16a42d385430b0e015c89e882b201644646be88650806086a015c1e300da002c015840d05ae1ce41f08009074f1c6c7128df301d20e9a39cc1e300da01448ee80a8881b0024194868d0d46479c6ee8def063a090c206402b801613dc2748e250e3638a2005c00b0056137c26d8739212500ae015800b00da002402884f50b4e1ce42a182d723b100ae00580090056137c26d82b3212500ae0f1800b09f601b400480510e1a00ac2d385a50a860acc16b80a90eda217c3bf91931bbe446489e90c30b96104c07283a780ee0c8c05f42b3a0660f84868402b89ea002e04b806d00a2002c16982b31c2237640f290331c160e9c16b80a90ed21dac43788710eaa1ff425b8447002245dc24a802a874f0ca46e7868c85a7137485042b38016381416b916f206601b40f1805101521dac43887fd012e0b4c24e83a70566439c71742b38ed621c43fe809700da0aca1d3c49500da078c0288447002200ae015848c85a742cc1f090330ed621c43fe81e3012e01b416990b9064612dc1d34e0586521a3434890330d3e17f47028de303c6025c0368051063a02a43b588710ffa12dc71051e980a202a43b4886f0eaa017c00284fc9c0b38146f151e780ee0b741b2c365017d381600881e300da014418e84fc8017025c0368051016e02f426c800b1c22079481984f71c160b5c70a80a90ed21dac43788710eba1ff425b80071c0a3f867f08de89c0b447c16e8e051aad439e15590e6856713ec38784b705664572005c05109ee136403681e305ae02a48ee800b093a1c6c71551dd87c20b4a8b7cde10e363792005d0330ed621c43fe90b322de1c6c0f184d9017a02dc04b806d001545be3b588710ffa136404b806d096e424a005c00b1c3e0aac6f950b38ed221bc3aa91769c0b0b8c0404dcf8d3e384a227cd57223e37a2159d11f09a5025e0048dcf0566025c06580cd019e473487991ba812f002422790b3012d113e702916f23ba113a8f2c7910435478607a84bca3bb45bc8e2c00921e545be70286610566479c707d03322dd381615980971c2a0ede19a800921d5025e6e782b3238a00242d385a5012e16a42a180571c1a383c8e69119201636ec0ec8d8701ea12f43bd886f0f22063c10b4097a38a0acc1db91991c2a137c70280971bf20c548ee4e05a38a373c00485a5076e13ec386832523c20acc8e283b72332385426f8e0523b90ede27d8dcf0012471415983b71c2a137c8f391e50131479e16b91dca3cb169438691e18872172a8eecdcf001247142d38543056601b402891d9a232361c70780f503c205948e8c0a9220e04f21dbc4fb238a373c386870f0e720edc18691d0876f373c15991c50e7213ec8e983b72066136c70551d38e1a1c3c19a91d18d1a465c34843b79b9e0024159806d00a244646c38e0f03c2059424e83b68e7313ec004870f065240cc39c91cf80e6134a8e6ce0d201636d28e4c079097d140e4018502a38b13d46e742b39b9e0acc06580cd0186033c8dd83e1236546f619280bea37736cc8058dfea36746c48058db1223e35328d8cd5b223e37ba8d2cdf7223e3582700c3331c011fce3ab88710fe61192700ce010d190ace1f082b2a3330ccc8cc51978c161ae28cac3290e71464e00484f50b4e150c028918701ea04f40b28e2e9057))))) (q (q (q (ReplayFast.packedGroup 6 0xb743fec35d017d103606580c308190b4e38882d28f4b001c1b04143856a050a2c7c007022e00246d18dab220a45a20a1c0070b1e1e9404b80bd016e08ec00482d70ffa1dd40cf802301da03f41709033028613a41d347fd89d2368a3d2c0bd016e001c08b800909d618642788da31c36067c324802305c237ba2c7c2b5000e13d404b823b05ae033c05e80b70012163c3ba819f004603b407e82e12066050e26c8007022e01440a1806f01521db442f877f0eb219246ed8d89089e35ca3acc0511b2635e42278de48287136405e80b700a2015c0a18dd51b0601c41d280a9220e450a2c7c0cf09b202f405b8007022e01446d5903322d2368417a911f05ba01c46cb8d4b05c602a40189131010112f60f38d931b1212ee3248d82889f0e94895440d9b8243dc6b043578b1a3322158c31d1ba908ee194800700121c4411d8d9f00ea20040cf80fd09ee0ac211dc34f0652001c004871109ee08ec6d182d380ea20040cf80fd05630d5c05f423b869e1c3c81991cf069e0e9c27b903306521a3434f82b1063201bc003800900a2465405f809705a60394054876910de200c710869f0d260d3c1d38661047638c42da91d4874f001c00480cb0186033c6dc8d5b21ee368a1d1c02f00b7057402d435781b603940ea434f89da1032052c0070012367c6f4807501490ac6194800909ee1a44346860b23ce37d20a1c007001236846f680a5a246067a04bc1e703d6363c3ba8da6800f001c06580cd012e02946d98099066a431a052d1c5012f001c06780cd019602941a782b10012025c00380cd0186033c0528143019603041d18d571c2a01cc2618e0b0c9213a405f835106ae0d545b08d0118d610b43f687ef10aa3f7a1d1c3e10563001c06680cf014a032c158834fa37640b2158c0070186113c00380c30196033c8d980a5234a00241d38007019a030c06784e9028737fc70683e12361029600380cf019a002405284ed081a46b40a140a5800e033c06180cd018200246ff8d5b065201cc005c4f7017d001e005800701320edc003c2b107c2001c707800709b246641d182b1000e029405384d90976002402880570b1e462c6ec8e110b4e473480585530a86361c43280f5097a1dec3c0886f10921d543d2805b0e8200cc2fe834e8c1b0a642c9d1190771163e1f082b087470ac425d83e11c190a6620182988563001c005809700121c4436786c50e1a0ac48eb82b30746104c2718dc900ee0cac8f1900b088a37ec81991190772382c253c4250531104e388870d1c2a38cc80584451b8238bc212816d05320f1c51343a3800e12ec71484e32066386a159d11d1c0d0ac6003800b00120aac6f4915d096213848b28df2855713648a441439bfe379c1978592800f002c0038099076e001e0a184bb0016025c03680510746001c8d5806101521dac43887fd05560ac41f0858e85630aac25d83a300da01440a1800b000e46ac03080a90eda217c3bf8de91bde0acc1588df5094e184424842b19bee204c70242ab8976001c19982ab07c2383427686910c1a384a155c333235637bc2769174800f12ec1d1809700da014415882d701521dac3b6887110be1ff43d1800707c238346ec8e152066382c3a082ab0bfa11241a7d00d1c11001e25d83a300da014415882d701521dac43887fd012e001c7068dd92066382c1a7900d1c12112425b434f81521dac43887fd0bfa33ec27e400789760e8c036805105620b5c054876d10be1dfc0038de51bbe4342003c4bb074601b402882b105ae02a43b4886f0f76050c005809719fa104c3ac85fd000e19ac1a7400780da0144054876910de1d548498007201a017c70c849b1c5d104e1588df70826381267ec70d0e1e37bc35a8e290eb217f43358cfc8eb301dc054876910de1eec27e823d08060b7c17183468d3b0b7c1718748856312ec1d1800b00da13dc3ac90d91b8a0f846ec824323221a2434e8e1283170144054876d10be1e8c3b4886f0f76062c8c884090561371625d83a300da0144005875921b202a43b4886f0f7613dc0a18ddd1c1a090c8c88689080637123acc4f7001600243ac91491bd11d663ac84bb074613dc0a1800b062642e48ae8dd51b9e1a746fa4dcf80da0144054876b10e21ff427b80970d1233ec8c843a383c607648e683a28eb3050c25d8ddd1bde383418e8077065e0b8416e81e3047a0b8c86141438016050c04c83b7028712ec0058dff00da01446fc81e32142381c19080a90eda217c3bf814323560f846f3414389d237e470381e30286375a25dc00b09f612ec26c84df09b60b4c84991d32066382c1f091648977002c25d809909f6002c386870f09761ad404b806d0012014471290b31bd646ac3ac8dcf03c602a43b6885f0efe3ffc38d908d07c2204c2d34fff897637ac8d5809709f6002c386870f0d6a38948e18dce9bd742cc0048deb09760b5c71284fb00161c3438786b5012e01b402890e31c2a37646e7869520be01dc2fe874909fa0b8c7ff50e389760b5c036805101521da443787bb1c4a438c34a834f88060d3a871c4bb05ae01b402880a90ed221bc3aa9093000e017c24e8e2e800f01b402880a90ed621c43fe8097000e12da859ce2509f6002c386870f09761ad404b90b32356438c6e7ce151bd21a548198dcea1c746ac25d84f51c4d42ce27a83a3012e12ec27d800b0e1a) (ReplayFast.packedGroup 6 0x133a0a0c70d0b92379c6d88df31bde10942bd85b518c9025e27c8dba80af015c05980b903ae025c6cf8da11b3201c402a831d02820d846d582f5223e0b742718d971a960b8c01b8081018a1c6c12341419b320c7402a8da100e2075c05d80b901660d3c3488da30bfa136c0a1911f05c2352c11e8140828736841a78da309b602e405d86910bfa36640038d2f03ae02b405986cf0d961b340f480c901a6352c6ca803f028607bc0c541e9863a01546e84097812e46120c5c21d038a019c15e810d090209640144143817602e4346834f0315050606484fc812f025c0a182d700ae02e405986cb0d8a08ec0f9814105ea447c1708027056207a403680071a6a351c6988d331a52015427180370593031489a42b18282447c04d423b8d8a050c02b80b901661b2c713911f05c2009c04d80a503d30b2430e900883170d7c3a2414380ae02ec05c868d016610140a0c2c5013b001c1f08d3680af001c004805700ee0c8c88f870f013a134c07484eb017d027604e82c5014b001c6a3871b1a85027602b911f0e1e0d3c269409b8e1e134a040d1b9010101861aa80be80af015c00382c500c234ba04bc007058a34f2030c00707c234ea02dc0071a62034c69f4057800e0b1469b400d801a0c6418b8dd8801b0ac46f440099a760b2470940078012001c0068098805f21243bc400d876e001a004d1c5000f00348c48007001a16546cf80750012067c07e8d7102ba02940a19181022e01c40178dd9235637a403086491c2a015c8e581e903b638446da84f92016380202bc4d9233100be0388007001a16546cf80750012067c07e8d7102ba20040d080a50286460470e875710e21d7c01781db1b6a43dc03f8d56805f02940068df9000e16546cf80750012067c07e8d7102ba050c70e875510de1dec3b4831100e203b402880a9027a136427085430b4e3842006d033000e045c006805b23561e943ba84bd001a016c8d587a500ea00240cf80fd014a050c3ba8007022e02740288057212636246b98ded005e05740378dbf0cf602a202bc00d00b646ac3d280750012067c07e80a502861dd400381170136027402880570e221c340388141012e02a427084e30966136c6bc8e331c52057480584451b82061c2128a26812f001c08b91ab028201443b4886f0eaa025c32483a31ad9025e3b4886f0eaa01441d18d7880b70034052800700121c3c16b818b0eea016c0f381dd012e35f480590f709a5016e052800d05ae062c03a8009033e03f40a1877505a6003416b80a50316001c08b823b00b60acc27084e30966136c2098e2880b744e403880750012067c07e80ed02861dd402880a90ed21db4437885f0eaa1dfc3ac8325081a477c6c0805b1ad51036038805101521db442f87a30ed221bc3dd875d05c6001c08b834b0cc613f414d8005047e0e940408d7f05f23522192c0511b0a35bc2278dd6847701d4004819f01fa03b43ba885510c9062e00380091b561e946ce8da11b3201c4271818b03ce025c88c8d7a8317033403b8007022e0144054876d10be1e8c0c58d7b074a00ac14a8663047a1a720c5c0070012240a0a0c4bb1b25026e6fe8de70c92381a006c4f7233213dc05280070012062c03a87751002067c0d080fd064a0cbc006809b03ce07ac0ee80971b0a358c6c18d7d005e43dc8058d8d1a9220ac8ce82e7093a469a006c0a509ee062c03a8775001220040a1819f01fa0c9419780ed22aa014411d85a70a8600346ea8d811ad6376c037815d027a1dec3c0886f10921d543b781410151003627b800904761694052818b00ea067c012870d0e1e0034344848d0a36190435c400d89ee002411d85a70a8602940c580750eea20040a1819f01fa0c9419780ed22aa01442fe800d0e8201bc12187a7232220943ad8783028236241d3c3a50289050636786c50772029400381170e221c3426d84b302820a6480584448477029427b818b00ea1dd400488010286067c07e8325065e4554028823b1baa477c6c08d6b1bc201bc0ae9163213d08ee05284f7031601d43ba80091002050c0cf80fd064a0cbc0129155001a10341d3823a881b1b143668b7e874f090c03780510bfa46443a084e10f4e363c6bb8825074a0574888432580121c3438786910d1a02fc8cb8711064900366b6800d1b05062e8aa8007001236746d08d99019a062c2d385531af636940f391588317001c00491491b36090c0388d9d019a025c6d3917b03150c9607380dd03a90b4e6ed823b9b1235cc006c3a502ba00320a1c0090196033488d90ca80c343640308de682830e9c6ee8d8b1aea057470e40a5800e045c11d81411c2a02943249188814b050405283231bd1050611d80090e1e050c0a091ab064a0b4c2c787a509f601e425f910d23790506819823b05ae050c00381170012014440980750eea20040cf82d3034203b407e8323081a169c2a1886519f619246ed8d891ae60e94017815d02821dec4378773023133ee3ba8ded1b06079c42a486580a2364c6fb8de503ce0e948608758881b0c8c0038097081a215438d91e290ab01d4004819f01fa03b43ba8007022e014403884e30c9237546b68d8302ba0e9409d878110921dbc05480cb018636c487b8d52881b001c04b80750012067c07e80ed0eea01446fb8e330eb201bc8eb878110921dbc20680a8902700243d280770646)) (q (ReplayFast.packedGroup 6 0x26c0c280df046208e489685a902f9026e8ad8dfc812f01b40f1805722aa000c00580a520161c3438786b5012e026c271814108061b2c362814705961874050910882fb019c24a8506812f1c34387900b0d6a45540f1806d0d961b14211809709c605040a382cb0c3a02841e0840f187a19d48a04147800e34d48558d3f00aa02a434a90948283001c89040978846402c0f980071a8e381c6f28e2901be0afc26d80d51ba6025c0a08d6105c60b948978df7045a05f42d240a58006026c05282cb0e3638c204dc0071a8e0b2c71a40979ba6031c17581408017000c02b915503c601b438886cf0d8a1c34222800b016602e404b8ddb1bfa388c6db8055084a034487f8e1f03fa0ee48c683e10cf619946f68dc30699025e0058057012e07f404d41419bca0154852409b8d9e1b141dc870d0e221114100409780ae000c0a08fe080171c343888057088a000c8aa81e300da001c0058d3d1bb637f47118db700aa1094068809721fe387c04d81470b4a172c0eb879710921dbc3e080a90ce21a0a0a3c4d90431026e6fe8db701a201b43888d5903a201740d280bd1582169433d85a9205d002e386871100ae1114001800b013605040a381e9000e454a100c575053107a68aa81e300da001c386842501a207a46f28d350e7a13d42d285cb03ae1e5c424876f0152014c88c8d8083d3034421281e300da1c3402a81e909c602a43b4886f0f22080410c85a503ae172a10cc05500ee02f416e82e3214908060f1806d01a201542718425000e08042d38543048d080603b8007017a13ac16e82e3220507a602a80d1084a078c03680070e1a351c0be85a50b4e150c2e581d70f2a217c3bf918701ea0e9a0ebc5a901ae00fc10d8159047505f602a8077017a186416e82e32139051e2c391550e22074402e80bd0b4a169c2d48543028e36bc6e08dfb1a9a031c158414783c601b421280d1028e35440d288c103ad051e0f1806d00aa075c0d28d6109c644f43fc8d488283015c0018141014a45448b780d7007e1c3438884450d9e1b1421281470aea129c63583b90cca19d40be8c6d18d218a4033414781a201548aa81e300da38cc8eb857b0152129c3b683a110be1e8c15f8295047e374a0a0c70d0e2211140e881411b821c6c6de4141884a050438d8d5d034a15d455c41419c6635842bd81a51571026e8aa81e31bae36cc1598e0700aa1c6c701809b09ea169c2a18141223236148e380f5216e05120a0c077047a08fc16f82f91b8d04fe02a829681373554062805d017a169c2a1821c80bb01dc388870f21d20b72005c05700060cdc04d809d001601cc06b84f5017d002e02b870d0e2211148d781d107c245546ea8db11aa6015421281a503d215fc55c400380161c3c02b800300ee0cbc170805d047a009c8aa86cf0d8a1c3436680bb03de07cc348868d077217f409f862b0d721554802413f83e607bc0038d351a8634b402a8403052e03d41d2909680171c3c3888057000601dc19782dd05c20924185805d01b2002a02ec003065e01dc170823d05ba0b8c02b915503c601b402e8ddb1bfa36dc02a842501a2429470b82aa80bb1c3402b870f000601dc19782dd05c208f4013801905c645540a080ad01761a4434685fd0d26051c0fe813f040218ac35c84a9200a019c2a181591bc6078c02a82970f4e1e7c412886f0f061eec1a4842500ba35f2100c0071a6a34c42ff8055084a385a09fc5fd047a009c00c915503c6001c386870f1a72375c6c291c70c56015407a829d0d721e9c2549005104a019c2a1878302b204fa0a3c0ad0e1a1c442228027003245540f1806d0e1e080414d82190c561ae42549005028e019a10cc0071a86138410c429b804e001c386870f1a72380c315857b0d720a640a6900482831c3c3888077065e0b74170824906160b8c8aa81e300da001c155814109f202fc06b82191a7105063868711088a45540f1806d0282086406b800a8433001c69a8d310bfe015421290a48283001c3868d391b66380c06b857b017e13b42e48dff0b6a100c6324003812e000c05d80b90d22015c36786c5028207bc1dc83e103e607bc2fe91551baa37cc6c1805501ea0e9420190970535050602b8003013607f41f091551bce37546d88d8300aa109406883a51a9d026e1f0870d0e22015c222809b0281000e001809787c237b2001c057012e08641f080e7201645540f180071a6e379c6ea8df300aa13842bd81851366001c69b8185201637cc073806d1aa6031c05487690ed61dbc437887110921d743c48823000608cc2d4859b1be2150c2a28d8302a200948024003818e01b40d08195057e000c892807c843343f402b809700aa026c1f08218856344f488c8d7c848f44f488c8d2c8477143c033421da27a44646c2421989da16942d4870d0e2211148aa8de71b62109406882190d9e1b14306421983c601b436786c5031e08643cb88490ede02a42598593231907a60f1806d1bce354c6d881a5018e10940ebc21915822ae43cb84b32055062e3b780a881371c343888057088a027404d83e1007e01ec071870d0e22111427d86cf0d8a379c6d890d7094e0ee40be898c81371c440e883e11bce354c6d88df3034a10942bd8ab8812f027404d80968287136c39a409b813600fc06f870f030a050c033409780ae1c443868445012e0f840a04143894a) (q (ReplayFast.packedGroup 6 0xdbc32b86a10e311ab687890de82eb05d411846a78d5a1a9c38c476d8b9e17aa3b0c6570e3116160ff876084db090416c858504d91dae29690708ed303ec0ab4765a1461e4a3b0c33520291d7e27a848a801300240ca475d86ea0f8a3acc4e909151d5e1c787c70fce10a2354c5b9042d1a9635486a50e311d5605780ad083910de21b87188e8f0d0c86f4745842e154e2a987948e870464017c02f06551d0622884928e7f0934146430589d2124a0ebc50f03ad07ee0fd90ce86030c1438b83008e7b0c3c8a582d88e770cd420e47378392024a002c07d000a0b622a9c5530231115e283842a88ab115c22a86d68e6b1f3c3e245858b0a1eb203fc757214601fa17ac16105e91cce0f290da810301ac04044fd80aa13f2015c05500551b0e370916c8d3b407c2aa468383b64332314c06b2201186618b913e80bf014402f429580aa0a5216cc06f05b10656036819480fb01ac03e414580a6051209ec053027912de03884b680ff01ac03f408380d6020a306c8670f0917fe43388368b2b219c407459390ce1f4a2c7c8671059162643987b2864b217c192458590be1e6a2a9c85f0eed0d264378348868721bc1a142f990de0be2295c86f0ff5141e3f787ec89d71fbc3f044d98fde1f3225fc7ef0f7112f641388188977214c42044b590a620e2259c853105d0e8e43b83a2894f21dc41d44a590ee20ca227c7e31009104e3f187f6881b20943ce434d90920d32202c84910450d3e438834e863321c418c43b790e21e621d3c85d0d850e8e42b86c286c320742c2434f903e16121a6c8090a550d26403852a80271d1c009432b8e7e004a192c73b00250c6639b801285f31ccc00942f581ea014c87c42e1a2e643aa16fc07720810b76392904885b701dc17042d780ee0b6a169c07705b90af603b82de812701cc049419980ea06620cec07503390ace0bc91be85631bbc82542ab88b2407214ec0071a850a6e0038d408533001c69f4297800e34e2123c0071a6d08f60038d328477001c694421d800e34ba10dc0071a75086632d8718842b07bc0ba90ce84030bc43e581e990a61eda0ebc72b0d71067e22087190cb60f34146418587de0c0a0bec72f2051050e1f981418cbe0c0a09dc1070a7502a639380a58de21c2a050c72f07de1472042c65f099d016e0f985a6806f1ebc3c640358b1a2d3a006c511099d00264378786800700240018775000e003469e8e0b1bfa362415b82bf22aa014c6ed8dcb074a08fc14a87a7104a1d9401a81ed21ee20046ac81a100d6031c175803700f900d60018009001a001c69e82b71bb60afc6e5823f1c1645543ba8d8900a60e9414a879f10de1eec6fe8189022e36dc0688425068e0b5417191391bd900360c481170eea01d438886cf0d8a1c3c01a82b705960afc1dc814100b607b487b818510020c2c0d081b922720e7c0068d91010a44940508423045a251c03881e7014a429426c84e1096616946f083a5164502960638d5e81431b14386870b07b90216006814100e2375c6b78d551b8e379c8e3803905d208fc14a87a7104a1d94042405b9c261c3438884450eea050436786c5077200d40388189022e455414c84b3096a04ec0f3819f017202b40508db31b5e36b41d287c323b61e9c41287710e8602a4063876101de016a050c1e722aa1dd40a080a122fe050c0688425015242943b482e310de44e48978791034205f2050c0a100ba02942129125214902966aa8dc71bce0ba4052419f8eea05048aa813b00ea067c07680fd03ae36bc6d68d67074a08fc01c8295002643743d341d780ea067c07e88010342079c8aa87750282050c0688425015242943b482e310de44e43c8817d842a056c6b482e51ad9050e0a08dd71ade371c8e3823f216e05f209dc7751afa36146bf81dd01a2109485282e305ca44e46c1403580e2062408b877500ea001c38886cf0d8a1c3469d8d391a5a00d4189805303ce11142ff8d310276109489c832b05c60ee485284b3094d00d603881ed100206e40d090f70eea001c69c8d2d225234a4695831300a6079c01a81d700fa1d7c438876b028602a469f84e12016350a0ebc00705c60b9c89c8d36827701c43ba80071a7217fc6968d3100a6079c21281d71a5603bc0ad81e903f2350c27080a90ed21db4437885f0f221dfc10d813b027a0e842c4829883d3001c3ba8d2d00a601c440081a1042a1e543cb885f10921dfc3b7813d0152150c26c84e10b4e350a0ebc0071a6e34e4388870f22fe03f4694830721120b9c59981f90ada350a0bec0ef02b604ea004c2b50011016e01c80128013000c00481ed100206e4366853a8013001c0048003058a016a0a3c6cd001614e20a0c05300aa360202dc189022e1dd403a80071a6a34f46988d2d00aa0c7403881dd074a016c6a384e30c9234dc89c82f5223e0b8c6998d29018a029601b808080b701c402a800706520d3c69f805b09b602a43b6885f0f46029414e823d04860b8469b40a58652001c2fe868b0d3e3512001c0070006029415b8d2e814b000c00380a507c2000c8d590d2814b0adc69d40a181a203146aa409b800e351204bc0771fed000e00180071a5e015e1658da88017010c80340038006001c7ea400380da015c00381e322aa000c00580a503e6402c04b8d3d1bb637f47118e1b00aa137c06a869501521da443787bb1006) (ReplayFast.packedGroup 6 0x22fe4a78edf1db20e941578eda917b3a447758f351e6e0e941758f31055e3cb2442c07300ee01d445f88bd06f222144c883e91d223cd43ed82eb136f0db48bc488580f201dc465840f11b20b542ba8f90835f0f541e6898b035e22144c8c2d511b12216442801d002a04c403b89911daa3b240b18ee09323221403b89911de2057c7ab499182b605a478341af803a0f5400a83cd0262262c0398075136e0b544c88d3b035e3a14746815b115d26461ea83cd003a005409889b705aa26420d7c2e705d206bc79482bb1e4934ee03980751cfe0b9c1748ed305763b3a69cc40f1fd934de03980771d5206a476e4d3585d20b9475a4d3390c61f1c8bc4d3180e601d417482e51d2534be03c80730a2a134a696c5d10bd126de03b89b71a5a06940d48ed49a5b26dc03980771d02068c7504d2b816a02cc03c8421000526464c888d899fb08b40e84cfb9eea3bf41d28f72929f253c67d84351d9533ee7628e7d034a3b1a4a7cec907c23b12470c6ed10b522d645a894f11c2063c4ca494f87e2257c11689a70afe265245ac07300ea22d447083f1129e33f44848cfb00e601dc03a8d2913820b5474882eb1e6934a6039807700ea3a3c79682e71e5d253e1e68931129e0de412d91790f8a05ec1f489b512120b544e04cfd87e201cc03b8075060233ee21f81d0916b33ec67e81a100e6007400a807700ea0f541e688b5026224c408a8e7f1d9e0ba47684cfd834201cc00e801500ee01d41ea82bb079a22d40988931022a39fc76982e71da133ee484807300ee33ec48483ef00e601dc15d865f060d33ee1ad830093670fcc4d949b58cbe0fbc039807713692dfe32c8306937312ec3ee49b780e601dc03a8e911e4e06bc7684991831e26424dac35b060d26ce13c8308931702cc00e81571316204a4cdc6e1133526a6822887a93370eac381875110d9263629084d2931700740598179029d1cd6370837907221cd41d5497b80e601d411381d092e3143c2e5495f80e601d40e8494788ea1de212ac25504ae1b5a3b8c4510ee1251611f8268924b1b8c38f490381ca07cc05f487590ea218247fc5ed11a73fcc38048c18ba217aa3cbc7970c9922a634c887f8e9a21a243bc7c11fc921ce2e785d7186921c624e84991e2501fe03f805e90df114429c486780760462432c077065a02fa42fc6d50a75217602991d090af177c37b86d6905b0c3c12082e505b107d60fa810302ad206e27a84908f6f13bc3db48178d761c723fdc36d0fd11fde16a86651f311e8e20790828f3f02440ea479b8b9e17a23c4c6650e3d18f631e88d30b02262a31ec63d0f12210c3cd47898f1212f441690708c7b1fec4d487890fee26e4038806f0f3e18f44db89b50ff2174441f88430b1e12f42f3845f105a14e23cfc79f13361fdc4dc8727131601b403880a50e1625ec36286f30a4a164438c89450afa413c3d147fb8f3e266c3fb89b90e4e1e244c5806d00e218dc052870b12f61b1437985250b2225142be8817103612ec27587fb0f461c6242ac53910931b442f948398e4a1d8240ac5cd0ca11ede22c848c8f131fdc4dc87890e4e266c3cfc57f13151e263cf878911fd1e7e3cf88150a391e2642487b7135201ac0378539105a205c0f488390f120bc240ac849215d1ede3fb89b910aa1eda3cfc8490f3e26a442987f713721ede31c870a8f3f21243db810f0a7220b440a881b07360db42758925072a1e7c13188fe90ab2124429c6c70a71212623c89a908be26d42e887991083179c2c7883e90771c9438c48398fee0f4c4dc47b78f6e25c241bc4d9071d204610185c68f6f262c29d85230a5a20b44bd8815097a1b942c8859510fe20442a487210fee26e43db88a9026e0f244a247b78fee26e41e583d90f6e2512408c6e50fee26e42af88a9079625141ec895f08121c823fbc7f7102214ec41b852d12e215744bd48378fee20ce237854090232044431906a905f1afc2f3481190221fdc29d882d80da01c4291852d131625ec415c5910af9209e20183e68ff701c403786550ff5209639683690d61208e296853c903f1cac38c481d8e56146c2e5481986e610241d548138a5a14ea407c4790a8120262388540900f089c2e247f78fee262a402c4790bf1066607e81988ff71fec4db47f7821e1604469812d124a1fdc401c7db06da05da3fdc9b50ff3199432747f780da01bc1f4917107ce0dd44a28403124a0eec4af47ef8df205242aa47ed8e2e1c5435747e380ca12ba3f0c32d08391f4e39687188f9b04ac29f47c38bba176c014479f80da01bc1f9879e86cb0d4c1b247bb8f7617223e0d0ef08551eee1158221017d1ee6096839e8f470fc43d187b787fa257a3d9c34105dd1ebe0f487dc8f4f12fc17847a588f214e23d1c06d00de0f9a3cfc9250f3b0dd41f4479b8cb626d44d4879980e201bc3c647978f5220fa3c9c7a90e051e362e886508f13098c49243eb86f2103c1f54787865a45f23c2c07301b202fa3c1c717099d1e0686491c88eff1dfc73483211cd51dfe18a83131ce11dee32f84d48ecb02c4057868c80fb01f43b28216821304240cc4005a14644ec002473d85ca090439e4617812207422f1c6130c2e1b5a22ec5e30dad116e22e845b0dad10f6221843d0e311de6296853882eb07140ba477783e210723bac4f509251dc6251848c8edf05e409846a18652)))) (q (q (ReplayFast.packedGroup 6 0x1cac7054d838bae1b746c14e7f84a61d7273ec403083641343ae4e6b82ee41d420d4e6985b638d601391c89c6338646f7cdef10f538be82a871e8c4711c43114e2988122e4a713c0e70a4138963e490509c4713cc3464e218db61e9c41f4e1f8c72377a70ec83d1c37213434b4e198dc619ac38e4e1786da0e5265ec6650cea32f2707c6650cea2f92705c35f0d69382639585c89c0f1e74129917890eb21d438146538bae19d43294e0586b60c2a65dccbb197d380e28785c29c0318b430e4dff8c4a17d26fec6650ea537ee26c83909b0f361c7f24df989b241426fbc7f90cca37d625d887d0e3d37c623e82890bf137be3d4841a9bd719ac4924de986c6182a6f3c8630835379631a85f49bc71f647ee4de1880612e26efc27d0bf5377636d8ff49bb7082c51541878c6a17ea032c065030d0d761ae830a9bb3103c8b88dd7a31e1c7a6eac66b1a711e8e37387a280fb031403e42f581960bd26cdc6e31b351ffe22487fe9b5701546d54dd3844e171a4a2c031128920ae292882a9b7f07e46df462988124192061c0c30c51001e003901a900301b40389112833b06740128801017647240fb80029ba307e408548fb87e623ea468c06b00de235c45b857d11a1248616282cb0d65245e036806f0f39210e13182f08f4f1ea4380457d8f32098c3d38844897f15f44898657125a12fc32d865f1242238c49483410f321744487883f107a1ea42c7884d0bce199434b849720d60f5c497457d9ba2247448b871300da01c432d90710a1e248449485230b861e642c38843097a15f26e8c57f122d12fe035806f1ba224b432c865511c624a44908799108a12fc1774dd180e201bc49487f9108a12fc035806f05de197c4714dcf8d8e1c2a6e5c0fb10251cde06c873680ff030c03f4dc98d3621fc3824dc783fe16926e2c6f90dee123a65dc66b0cca32ea2a7c54f210d370e0fc81988193032426f80809b831b5c22a8d458bc200a2356c4510eb1182e39686b485bf182c6a2424f849e0b7a085c10b21110bd60f081610d5a0bd20bac1ef01b205d26dfc4f10b49040e08183b49b1b0fdc345c72b1b191a2634480bd0d1536f6335871f10f6164c2ff83a90d7e18126ddc3b70f4136e60248092895b010c2568066846708cc0be82309a631b742e78d310e0136de2e78d839b061c026dac10f102536ce3d0813e9b63076c068885c9b5f0d0421741c983921c626d6c10f0a8136ae0378243063136a6363853a9b4f1b4429f4da58e26135a6d1c87f0d2d36862fe86449b3f21a43824d9d85aa3f726cdc66b0c05366633584091249365e8af82969b2b090c27e4d9384c60e546c8c8bd0bd926ee18b89ba9b1f21d420d434b86961ef61db87bc9b1b196438c4d8b8dc2362688a905092c7258c1234d8790c61f1c8284d858dfe360e1d188609b0317642fa42c980da0b2218ec31d22ad35fe3e383949afb1b0435e85469af705847664d799a621c126bbc6db0e3935d60c088129ae7197c04884d69aa308fc6a84d71880641f26b7c2c70d6935b63e3838e9ad7173c2f3488991121c126b4c2630bd9359e3e481768eaf0dcc3ab4d63906e1e6a3b1c763069535861fd83b89abf1b8c6aec66b2075356e20490651aaf10a46aac50711011e7e1fb879e9aa30c4427e4d4f83c2078c82e4d4da0b610aa6a5c6d10daa096206bc03f01ae019a6a4c01b0042009c6a3cfe30a791ffe26d87f5896e11943fa87fe9a8b13dc2464d43816202bc34846b7864a1eb416c414583c203d40a246b38d661c4c35b4d4188fe012c2fc4d3f8f821c1269ec3f703a2075407e90889a7712c43254d378e5634d628a85ca9a63218c7f885e69a5f14b437c86d6860b0c142574d298ba2179a67ec6f90aa933ee67d84b30bd21aec35f870120ea0e4a67dc7cb10d20e4c35e87008c47176431149b586da163c417c82f0721210633285d11082192a4cfc38302420e7a4c8c0291fc614ec08f811b0461253e1fb865f01220c1a4a4c4090855213e2c7884e927f17442f48837906e20c249dc0c3005a020247dc07300ee1974143830891eb09e418046238c4617ca478cfe90e3d23a632a871891cb0da435c48b98cc21c7a449c2810be9222643187c702ed067e4c5819f136a23a447a8889035e15fc47d488991ea0f3447283d5111201d445c8893022a063c7628137102623c2486c6571a5d22fe2f488bd89661f2a45ac8630e0122be1f7807300ee0d8c5bf489f86e604541c84893803a00541ea83cd02612216039807503a506be1f8807300ea33f20cfc3d7116a34ac4c581af07e2257c116819f127e15fc49d419f87aa0f341f8895f087e10d4116888500e601dc0cf889f112622bc1758e87074a3a92457cf05074a3e02449c2b91125227e03980771f1a0bac75548939d620bac7c7419f87aa0f341f8895f087e10d4116888500ee067c67d82b91eed067e1718015003e0fc40cf895e910b01cc16a889307c234d4442489385aa34c4442c949125622bc4cf917920ea40020d7c3cd07aa0b8c695898b002a007c0d7843f086a10ec4428893113e34c40cf8d28913f007400a813100e6063c1f0889f1d060b9c7714893887610d421f801d002a04c4171807300ee007c45e890d112604547408edd05d6067c76c48bd803a0054098807300ee01d445e818f1a6e227c74082eb117d227e44f81151231) (q (ReplayFast.packedGroup 6 0x15ac1d351cf90f61c828e6c6e50dce306a8e5c4f10f01471e6aa871ea387102422b8e82a10b1bbc39390849e4f02c42d345178b0e3c9a284c5170a1202fa766d1c319a241643b58ecca38715742b091c2a38b29742b08cd0a38732a48af8a5c9e2715642b38a469183098c78988c0a37f451446051bd8da246ee29790e29ac31bd436b8d458bbe3512006c65708de0032099c80b1fd214942c885490e4204cc6b051b98b222d42879c45f21e546d66f790fc9b3f1bd46e048758db621d2472cd9f0bd1144632b851111c91e4e156879310f546ce29f845f106f20dc46051b186823f7c2db842e84030dcc10051af8a5e14ea8d6c5590ace290a8d3c4690a7d4696138827f0051467632b84d6a33316243f34d9f8966367a758ceb122f923c647887049fe7035434a83150e9136163708d849fab1bfc478cff31a59212e478884a880b10243328fd48317062c202859aa32f102460e51958b2218a28c9c08d03a94576131915ca32306240e750bba2fa42ec3914817902e19328c5c6f105b9420e3bc90831025462622f8778a30f162c2c68ccc806b162c01a51858c524154798458f84c6163a100c263040146062c5858d148543e62c590f8a2ff190c3854df59bea45f62e8864ca1b3098c86c82f0a2f70dcc8bbc263127d45d61a08fdf22df456c214516d8afe2e728b4d06322cb1fec1c85163825a20ca8afc46f219117ae45e85eaa2bb0dcc6b1515b8e9a1faa8acc21313d5455e0838152a1cf19948754e21a1ce38828aac4b108be133a8a9c58d1c31012602481d2a2a31994741514b8dc632528a4c3410d31450e252884aa2831994373871ca27f19941a090eaa0ff43a443f907e9dd71954775513d8caa17ea797c6551e5d44ee3328696a26b18d414185fa8f2f1e5c380420184020e3a23ec65b0036023423e8ecea263175c33a864c9b7b1b9c6de512f86e61b841d4512b842a403a4c6c07300f202ac05b898c8b6b3f2c7b685b51fa144a628c84d2a24b177413985f8a247047c29f51218bae198c326511d8dc21b7c5c4511ba23627f42ad8ba8a23715942ab89fe909314e43898848a23316342c58bb8a223444450185611775444e15d8444a223159c2ac89fe83e307c40e7510d94b6156c6674a338ace15642b18a32a21302ac059823912bd441e88385610ad23242883ca370aba29127b0cf611f6616e47b24f618b6616c47b051059ec63ec42da8fb69d9f3b3c26a510381ba1482880c6df0dc2304a87fc6db20f143f63328d769b47368c835506f8dee0a942ec86250c391b0629186c120dd43e62c68c56a1ef195441d4d579aae1c7a879c5230a7143c6332886310c220f47f487f90ada35da875c8a9083543a63358696a1cf106c4308fe90ada40aa871c61d09ee122a311c65b0c45437e1728698a1bb164438e506fa0de14fa86dc52d0f49436670b87b4a1af34c45bc50d38dc619ac2c6903a9adb1b6c6b650cd8e0219ac6d147578682098c3ab4d6d88363fd443186bf1ad933ee1318cfb021e4334868c45f0a81433613188ff1ad21af441b50cb808a024a816d0cb0b0640b2865ccef0b022bca864c1250a812f565e5857f17a9431e595889f13e5430e2c18aaea18315642b18c969d8b162c76250b988120ab2712c1150412389285bccf90afe3432859c5910b163362857d0af19e6160457b50af8afe160c57650ab979215fc5e84a97a1562a5c2c08bc6a15715fc850c5831529427e614857f183d2aee633857f18e12ae655c857f157541762c88cd08b1f0db42c7839320ba17aa84ec539212f117c46950959fe61bfa710ce211e51424e0879050a11b31e42c18ac4a10f177413985f48c3f19542ec861f0be5420e22f810f1ffd41d637a86d69fff3ffc460505f8542178412c505d88be043c29f505b917e0e52827c4091fca21dc43085af1fd24192825c20f12914126027804b0a7d411633a8f2921762492472c72d11c937a632c8de88e971d2c38050418cc20ce435a502f88121d5a469c8d31a513e0619c8f80a05b15fc574502b8cea1b8c38e4d8586e63612814c58d0e393cb63898f2ca03f157480d8702a03b1294430501b90d212d430150158b9e1b747fa436b86d61ae2804c5151d0d401e2eb90018cea180a746c6611d1a1ad27ffc8bd07293fde8da86b89fc318d435c4fd59aae3a0a7ccc0b904613e3e13183df87be3f92305c3690c153e3628a85c89f03080c2174f778a2a1aba7bac6dd0e013dce11785c69e6b098c798c373071d3cbe12d8eea9e5b146c2e14f298bae19d43254f2784063822778c3731de13c9627287489e2722f41c94f0786be0c0a782c339060538962048e249dfb13ec2e14ef184b60e3a775c5d90c3e17d2273c4e709e61ad2771c35f0d713b86279869088af115c4404edf84fa0c0a1efc37307bd3b7626084e70a723b6e29791c89db3157451c4ed581624722769c20f04122972702c3ef1c093b460c78acc9d9f472427384d69bb7376c55e4ecd995215a452e4ecb8176107a764c20f13b53b162c68cc69d6b082443b47cd88f61f323c9c6db0f253ac641f858f1a513aa62b1855d19a921de20488769d4b008c01282db017a4722734c0b9017639a2750c1f708393a4e0c4879c9d1f1c9c38c45338a6600a2746c339085d3a1e39585c29d0b129c4254e838dce102438f4e81821e06240e94e0b8a2a) (ReplayFast.packedGroup 6 0x3cc296fc6bf071d4b7611685c68c0318042f352db847e0c4409f47c18dc21f0296cca0d04c629b292bd2570d5d4b5e37b83b887d30dd416a83e88f2f175c3318796a5ab12943e24de39bc61f9a782c3fd1fba10a41678f04a5a317449688700a5a70ce493552d190c6218446992cf88be49ba966c6250bb2424632d9090a59709f4964c65d0be9495e27c9256a58f0334187824100620b941a387bd04d11d1607781db0e894b16910845300051dbe29688130a7201343b747ef8a5a1fba961c6db11a54b0640992bf809a14e295ec40f06f20f8a95dc4f91cc54ae632d85faa56f145426752b5881e2fe2197c32f05b54ace2748490a29f3f741fe914ea50b35544a440e78b86039c2e3487f90fe1a6a731c3350d193926724816d2509392673181631c914ac607a813ca55f47f409852ad87e20742955c25106394aa60ce821c89431284356476f81f61dba0abc6e10dbe3002083c10702ad4a9e1bc83e4a54b05dc58c52a383fa0552748c06f00da3a426d9c3171b654a8601380250712115294fcaf113b2084c55f529d940616344ff529b9596162c56451058e4e172a354c0d30d510bf67b0910485ef0bf417b8258a533176431085f4a52f037c11c529582aa054c056801700cd4a4e2778459092537fe2ec8dfe875b014c02a83ac9b6736ac6d941858cb20612915d10b064a149c915417982f24a4607d81528ec703343b1805e809f013c14647938ab21e4a876c51b1d0d208636e86750e39166e2cd819521da2082427c697109e179a947c4b510f910560f58415251512ae1b4872d1dd618d435c86b10bf613b43488d4306660b341ea8043095542f66f590bd0f354a361309178a517035426e90a4a4d7174425984bb24d617a21d9c6650766111419c90ea9c3b387432549a98dce26a4832528983da1e12943cc030afe301293ed27d0fcd4a160b08f0087ff0ffc21452838dca26a41565281a0aa05da302cd55243d0a4e1498604a4ff1bf41ee527d8fb249ee1ba83e4a4f316b434b52778e5a1d8293ac69910ff21fc380527382b610aa938c375074549be3e383750d820e8a936c10f20ed40d61bc9034a4d745f412d82cf060549a632c872d06c61ac2933c25505b5498e0ad92628ef702443bd45118c82144285fc72f217d37c632f8df09c3f197470f48058cb620126e9c7271ba5490e32e9242a4cb40cc0014d4f83b2353a399c06d0e65498e0ed922aa4c30104033525f8c5e1c2a92ec3f30a39496e1f98718a4b30fdc28e4de58caa37923e0c7c10e0110b61a0842ca0f30dd408a9078a4af0ca44815165a2ca487a449c5d911253fde2c590649e6702e405d868c863b394c7a38f33063a3bb2451c47911453b862018d569147195439585151fee1abc30f8ee1099d17ce45186550c6a421c23c846b0be61b4429f811f00524956039807909a9494e0a586830aa9494615783b8a49f15fc658524d86ea100c3e451358dee0a94871446b8bb611aa451c65508fe44d244dc8a30ac6159c44d48a3914615a44b751e38db6478a925c3f1045a0752924c5870b8d491e0ff841ca48b22140929108a487177413a85f4a4831a1c16d523f83da4222907d0b3241e33ca91bc4f90d21001600291b686a70c24185835305b5073609282270b8e07346e8853a823b0fd40ea81d1023a48da717c4031c5e45e26cfc2d5104d0bb616a82ec848f14b46cf423b852e091c11d523d859e06241f3523b85ca10a26a4c46d1a9148e6172875ca46f01d401452358e2a0752722c0791c8948ce20183e4a46347b4155522f86460b4a916d1ed0915489e16a83e287670fec7f64247a16a0ecc17382469daf07440ea8075244603f4862804d0006391622980289af7489c76b8d7b1c8948ae077813ca4530d8c185522782ba39340b38ef682bb056c0ae8e58a44b485c58d4963a16a258a911c0270046422486a80bb2443472400147c98f920e3a793c0ad1e4d15e63ec88590af20f928f1c6e523c53e2e19a86908d0713d424641979eda39ec7d38f1f0d063e2a086c197039e07bc08648198dce206290fc403085536c607a8db0a43b0b548fc521b8dee484c36b521188064842883c451242928ce5199106a433041c36b521785aa2faa90ac381070600a2909c385070e00a2908c40f17fd483e2c68ccea41b100c390918f07cd482e4cf839f070200a2904c6f90a6a0e1c36b50738a4a164483952079fc600a408f853aa40b0244269520388061c7a900c40307c546068c08a510b2229128ffc59310f547f607f81010dad473636d91cca3f702c405d8238a3f345e42018e7ea3ef34cc20d51f5880637aa043c08703a137be6f78d76a077199481d51f389f6080c2e5505b84c6416a8e5d1cb09a547c643c8ff11a5147be8f78b3f0ad227a28f7c55d0ac2279a836c52320d947b637a861c9b2336441c751eb97f628b409b8c5ea3d30a9409951e788de143c83885410a5e479c38984d7099e071480c85c4a3cf172c2e181c5203213428f2c59121f9478616791e0a3c71b8c67351e18962194220fc0af015a107a8efcb7d04c62f9a8eec451091d476e2e8864a82671b9409950438b22410a8ecc5870c51475e204842891531994454906aa087149482151d588be34c28bfc72722fd474e3318602a3a318fc3854e1b9706098c5f6456b9fe2386a1d3c2630dce3cd48c2837309b2))) (q (ReplayFast.packedGroup 6 0x85e9b1935d1796282416f8e290e4e2fac3978ba317d216a44938929083621a4430886d0e9a3fa4283869b0d2e0cf41a28671078e2e4c31493650686062c3c889490b02085a9b2c1df12912f2e5048bb3078e38a43938beb0db6157437f88611fd21cbc5d18b930c5216445e5535d8a1e4d727c4cf890b823d529b1c2df17d238a43938beb0e5e2e8c20d886d0a0e4d8c34a919aa6c71c9c5f5872f26c22e8a866c2df1c521c9c5f5872f17462fa486692ff17c619ac9b0c4031fd9433616f8e290e4e2fac3978ba317d22c5c1a0841b21d621b4330866b0a0e2f8c8eb90cca6bb38a43978ba30e4e2fac16f8be926ba2c5c9afc34108362614436535d88de35cc9aa4ddf88e218ec6ef525f8412487a714ce2917464b749aa50cda0de2e4a714ce2917d6204477ec6db269e1c02714ce290dde497a714cefd17c643347148beaa19b0b7c5f486e3219938a616f8be90cd61b8c42583c91c514d6e33586e310954d663f79357902614b4895853885bf0b7c8045355953616045e54fe784123f9c9a7d0ef243d3e362979319234d24ae3958f8c85bf145416f872b26aa172c4958bc085bf1cac32b93570d5e4d3c5f5906b10c63fc431a862b17ba2f8c2e785e708be4adc27882dea6af19849a78beb0b0e37ba9aac72b0cae172c9a78beb0b3a14b429c841b17d6080c2c3886110da3fa42838d7720fa19841fd86b5258a0ce421e842f174524ae395892b0cae495c9a78beb0aba19045d942df8cae1cac49582df24ae172a1b2c4790c3d0b7e32b892b05be1cac02d85ca85bf1cac2968813239614e42e5846921ea0b7c1b253538c7e02a29a8c5cf0c054d3e32b872b125614549a6c5cb0c7e495a76fc65d07de0d6c76f4f758dba34c422f8f7510c649bc4304d6384c6358a276c4ed1a4a19d469344ed8cca19ac691413d89da04f2180c32f06014d2e2e78e1926934a3c6cd456b8cca15ac694484b90961a5a427c66b109d495e92b86b8a28f01bc8a3534788be11e46948afca257170c89585c6a0eb176483a40e581ca08e29a2c28f206d4d0e1e28b2e87270dd41c94db3848636ca9a0c66b21d520b61bc8858806f0e3491980f10eba48cc01b882ca5bf2c841e48b588bd3098c7f887c725be17a299ec40320d621d443685af26794cfe2b3906aa67b141c90f4d339a6641aa99dc40305590d661ac872d0eb509461288388a67305840b18e3e8d5305a43544e398e4a38e26c8c3751b214cde278845288b7116c2454f99815e3e6299ad1f122814cce332917c846f02ac0598236a6630b548904533820214ca997c64d13720f8a987c7c3050e4c3a905c3f3050e482a996d21524421b5a995c40317e14ca636280a086cb1cac28a85cb0b861ad40f98364a64f195c40f532587fa08243e053238a5a14bc89a50559e624154741532188f614fa98fc2091a7d4c761fb81ce82df1c140b7874f10d54c6e1af865922df145435c515ba2de1a62229c453239110b61a0842d22b61a6298cc025003604c298bc50f09ad3ea67e786951f514c568c38cf0a62711bc26b52bb968615fc5a0409fa576027a427c5cf109d365618b8d94a623198c34b5173a2e61072987c65d0bf11ee61fa87b8a61b03443a4454587561514832530ba57a45c416c8037806e0652984c45f09621dea983c40f06f204dc2b0899aa60b0b5495e4285850a04bc1cf53038e264c0626784d501ba024a902c65f24094bfe32e827d1bfd4bde26e81eb06851f4e1f887d2a2cf03448b35219881e4bda3adc3f108891036206875aa2cf0c54893509988a20b7a30dc0e92131185630a861b0dad426619491668d47006c033413d8d461482008c1052431003e0078011027a426409f500588b2401276dc4f11db536560378d94a38f200c93d42df89460b7a0ccc53b20ae066280ec65906be471a303cf75203a181a97ec40319014bee201840f17ed4ad620192b4a5f3100c2078b1c9d8f103c5fa46078b9e181a0b5c16502d605b4763488387f21c620a6c14d19f90016034831b0c92138c4418004a5ef100c50752f5971a2c941318c28a5e7066c21552f181c6498203ec1a500f9470e10491c2a50b05dc5d6514b8dca452a8b2c2130be94136296907496ff089c40e49b384c648724c2c50723350a3600a801f051a397c5bf48938cb6224a48fc65b22c924667f2904d1fb9233e0398077136504760398021002a007c4c28919023a232c2bf88ce923324642bf890d123d233e48688ce930b160c2c0890d1309490603980752559459623c92549cbf005400f8e5e96ff0fdc5bf488587ea04b44424e65a50a18a272fc35f051938f638a91089c730d7c3584b7f80e601dc5bf45f586ea4592255c65509550bae32d85f485d30bac1748e3905ca38f2174c2e705d2397a20bc0b50166067c20b4e5d834a085a71dc3c1033d0bae71d8e5d05d6399200cc2a506be196431582cd078e035c18583010e2a1ae435880e3248200640334da788f2369c4024dfb9a52234c41886bd1bf54bbe36f9095a12a34a2454c6650db61bfc45492d310d1210626b84d308be12c44204ab99572160c2c08c64a5db41c4237852f1d9d4bae092879e84eb177413a8804a5d311e4973cd731dba1dea8e3c3f304f20c0a1bbc403238e487a089c37702260e42972c40324fb49f490f52e38962476a122c23f048a0e3a970c6e1222a) (q (ReplayFast.packedGroup 6 0x1a6c3e28fe90f9612cc6948c7f22822fda002c051000a1c546ba85ca80a709bc13d8028805b100c016400580a20fdc1f983ef05c61dbc3bc84c10e2a4d642de88131cba16a40c18004805b103c550400589961c44029811b0a5a150c2a8900d08a200b42f18d61014e01dc7b68f9b1f8e3b047e981a503b20314002402d82b20ebc03e8f8904aa00b203ec077005b00b475d83e11d5900b618680811c9a3bdc016807c81032f54885879517ba3d8c1f08f5680a7132c6e1811b0a5a05647768f2b1d36076c0628551201a114402983af0102007c1c483b1063902060ac871125563e22029c711014e3d32028c3f707e60fbc388871505c6039c72e88130ef204c498c8023003a03ec07f80fd00a23bb402984cb032e3a6c0d98f2a80a7014c72e852d0b86172c7a5859f0b3a3e644c88785083a240c06f8e9b1e8e3d04729831303ce00b43b580c91e9e178c246405190260fdc1f98e5d026203fc07d80e70e221c5417180ed032e014404080a78c124132040c5c30b3a1dc43bc405187de0fdc17183f301ce204c0768f990e2a397409880fb032e170c2ce859f0f0a10741868023263200744c880df120601b407f852d0b521c5c92b808105ea1e0402840818182150c3b28ec10102029c3bf814501861d9c22785050ce63f4a0a2cfb106263e92028cfa31cea3f247e2805109bd0206186814509b60202186c1e303c23c32040cf1b1cee3f340f084e301010bd638885e30d1d051673d808180da014401691270102442c78d8fb11f4a051420490a4832f402c91440ed9026397409880ff01f603b400e87790a5a150c38887150b8e172c2cf84c10016132c80685e30a120c3417a8ef71ed23964751805303c2065c49d42f580da06940ec8e891d7e3b0c71f933909c6032c42e42338b022e720cbc71109c63dbc2f1900c8103136c04040e787ee0fcc1f780e7151e1c440cb91b7153d065e38a902881cf204c38a80e70b3e0fdc1f7871107e608cc3aa82310b9610741988327016a106437c83a10b3a4c6429685391cba484c00581310dae03ec95b819684670fdc073859d0b0e1c5438883ef07e616a411985cb0a5a14e472e88130016043c09880fb02ee1f1426c87c71fd205ec43687e720d60bd456286f101524adc8fe42f5880618a47f9921f1cde0bd4786423387ee039c1f783f30b3a14b429c8e5d1026043c09880ff0a5a080c38887150aa21b5c95b80a506ea17d487f8ac481cf1c5438883f70e2e170c07385c7256208ca95bc6090ee14ac60f792298a5a403c29c51b78de202a43b7852d0ef2204c72e85552632128c09884f501fe4092814d07f205246b61019248a33f0364118510d834e10aa303c6dd0c0d3e167c286191f2d43561fe92a6806f100c01b50cd841e487a851cfe9124941fe9a7906a95e718e49654a9b811e04c2517ca9b18ea2bcc1048a6093bb298c517820f13b90ebe1d78418a0d34a046b8504384b637820c3c27d030d00de7f9919b243e076401b41a38346487a814c40310e93fce201927a865f1b4c36486cf0daa09548d5832f0c39151e29285910a8d0ab620782ac9fc3103c8324f898236049c0144bdd83b22f72494c213125138e631f8e389ee719547f0413d8dca40a2074c0e902793b5e3978f729d931cbc96e4ddf8cbe377a142c3f3050908ee872823a9d4f195c95b418586c606125f5c65917d53a463938e029cc701ac7484e5d8a5a4b02714c4f72066398c00143538cb20d4a70fc72523a1137e26f8ff29b931b7c80f4db78dba36da6aac7111dad3546372904282bf46b4886415d82be05725f5c3ef24512fa6647858d19391ab615586ad09a52f8e025906897bb031472e4bd583c24ac25e5c4a91783060c9784bb38b961c4c2674ba38e4e170a5c9c12b023e351258bc65b0a1e11c4267469b8d36322254dca9b0416084c5604a9b9d9228b2504c129102524a690f90ef267d19be19e866f0d31249e19c84fb0d35206e32c8ffc8f230ff40fe4769a0e21b1c16e45d588f2432227ec4791c3d05be09b816e876f467c86a4217826e085a124c249065d0dee0f482f285bf18c425742a78e8212ba10bc40f06f24a0a083c2a704b100ae5ea9355020e085c5f587270056161c16f8be906f62f04054862f076d0dee27e85d5042e2fac1bd86bf8c5e40f21bdc54306f517562a1821717d600ac377881a89fb041c10b8beb0e4e00ac2c382df17d242141dbcbe30b9613ec6af4107842e2fac16f8be9044e28241db86f30de21bbc5c986891782041c5f1837b026e19ac3218f2288170dc442c43b78056085c5f587270e16161c16f8be90c5e18e45f1934b17b90dee40d802a83fb0de4470413b8dca100c8cd8d550e41041e10b8beb005607f408383cb02a203ec09d4107820e1da429d4343821e464210bc02b0b0e085c6c742698bb2201210bc4031746103c1e08b92810719ac7f6402b9c521c9c5f586db0e5e2e8c16f8be9124e24a49b1935d176643345ee82170ad2106c83f8dc910c621a4430886d06720d0419e83451fe21d343e785070d2e19c41a191b7076e00ac041903709fa35442ea8ff481071afc1bd8ff50bce118c134402b8e4e2fac20d886d0a0e0d0c5f18b93054a2c5c5d9872717d615a43978ba30e2a1c4c4938929236e00ac8518f8904122a6c041809106160b0475343438e5e2e8c103840b0855) (ReplayFast.packedGroup 6 0x395629d85311d7d39267248e551ea605947774e559c92395275fcebf03a5426684492aca11715fc6245053976e27f42b08ba8a05332e451c8561192540362348028924f249c6b9500b9e62414412d810f1f013ff622f86c11b093fae2838f809fa7329c51a8561191d3a1616a866322423a148a44d4d87fa084c6a681fc9f9f09547a04f818f3e3e045264fcd91e200aa7d8cfb1176d3d061fb8f409ee332e465b8c4d180e3dc45d74fc98da24c8a7e2c6d508b53ec61318b4c83e307dc0f841cd839a049411385410996172a1b3cca90afe327a030c36700c13ebe2c18ad49acf082408a8d669f4b10a41678339129d3e8e12d8f4a9f3719848ed4f738cc24b8a7b8c3fd0dc20dd483b86c30e961f0408781890682080c98e8b448247048c3cf4f6f84b638127b5c3c9163d3da611391048e6f195c7fc41878a2a195c80485cb2396036439b818700364062761c4fb1d853d762c18c9c9e9f15fc6544f4b86b629327a3ccfb16813d0e113879e9e83197c04883089e571d3496986989d8712c43c14ec18122074a71cc6591c71156e4269148864b156c1924ebfa47e07521a9c0910f3e074c1a98023247d3aee07d8150802300440a84eb78bae474a756c72f208d05be2b0816e9d47148c29d4e9784b60f7a73bc5871d9138fe71f839e9c8304b4720485f825a217c3dc4e7590be0e7a6d4cda92079394e33191489c831ee471fc6d50a7d380e32e8ffc9bc309e43dc4dc387fa48ec7ee4db9825a15026d8c3f7060535d636e8d749b5b0d7c5264d758cc649d25eec66122912f560878da6978f0ce4526c3f70122197c18549919eaa0e9477b493b8b0e363a481c65924b5021e114808680930134024485d89da3efa424c37906ea2e3231bc63708ea212438546678cc2415227fc66709fe1a5a41ac6c721151e5e7df8faf0c923e5a3cacae30b222b623c5d1ab06051a3e88c868f178d16e67b885b91f9d1e0603580711d2d1dfe576859115c106967ae8eb7034a3d0a3b8c65f262d1dbe2e581f30b85027e04f80028ecf41c4701852f0ee91b4e3808863107a49d4172864c8d931b743cb469b8d36314a35bc5690aba293228fc51f0d691a6e6618e7d176909b601c826c8a4302b405d85208d1f16445dd46719fca3fac74146118c223dac2d885b48c2316cc2da455b8a8628cc658855b1481154639585150d72134c06d81868a4f1b542978531234a1ee222bc4571bd50c965198a4f1936159466c41e783f213c484480252391065636486d30c39061e2698db9099d0536048865f1d9d028e12d9178806f0fdc0c38afd03ce0fcc54f837511ba237c1f78ac5000a2b8438a871705c600dc1af85150d721ad4315866116021ba42e79351106a3fc43e387d910b20e3c29285270a521b0412f8267064a117c201878b0f5a34a493d875d032a028c16c403787ee061c57e88dd11be0fbc56283f3153e001457082e3160e154412f82670dca100c0a681770c22117c338887911023fc43ec8507268e179c7f9875d233600dc2e98193061e1ada338c6e50f122c120a6c4030f8a1f1c7f4817b0fce1c7c39087890eba487c8cd86730ce2077c0a646119b5a05da304c531026115461fb83ef158a0fcc54f80050aa22b822dec531153515468bc87c51fd21b942018de10e4215bc576418788f20fdc1f98a9f000a2b8438b92ff04fa061c58088051b4e2c1c37485cd021e2c140bb92d523a510763d286d110090ec60c4927c83cf0fdc857400587ee00140f390af07ee1c5438883f30762107226dc58117991076052841d09b514162c08bc888a7160c501441d87961bc43bc841d2542114a26dc8130ef2107498c845389461a0a20ec6f10a5a1072227c57f14010ec60f3800507ee0ec48574253a0a2094c86a441d8ede15521f0c3fd0f5643521d8c7150c5e0292186c52d0a720c343f743af8afe2b2219bc58119d9079e0f383751b6a1b6c83b433195960c762c08c9c861b114434143018a5a204c119c86f1f11079e00283f707e62a5a0a6c0d1228d03162c089d4810313cc22940059b6a0012028c7150b86172c2c3814c800b020402883fd06f200140f3854307ee0fcc11980c507221f143e38fe90f9e05ec3f38fdd254e245c37385f5240618a440c919b09ca0c6c0b18db08467020402887150dc20ff43e08701040621842e38fe90b0e35c20ecc27d06be44f435892431ee6132c180408180a20fcc04083f703ce08cc2c381d91b6a41a417acab30b02309a119c7150b8e080c6da85f503b1079e04080a90e2a1de49ab859d0c5e1dc20eccb8b0b022a320a6c2031cc905162cf814c81db058c72040e78e2a13a48294081878e0202064c42b21de106a040c051000a0fdc1f983c9010103165e78581153d020637c87110e2a14b472e88130ef2043c09880fb241215542c3859d256e020483480c30bea080c0b681630b96002c72840c394b603062c089de81030204053c9c90b022802040c4030102363c54f4081880608242c08bcf0c0a41f2028c0810e2a1c441f783f307ee0144409810f1cd62b142c08c6e81030fcc1f783f700fb08cc54740518ef2117c409810f1cba14b437880a921321dbc25184510aaa1a0c2c3859f056218843088609014e47f41b883af02620f2c0c083890b96007c12a84fb0a120cdc19c805107222e145d28ba1266a00aa028c7cb0e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a16949800c9a77198469d528384aa0c0a92dc58315b9417682e8ceca18343046565209812e09628e7d121005114f6020853ca36f001418445df8da2177c29d8f07825e3c1a119d191046614ea8c8c52f1fc63e2423d8540a2df178436885df1f1214ea890d2bf0a752046408842a9eef1cac32b8f768e6b1cac39a50ff8b0a24aa834c581198941062c08a509fd731c42c18abc9f6313a422d4fa38b2235c27c7d17324413d763688b930a753c1e09080289da32b6c2c08cc69a6b2af42c08c668ff745e43fd919a993b047c6a34c8f8f26316a5a0ce832082475a49dc339127526d6264877892770fec93a474582b61d123dbc27914991e8e8498812879f096c5e343af832e1b0c0cb83cf1a6a065c1d783cf996215fc65343af832e26d436140518a2a01420cbc3af1eba0ebc0cb85450f6e2d041e7840f0b021cb449d8ed726ae3f4a1d7c1970a8a1edc5a087a3075e2b2a3d1c40f0e5a24ec78347358cae45ba1e7c72d20d6218c3ec8f8f081e1e8c9538587031e3b4439a83cf146a4c1c64793570b0632727c7c72d0f46161c94d8f079dae273c9839357158d31261178d369683151460147b78a8a065c7b187b71682312455a8f070192083c64e91710fb2379a64ec18f19393c1e56580c90b66363a624d06b10ea218c43687d90a0e4a9c94d818f1892433464e4b419ec643fc39580c9040624ec2e347b795462fbc89087b71682487a3dbc7e51fd21edc6b84b41840634da2a2c54507e2065c0cf872d1f462d047c78f071f62415c36687609f63159c2bf8a349e0f1b6c6548379081e3fac5d683d51e0e3ec47ba87d110f2204c65583a90e3e2e4c315828f0cc247b27f5c12d079e204c7d84f8f980a3f5c2b3905914212d0683588611fd24a1c2078feb23223fdc8348735881e41ac43187d9175634cc7c7875d04b61cd45a05069881e41ac4308fe91fee218c36d8ca30ba241a44165191a0d61b6c4318cad0ba220b48348f07175941a6291812d0a7e117c84a4feb881e41ac4308fe919523fdc64f4fb1946e4c1c6484fa38a8a34d60cb8be98e5a29f61168d348e6b0b3c0c245459ec629f44da854518961e4c62390591446159c3d1858b189115162a2873520b2363c494cbe90b1616446484735864a204c087812d0e6a28dc4fe90690b6617d239ac929175a1cd40b185f48a8b0de40d08fe520fe15144cd88630406056c49487c70fb24a1491983f5025a46424dac9b5032d3c1e3e387d91e6a45e495e8b4304b60b3c32c83f71e0d15161bc8fe50f4619c483f899b10c621b427287d90a0e4af4919919b061e15123dbc58720111a7634e84870f6d078610181e09ee30fdc30b4a7d9ec6065c5f789b5180a24a43c98a1120b230024dac72b039a1cce95583dc83c3161c4954197832e0784361cad506cf1604653431d85aa37d20f0c1971972303c0f0831d176e0d9c65343ed826e4a0a1b3c379081e1b9c2bf8cb10e5e0d9c0e68c9b062e29021b3c8130ef2043c764845f136a161c8e7431d832e329c0f0819718aa2edc65c8c0f081e1b9c18e812520b2326c2c88721230a220412d8feb1f610c760f083dc862f04dc2c889a883c3065c09689732411065e0f08197062e300c207841b10c61f6495392d3081e106c43187d9254e1f1c1bc83670b0206ac1c88baa862f301c5d7840f1da21b0a0f0c1a1032e07841f88317063a103c1b38bb50d8639ac67d8189021e3b045a54367881e0de4370841b1a72363c43188610ce61f647f487cf257a45c41d583a903ca03d412183ec863b2e1c67d8d6d1f462c7a18bc3f1180e2ebc20786c31cd6062408781cf045a0d9a0f0c1a1032e3d8c7b8841b10c621843e387d91fd21f3c18e86e106f24a9c1f183ab07520c5c0f080f5048634e46c784e507da2ed462987c10e96066c2a2c0d10e650fb66c792a70dc21e242b78bab19f64c2a18ec41b10c61f645c3925b19f639ac93d8203163e043c0c4931c832f4adc9558a7d081e4b540cb8ad30836218c3ec92c1254d065e96e86e1063a1cbc1f683790dc2106c6c7886310c2161c3ec8fe90f9e171c2e192a70a8a08540cb856f191d0fb61f68541236e39d296ec6e10dfe21d46fe88630fb24a9c2b78ca2a5ab32dc69c910b8cca32d253ed2b72556442c7b18a7d0252106c6c788630fb24a9c2b78ac918924c9451a4a7d9ec629f218ecd8f0b560c7494d4a7d8a76150436a845f0dc2106c47f886310da096c3ec90ff0a0e0e7c95387c11b860fcc0d38a7ca2170f4488552d395a64b060c78ca4a56f4aac60152b185aa4cca955c885254304b4904527d86b649d272ac0911ca949d6397822d0eb546de12d91b6a25f18648974d95881e0de436d86711fca21dc431886110da1e8c0ef87d90f9e141c27292bd0752466c0688d94930b0d044c24f2b8cca3caa768ced1193d496e60780c917dd3d8e201840f17dd39be7868e6f02c23d8a91fc25505793d762c08f5ca477160c5d64f758b9e3dd20c3c187264d4826293853aa4070b548be51b788be23fa8d2c52d1ac145067f1853aa27b08246d745498a4a15bc2a44ab5956a160c6255127954644862c18c04a23312c416a878c98072a8c2c08c02a21732e46268acd14724c946034faf9f5e32c20d2c34103491ff61a887fca1ff2ad42c08c48866702bc19990ef80ce0b32852c1ef02a93bbe05880bb0461) (ReplayFast.packedGroup 6 0x252203cc3cd00f104fe185830906a20b6a03cc079027e0ef420c83f304f2267c32f88cf032e0a1493291a4827f1bf40c3862b00f20ef436d92ff0c620ebc13c82b505960b1c38088611fd204fc35b85690aba48643c48a4a827f0fcc4cf86db0e02218c41e87d90286293420c815305c60e2c2fe813f048e117c2a88239212a0e02123c2cf0cbe17f429c852f048e12c43ac84ce8aa31b6c38088630fb2197c2a888a925f637f22a8d3a523d6287460c8fe7155d091e12382390f1a0e064d58d34848f1fe49d28a1d18322abc7f38bfa832f1b541c0413f9e1a3c047858f031c9a0c4c11f89451b7604fa0c3c3cd00f2061c15a865f119e0fcc13c8551077a4bfc37e8197133e091c71f812f073235143a9852d0f1635823a9c5390d8e46ea15ac27923560ad40a142478cbe233c1f98279133e0ef497f845f08d211ec90a80291a8a0a843a982470f1738a48f647538db61d4c2b4855d148e234c525475388323ee497d90952319154632c835f0f16035c18542399b2a31020c3c3cd00f21bf432f811d030e4e0c3984187a4ba1b34838411d88de143c81984ce80f301e4312889280f30ef41e88078805b160c0164079879a047403c86fd030e08e40cb92ab0db6207437f8863107a18ac53186571eee154433084b10ea64bec01691db185f16046114a63903a3ddc330840f0ea5207636d85690aba292c50989e90a9345ac9824239a5561cac28d881d0b863bbc02d41878e56418420c90330006061a08ec07907160474950854900f21b6c31582390dfe218c3ec8419046a3ee47b69219005a082c10481a722e22fd211cd3831465047605580b3047204722a4c0790c56121437e81970a9214b41c58e2d102614e48908121025a08d408e939c8a931064242852d113615a44098539224248640908e13273910967b684251f7101e61e883bd00f1149e63f8a6b263e2bea03cc3cd00f109fe29490e080f301e436d86fd0e02218c7f885fd273e09fc53183af0d6e4dd46178885025a149c29f845f1a5215246204c2f8db61c0443187d9272a1604617427fa73e01e436d870110c21f3c43187d9255609fa617cd0118da30949aa8b6294c74aac20bc631082d09fe5318583272909c6138827f073a450253fce4108ce1ee2531ca6319ae31dc3c88c2e80f30ef41e893a100f217f453f469588121a547ef8a87263e27ca53fc6fd075e4e8c1e68a7ea74b103c8b888750ade295c9838cca94ff1b6c37f886d0a0e4be453f8d958db6152637f88611016218c3ec8d9522e2317c8f5854918d54e8e2ae8569142627a45238a4b06f2103c16a86650ba24cba9d0ca09273d4be68358863107a37f433292fb24064be29cfc079273d29fe53f8b2aa73f14b44098e5d0a7204842438489079a1064962939d015602d4033836f07320e7430a902505994e768838d60a34f2aac2c08c1ea2c3160463550c393a216045214b2594f2160c5925021a18630b21c0c38107060e6499091a7005129fe5fd83412335271e2078dfc8d2b475c34a867080f3458c1e68078895f0b3c12c40798c6201e420bc50f08de12bc819916109a1025e9aa90d507fa21dc0d38a7f03fa271a03cc631077a41c441986c70da21b54097807904e20a8412c80970c3901e6838852f0a6218c415e8fe3204201e405a84170d1a40b455c84030f2d03f6116924b01fa4ab28e2d1ff0f113c4e78991c4827b199409e4a5d94ba160c4eb4337866e2bbc2bf8ae4a73729a48a88a2a851719943384277825a390429f828b04ed26f64de879913594e660a992910a6214ea9cbcc2f0b062ac29cacab116062a246ce8ac2a21f1cbc88753939532160c5e853919786158450543378b060cda9c7c58315c94e3657a858119e14e2e36f86e118292a6e237865f20e220cc297853115363b3a82ec47700961502762cec520b91e2e3c582cc961f00ac5cd8b0f1b3a2e229bec6dd26f9448e36891230f854e265b893051a294a163b5928488cf11dc2339214a70f0f7c5cf53858412285a58ecb1d04c62fda9c1d03300194e0623c92b8a6ff0fcc32c901d04f20d7c7ed830b059a0f4406b537d8dbe1b8460b4ef19de229329bdcaad26f3160c61541d98cb20762751cea310b109de13b8fe2a6ef0a847f1485f825a352442f853b0a62400a2efd04d0bc2177a9a7c6fd032d26ae61b89ab135a0b8c9a753759a3630dc5ba935518fd4dce01593051631240e481901d084e000a9b8c59f26ad4dbe06b82cca6db3654638536b8fb22cdc9828c7ca09f2af48278aeea6d3160c63853679556160c61453659e6610829b1c4090f114d762658d5525c5411e82384cb24954d3e2048671269e21d29acc6611eed4d5616a8918a69f19f47f2886d0a0e19c4272887723ae4d1e0ef930ca67f03440c553399a8a1872871c5d908a2438a99ac53524a54cce140841c90ab196c42a532388ea14e495c852f263b14c42ee531b860a4c5e2978538a5e33f2489a846d0a714b8e3978ff8a5bb4a4c26745dd850609cc01444378bb617747834431886210da96ac3f5103d4b4e783920aa58314b40a252bf88062e7a94fc47521910aa637b868705521872929c6f924a5297e94f8209041e297a639c58318e5215623c88548a17146428580be9a773ddc32b8d3b0aa14ade395931aa47341ac436850710c61f642018d332472466a94dc72b0399)) (q (ReplayFast.packedGroup 6 0x19e469a41718b02289a0b7c171103a025c08688d726fa19bc4c886ff10d21d349cc86410b02294c9cc8137041205bc77b81b503563e647778e8925123bb2320ca8513ae394c09b8afb0c823c7a337c6ff10d21d3433c92850cdd23ee549858117710e965de8adb113e291a0b8c81d021a235c47d937d0dfe21ac3a783f304f2267c0a989ab074a264455e8a2b026e4da413c83f30716127c73a8f0118fe043c3648d75258e05c21d2d37d0dfe218c1d28c5a935709e41f9937d0dfe21b428388630fb2197c7824991a6fa19e233bc5d70cee180a33cc6ff10c60e967f88d2908be175c1d242938bae19e414949038a9634a247dca9b012d235e786810d0b9e20749be86ff10c634c42a5c45f074b14e4291882c821b20749be86ff10c21f3c1d2810d157e1604634410d8dfe235c43087cf021a1bfc4318ff11a52117c29c85230a9627642c08a548a971bfc430880b026e152a46bcc5d15ba3ad452448d58b06334a1d2c3a51905228e60a8cfb1641207e4498d288e7b117c2e946a586ba2c3a337cb531ca6337a132cf3104ca414204bc0970dfa1cca2a6d1af091d0436533879119b504160a98155020a043223fc885086f065c6f043a599c61e4453740978dfa025c1ee434b88f20b5e31a92b884ff06c46d7426584b62f5206dc6351145025e9998096819b201448f84371b4d025e40e80db012e03342c182118b023072066caad218e2aaa04bc0db1572036c066834b103a025a066c6fd046a0d2c40e937d0dfe21b42838a2f1eda191416082c705720b2c3498f531eb63d5472c80cd0e7a3d5c1088ef723d610ac1d290208423054c0aa802301720b5a06dc34b103a4df437f8863107a036c10882650e5609fc5f78bf717f22fc42e8901f0cc2145432b8d6f1a7509fe9be86ff042209fc436850710c620f47f8847f269e175c395854d1432305428a865704123a346e4454d9a52117c2a689e30cdb4464753454d8e56082421783390a2a195c7538f730d6911fe50d92b5263d09fe9be86ff10c620f453c8aad155634c428a865708be44642674265a6fa1bfc43484b51866099413f8bf91a422ff213fd37d0dfe21a425a886d0a0e160413f8d21184909fe5948a1b227a30f2132cab1154a37f45564211955e28745fd8207841241fa06dc34b103a081c108809726fa1bfc431936b26fa1bfc4318ff11a52117c2e8883d105a148c29f812f0cae3adc75380930962036c7cd851e84bb36744f74211a6fa1bfc43484b5269e025c1088fe70bae1bfc43484b51a42318433a901e8423271c6424097a6fa1bfc43087cf10c61f6404b4207869620749be86ff10c2202c103821118be320c63e91eb1a6215342a5845f0b0e148c75b892b21ea14fa108d37d0dfe0844436850710c61f649928a6f13e629a46e19014842321843e78ac113b61e4456f4207869620749be86ff10da141c434874d269e081c10893250d2a29ca108c869096a320c63e8ce91911081e37f886d0a0e218440588690e9a218c7f88ac11606276c46a88d715fe2b7c57c8a871b5e19bc10885cf202a04dc6e4855104ba0994103854b0cda09fa1a5c81d0dfa11fc1a5863526fe0f721a5c6fd07ba11fc1af8659103a4df437f8863107a0e2c13c937f203a0fcc1678fdb0616035c1a5849f0536207c352913126f11a965528aab154638a43c6845f09621a94267481f88fe127c13c83f3133e054c40e937d0dfe218c41e901d059e0d7c1c58fdb069644c44308fe9103e08d46398a5f132234fa40fcaf115ba42e455f449f8cb209e41af83f306161cac40f84190006240c24f434b8cb20c2c06b869305c623ec11a8a2f1ea63d6c7aa8e5906222514066834a91f7196440f918d0df7106410d45fb9586084c57a447f8dfa0f744d5881d0dfa09f42fd88fb0df6376c236847f0bde38b490a85370dae0b2c14d4ddb87e6267c709812f1c7d17ee47d865d08d6490c2fd847f25a526ae37e83dd103a4df437f8869096a26ac6ed8c33986e30cc61a8dfd1829376e9be86ff10d212d44318ff11e1630ec6208ce98b9e366a293c5271da6376c63849ab84f220749be86ff10c63fc44d58ce91e173ff46944ce98dfa19141f9899f02a63c7c9be86ff23d633a4785813714de431e6988ffd88be4c5c24749aba6fa1bfc43484b51e1a26ac63d8fe798fe37f462d49ab851626aa786caf914d24c9463e4d218cc64d42674cd2114e62c0c6748d310412117c0b7810f1c7d3c2e4308fe91b32338a0ecc63503b13c0e32b912886a70fdc1a9451f8e56147a043c3ef010d151e372854684ef221413b4ebfa5824dc242fc88510bd3ade28a919c8f0301b43c0403fa25a005c0ce8711007e010475f40f781ee48aa2cdc1e50b3538b647d920a8333042c0cc4e298aba4bba709c8fb261d37f63748eb69b773fc467d85d11a522c8422f8d958dbe49ba680d29102a62a66298853e94c736744f048a99a5a224e22f825b0ba5207603c927e8f1730d467d8b2a8ea7028c7c046b7a73629aa2e9cf4123c21dea2a8c4610ba6179a293cabd13ae084c57745058a0a160c9c245059552084c4e543818ba234ea1aec70510c61f1c7f885d11ffa34a21a8d0c7150d0b6e8688d28856b141454c42859a6a10241458526848f15a42ae8a4a80f30f4403c408b8cbe022c1ae401b8036023c0268ece847321bc78341878412) (q (ReplayFast.packedGroup 6 0x43c82880a6874b05c40f0802f001a4aac16d91e7074a3b6452343a58dc21c0443187d90026298a0b8c1e11456078401789e522f627ec955817113990786006874f03c1033680180cc850f41a456c41e183c200342b48561005e1b8414389470a922cba195c8630fb24c12143c6e1188e20240878c570e02218c3e3905117364aac2c08ab683c300343a7828682272e6c598917b18b500be0178113074a0cac37084650e02218c430886d1fe23fa428386630ef2117c69486b70c5207844a4466386561a5400686630f071e8c3b1c6fd0b023f4c2ae8a428cc71b8438088611fd20e94195802f07e6104c8388fef0e561ada232c32b1456104e2e886e10e02235c43143a5805e044c19586950dc200341a6852d213a29721a6c34d0b0641021a6c9d50ab22742195c00d0e9e00bc0898287801a15a49a7876b001a15843708c5b06f2198a089c287019900be34a800d0f060e92009c6e10e02218c3e3905125c200e443087cf06e60eb441e85d10f32234c12f802f10b2044c2c0844b0656004c1a684130aba11921d2c6e10e02218c7f883a5153627f42ae89ff0ef2436c3b143a58dc21c044318ff106e641dc08788130a82117c694847907491e8e4e8855d139d0e963e386fd074a157454d90288f0700342b485610d2a1b8437e870110c61f1c3c190db1bbe414c44f8ac68f071b8438088630f8e3fc435287791026117c0878d2920a22a6c5d746a58dc21c0443187c7074a234c22f8541021e414447d4695a5561a543528782805f00e43808863107a17443cc88d304be2164079844b005e219a3c1c6e10e0221b428388611fd2218c3e3900b0e7a28142f9936314151cf63808863107a1cf216dc6e10e02218c7f882db140644442b1852d13fa14e423a876388be34a450242db8dc21c0443187c71fe241440878541102628cc16d84751e251d3e370870110c21f3c1bc83fd0756058c3e0473d8ba2234c4498ff48d4b4ba400685690dfa1a948f383ae8d4b159c370870110c61f1c7f886a50a5a204c29c810f08be41446948bd08d4b159c2b086e10e02218c3e38ff122223344828810f05b51a5634a89fb06e61b84974866314551a5600685690dc21a542f987010dc221847f48ddf18a63d8c3c44695801a15a437e83af23ce00342b385610dc22e7c4248c5924da204a331c70110c6174446990f310b110be2ec904c869708242fd42939b4e2014120c12b023e1f0a04bcd731c8a4812006c09706962fec50e870510c221b47f48507085e31041208aaf041236bc595800d25fe47d461d400d812e0d2c38288631fe2003461a8663005601e41498c3a8cc71c1443187c71fe2198a338c9271499198e3bc88130a4f117c087882e885f025c1a58bfb143a1c1443685070a4e18d43318aaf041210bc19c87352041198e2f98527812e0d2c0068c350a4e1e2c0158079187646246984527812e0d2c5fd8a1d0a4e2abc8c6931e8a4f0d7c3db927e8697003486d80970482003438288631fe20a163bc845f1a52469a140d367164a33ec4394241801a418493f417985aa19d48be4097812e05e4140834b04821b8437f886d0a0e21a43a6869514e63ad45814241848209e403c800d000a0d2c140809702f21b8437f886d0a0e218c3ec877908be0a1432e8f04850b1b8437f886d0a0e10dc4308fe91a620a1221bcaff030e29ba142cd1b1b323452140c0970dc21bfc43187c71fe2003451682851582227c015807919061de422f8d6b266631f20bcc2810dc21bfc4308fe9001a05e439591d926ad05e604b828102f20d2e006906104810a0604b824100f21b8437f8863001a10dc140834a886f320c7f88c7d052746246b542858482025c03c8c8310be36e4135d1d518f9090637080970dfe218c3e3800d040f1e8c0154179945e21da04bc09721b600320b7cb9f1e6a2cd204bd27f00f2003404b816f1fca218c7f8877908be34a47f288630fb219c433a938882df01e4006817918f638846334097812e05bc23f8285093e149c43b416f82f2003204bc6e10dfe21a43a684b504f201e41c5816f18f6081c24f868918fe19ac04b8f7e840f3fac4ae843682df1bfc0b7800c83df026400141798dc21bfc0b7c8631fe205568c48d28821b3c7c0aa8179252a07bc7748e7b02ce3db204bc5d705261b243318d752622090436980d5068e1ef4135400d812e05bc086873d001a28743528207155d1a96086800d186a207461d86fd07ba47546dc400d821a1a948d386a524fe1cf40868097103a4df437f88631fe234a422f800d0a7214bc2878493206614167778bb282e7143c29c87150f063b6c2e1400da6fa1bfc4318ff11a5a21b428388690e9a20f49bd8173164a1414729842f05ca1e34258800d272d05ce1f982e326fa1bfc4318ff11a52117c696803d04b61254436850710d61d3c41e88690a0a38fc32f842f0856043c19c8313028649ac16786630f1a1d8c2588173001a287a439ca8d0b062e3240fc5d1103d1cf6086881d26fa1bfc4318ff1141e2fe45fd8bf710e634a422f873d1b72240e550858117e51cf637f88631fe22fdc696825b1a5220f45c28b1d0e7a41e455048d79fe2240a086c10d0d4b025c37e916307b919e63378d290d4a117c6dc466f9b3a2d4a320cdc316e5043604b810d02df18ec40e847526360afc95c410d903a4df408688d702de) (ReplayFast.packedGroup 6 0x21b428388630f8e2a9c09281e18e7a1d4c5c741238e0a218c41e8ff117ea2fdc2c185d111ca34a44498aa081ef1c0436f88a32239004e07b800d02de004c01586e10e02218c3e38f3104b60dcc83b810f1b4e03de103800d02b2004c09181e100564b84370870110da141c43187d90c821b8438088630fb221843e7837320ee4b8401c83ad19f6097c48083fd21aa3f7481a874b0756353c18782d90c321eb42e780f724e107860098c7d040e078212ec40f1bd507860098123167233ec0154123840e00341028013024600340f086e10e02218c3ec802b06e641dc12e81ab21a909761b986e120ee043c38088630fb24b8412d88d915f214ec29186d10daa46446db8aff054212bc7ee41e1a2c22b02091c0130dc20034091870110c621b43e3850720160f440154123801a416400986e1001a317c12e8c75044e048c0f0879e84bb156412e42899b4e11e413a82891a8d0976009825d19121b8437f88630f8e00348af83d118a200ac280887f06723bc212ec00d20b2004c0068c5f2536004c0068c750ab204941e883531d2e00aa009c01321b60034009825d14121b8438088630f8e14b429d8779021e117c82888d305690d3603b807306110a2e2e888a911a5097600990590019083669b90f51d6d048e11381228027004c103c3d1001901963119293162d004e009802f830e0032009c02f001a081c12e801300ca104c15a86e10e02218c3e39051021e20cc9a7855d1da10196370870110d21d34092806505b615049a7845f0aba234c66f8b530cca4522009c6e10e02218c3e38159041a004c419810f20a22a5a106c6e10e0221847f481250a82117c469846f0419097612e8207005e0a2c370870110c23fa466f919519ed0b6e0928f4284bb003410386e1005e1c0443187c70ba2425412e845f0a820494145826a84ef15040938125082e1d9c949930284d7136c54e4139880e04e41d54207805e081c39586e10e0221b428388611fd2195c28a8b4084bb41448368d84840f081c017800d02b24e0c009825d27261b8438088630f8e41441358aef036221da135c583209d09760ac801306ba2a5a121d23b1521004e370870110c23fa41068013152d08361068cd10ac6324a106c55d217232a2103c6e1005e1c0443187d9001a1bf40928207041a1514121855d0a82425c3374243805e003494d86e1040e083438088630fb21bf42a288611fd23fc433c825d04d6090c2fe90b926d9090e006815926aa2c5497086e10e02218c3e39051007221843e78373075a21a425a87d9122e4d541fe90d510ee246481a8b711336353c12185d71b92360c33b80f722cd09ae370870110da141c97d842884bb1b8438088630ba2152c84a420d87ee049472a4207a2be0032102c91f04ea46443d2402f801a00bc0c3c65b123e11e43d29125232105be094880e80b71cac28d8971099e4024278805a805f05bc017800d02521504370818682df00bc0b741f58ba2179c87983a282df1b840b7810f0a82061e22f88d31a6905be370870110c61f1c828807c805f00342ea802e822717746ff40cd8e2a0732017c00d07a20034017812500ca3d0c08980cd0aba4d3a066c6e1024a1bfc43188691fe21f1c25a90572536150422f8d2912ba2e8463f8c671fce0dcc1c78c7b04b646441508d4b059e43c2032c22700ca07d40e7871512e100260048772805f1b8400680cd1fb200bc45a40cd801a0334092816f08f2369c13b825b270d05be09284791b4e09dc12d83df22d9033637086ff10c620f43e38ff1019a31c42e88d291a5a117c12d8e410ba605ba066c0cd25f6323a066c6e106ba3f54469825b08be15fc7208b9c805f432422f8ff11a524a7c55d400d801a00bc0668a1d0ac215a460c8c0b0ef212144a3845f187634c461a40cd830e150c370802f019a28b4380886d0a0e21847f488630f8e22ac456800d040e276c12e85a912923a0c31491d7040a083427283150b02062a12eca610ac61dac51e4207a556081a0c3c6e1005e0334516870110c23fa4525919514ad033612e80cd001a15a401786e104d61c04436850705b6061c56842db8ef2117c370870110da141c2428947086e34c40c38af884d700bc62884850ef2320c4a3826a84bb033401786e10a5a4aac29d81e18056043c6c440cd801a158401786e10dfa317c380886d0a0e1ccc0c38ade80f31604665402f805e436c0f0402f805e01e450c81e104ba14b495588130a7203344fc41e1805e01e40f0825d9396160450a41e180f200bc0068a130ab2285c2ae91e7142101e603c800d005e097486d81e084bb01e40068569005e09740f0c561154a16046084079801a00bc2b085690ace01e416d90db03c10b6e6098947180901e6006802f0ad201e412ec77908be4b0c3b58c0680f315842b4856700f207868f38c00819b043c22f8dfa80f330a46098c05090a1de48ea8c2a805f00340f0802f04ba436c066933300f10336370870110c61f1c23a8539101204042978465123e033212ec02f03c2003442f82db23ce436c03cc07902e34b8412d841c80f327fc2ae89fc805f078401786e102e21c044318ff10fb201e4296853908be34a412e407983c200341d28783001a00bc0f083a50a920d34838852f106604bc237850f00f24a4c3ba93030b851526370870110c61f1c352855d08ca1d8c4e744659066)))) (q (q (ReplayFast.packedGroup 6 0x56c7b340af879a0f4c1e880e705960b1415f82b701ae01041cc839b1782019c05580af0162107c3b2852b011600242fe921105a6177c155827081cf4aac073414389f2169a073c14301ce0abc26582f704f20fcc1cb840d065f0cbc1cf440d81ce0abc26582f7072e01dc13c83f3133e0d741e983cd025e14dc20c921104364e74250439787e609e4264830885ef0abc073835d09420f4c1e688130732106490880b70436177a157c0e70ef214e4297875881cf065c0a180e704f20fcc1578e7504f20fcc4cf83d1079a0e64097853708a2022c32f866f119e1c342ef8d451e0e185435682f70599039e0cb835d02860f4c1e682af072e1064908821b01cd0e5e1e983cd073a0e6409781210a6e114420c9211016e086c2ef8d451e0e185424c848a855f050c1e683d307a20d74232840d19862b5462a8c0f198219948e141a593be29dc51881a513ed039e409853b0a921b1c36a82af08b6039c1cf435d879a00220a1c2b905820b1c1e683d306ba39d41cb853b0a6214bc36886c71cea0fcc38888130a8211ec0a1802904b20b4c05e8fc486bb0b04163819707a20f4c1e6839907361064097899f0012484410d81430bbe351411c80270eb2086c1ae85370c1d0d7681985050915050e03b8143016d0b9e53a866514ed08e61ae8238832f0f4c1e68641032e0afc17387b91b722214021910685cf065c16582b705ce0e6c2a4c53b10261b1c8de42e7879a0f4c1e8819705960afc15b82e71ce910b6021853e85cf267c20c80d70e6201041cc8bc100ce02ac0588d450a56413419280af08324974004876505b20b4c90892310a95065e955819684e31e5c1734197879a0f4c1e88235085a0f3420c83d307a20024908821b0e6249740cb80b704e110b61cd88130a760c94298854902a635ea0cbc419046a002421680b72422065c1cf8679064a4a4473746798a5a10641cc8121025e002405b92110436358233bcedd09a90dae021800b06d6019a337c76f0462172a324c0e70921190634480090832192205bc009016a02dc32042e785ce3e12334c2d516ed152620c85488cc700243448649a422159218eca7514da0c744fb46418d1a1902322c0bd1d95190603b8419138224244e292110fed1756207932a8acb191442e454f9a3e32048fa8d1885cf3e5c7cf82e71d790c8e2d08cd9241e0c8c787454b9f563e4c3248fba885b48640048a7513ee277c53b8a6514621994107842c8a9348642d091811f6d119e233853e8a8b15fc68945438afe33fa295c70f258a135a278c683091a12de25b855489b71144813449b95fa160467c4425884a394224bc6e70749119623284db0936125c73c44db9ce612747e044b78176433a257cf1b10e2393224cc0bd05a60962232cfc31f96126473d443794d630dc9838cde884b3c7424c8f1686bb1b542978f07073d0b6616c8b04864b0d741924413997a32ea1aeca3306b910369a78a40880f10344a244019eda39ec0b08f1e87bf0cd49b243ad99c2164467c43a58cca212a1aec35d0aca155c527435d94ca157c66c42ffa30e0bfa191ca65061f04dc61842ff99ae164498a42fb817a43ea16cc5811a050a1605484a30ef10a0631d932284ef1f0c9098d2e8423247c23c9122808f011c6d340dd9e4e1712023c91f08f2196c6a48ecf008e351c13a8093016203748e4903e841b1cac80485151d4e1dbc85342078e5634dc28a81730ede467a0f0c5390e56146c876876f0a9d07762b4855d148d03c628780f083473fc441e8d2922aa476a0c0c6db0cca1b4a0b9c515239640220b7c3610a5612da07bc8571a8a486a009c6590025034e5268f410646499a017c78d22fa112427187f480270d7c152862b26de0c2a006cff3034605da004c013001200346178aae801b00342ea800d07a20024009802f001a089c01592eb0f1500be0098009185a15fc6114009805e00341e88013001a002420d88631fe24164142400981ee004c8d3800d0026002407b8c150dbe1c04436850710d21d344a1894117ee16a40ac81a12536479c16d8c37180e2c9c6d784ff22923f7c1a0866901a607743a540f781ee1de40aac45f258503de009815501ee218c7f88d2908be002400682770a8204941068c030db603dc4318ff11a52117c43085d11b7605bc135855d25f1055636d80130012003416d89030cbe174438088d31fea218c434886108be096c2a092550a721b3436886d50a5e4644767841902aa05cc17d82ff180609640b7855d03020ae42128fa682df49bc5c441558cbe17449938f2b24de2e52078c7e30cbe18c496e4009801200340b78013001a0554078800883bb07743a340f180261c1443187c7001a03c4091c1e10b0615fc5534119923e369c402811b024e1f0a078c1251b4e096c078857f22f22e32078d1791715002600683d1002600340aa812300260034382886310c20a0407881a102b24164004820681e315fc84f92f511e100263ec87c704222e3c593817707d24a3416a80f10eba04642008008842336ec5c5420797ee36ec5c2412380260034091815582aa07842bf8583154e05568af90591fad048e091815503c30844554412382461c14436850710c61f1c09282d903c105562c181230e0a21b428388631fe2081c36f82d926ce055455242d98dbe41640928f81223a305412d8d6c840f15fc2c181230e0a) (q (ReplayFast.packedGroup 6 0x1d3441e91db0d2e1a6425884fb0672133c389844481c7038c84044778d8a1c62233c177068649ea22ec41b10c21f3c43187d90db6103c9688f75225e1d72159c2b30206073a22dc5cf1b9107be0f78008886711bc21943518a1e11bc2e185390a82172c76d90f509a108be33081a283df1b6c1a888d308be08bc1f7841b10d2197c79581ef05ea10ce1f7872f1fde14e20f7c41b10c63fc41a88d2d04b608bc1f7865f107a21a43968363030a49ac16786610f1a12c40f7876086a300c4816802b06a208bc1f7841b10c61f1c3978581184641440d581170a390d4611782e3083621843e788630fb22abc1a88b0300560dcc36d840f257a375430c83a886a340b4117865f0a2a37a4330845a845f00c41178351083621847f488630fb21f1c36d8581083e2d842e888d308be10cc20791710f1206ac9524433a4de2c2220fc41b10c61f647f88cfb00561744696818126e62e521a8c22f0062106c4308fe90db6107c2078351150e1e24544422f806208ba0f0c46f03c108be117846708ba10ca233c22f06a210ca22ec41b10c61f6467d858300564c145c643518836218c3ec8cfb00564c14546422f8cae145411786610c1508be28a86570836218c3e38def0346161c015892b19f608bc1a8445b8836218c69c81a3155d10ce219857f0b022a0a219cb5b0b062a0220fca7919f62a3220bc79b214620a2206c7450755101e431886d0f8e1f64283800c87eb063c95442f785ee33ec88843f3804a4cd2083c5e1020d0f96297886e87a720d431b43d1a066000c1938433248d0ef61fb8e5486670ca4199439f80621cfa1cec72f208d0e6e2c386108733198469c40b789ca02da1cbc8bd1ad10cd619a844487073aa4860430d861a0daa1bdc52524e1090636882410a7d054654c8150820f0e14083436b90263974296931924a604c207ec22d01fa42621aec2cf0d910386070830a868b0dec3e5433f8b0e3b5a197c455065d0cee19d86d684f3142413c87850b950cee12c8fe2865f093422e4323821e011a18ec31d18361ba461f431d8dd61bb467342f785ee159c2ac89e885ef27b42b08b5085eb4e342c1857f15d50abe2bf8b66854f142c35942798a12134a018c3bd0061059e0b38dae84e30dac16642399d421ddc0e8422189ea0a9a0d2c0ab00cd065e3348d1c81f700a429980fb0aa9056e8b98002829f1b7c36e8cda826b1a5c090c4fb034503d628a8d6f1eed00c699983cd00620f4c0049210806303d41e68031093e03d41e684190062048432b872b25aa086c28a82cb058a1ae2090c3d306ba0bd409a812107a60d7401880f50e5616a40ad8b0511ba237c545814f15f9056e104842b07c239943f4818f0b0e164c0fe9357199d04d61e883d306ba03d40188a210dce29d418e86610cea3ddc3158a7080a30144993412181ea00c41e6849f079a0f4c1ae8c81167a2ffc1bc80f50062322c2e882d5265e198433a8c870c563dda07ac121079a0f4c004921100620f4407a8d111862268c6868a65134a1b9c1bc814f16de407416792bd229e37d43ed87dd09d61f6433e867b0b2612ec44087e711c20eac3c69065085604d42b6933e829f0de4373930505aa1f6c3ee84eb229e37d42c984bb11020cfc19d867b11c20eac3c69065026a15b40c540f582420f341e98009242200c41e8814f04f20fcc1af8659203a0c2c1678091001203d4109842b0fce1f6495e85831565053e1e683d307a200249088121255600242c18b0513be2acc54582130f564c12090c3cd07a60024955908c81eb277c5108de32199039e2018ec6816f03d42cd40afa32e3192021cd430a3d00c699983cd07a602bc00484ed242200c46938d25188a175c82286e3124a21e441685711a0900c605783cd00120f4c276841924221a2402180b704f23dec17184950716039c7df82c705720b2c7d08f871ce20d14018840700bd039e1e983cd0716322c6438c810dc637d47df82c705963e849638e70816f002405b80e725562c1a073c5811a0902de90880e7016e0484097c6e30cd637ac2e7887b0bfe180a090cc3f16fa0de41a0919b1ab61f9c3ec83e50ade33fa08ed039229102de2a780b716ed039e6438c8117fe2cf43358deb217a0de443c887d0fb21d3486f83e2816f261444040af815e010c05b865f023902de1e683d30012484420c80b7015e1cc41f9851d0b42483c70840b7890a010a057c0af073a039a057c3cd07a6010c05b8a7f079a0f4c05b8043015e1b541cc8466815f0f341e980b7008602bc1cd8121054214ec2a084771fc5048605b86310a76150436386d10a5e14c423b9339241200a2057c3cd07a602dc021839f015e0a842408f06815f0e7c1e6800907a6484420c80430c620f4409084851f72105c948921108322f2c0574121873e0f341e980b7008618c4166922f024204bc6a2825904710426084816d02c6392a084ce5702ca3bca073c833008502be11a83230b423d82021c3d3079a19040cb83d101ce035c15f804307ea04b40ea81d3073e08841c190888087039c15f82c507a2035c16580af00860fcc19788f480870f341e983d101ce0b2c16282bf056e002405792110832035c021839f070606547998765021208c40a7815b0349010e1e8819701ce1c5413880430016019c06f85ca84e3039c05783d110261c5c06b84d5200a135a0adcee71e22) (ReplayFast.packedGroup 6 0x189c042868705d61cd46488583158e0fdc048883900ba253a175c157192602143308b3f00622ea413182eb18024154623811707ae326a175cb3f00622ea40ab8c9319f60f2464d41578a624bfc59f83651932055c64d83d7188e300431285d905d60d040188ba904b640ba0abcc01010a19840ab803104d22ea412d8f310f8a3fa4207871e8c074c142078dd6810b00c45d48603193602140ca8c9320de4b846004195992e17446ee40858c06326c64b80311752096c1348c9304c62cfc36d841b10c621a4469883d0e9a117c32f80850c56326433286971e563b0c8ed4085993609a4649845f044a0a9437b908f032a0aac7d880848c07325c0188ba90bfa0f5c6238603192617441588c990cca183c13383c918020dcc373840922a217fc6fa887913761f1c41e88590f4241448ed844d01e636aa307c3d7188e00c45d490550c130f24600460387ae311c377862f192e00c45d485d925fe41bc30e8b3f18020a3c1b98409206e17fc3e88c990f8e3cc412d82631dd6324a2ffc6e7238a0ea20d2cb8704c62c7a00ac0150349071e0e383f8801b141c26c84eb001917ee2018c548bdf163409d45e1881e2cb227bcae102762b121a5cca904263132146c5fb04160a32154c6651f7d0a361a58c768473089437b80e882cb35b47e640e9844a179432b80e90da2059492a8b930a7d05962f2822501d21b4482b846f08be179411280e90b9a3d74486889b1af103a631583c1054a0aa40b2861d08de11ec23484f7226a3f2482c80e924361c4404d92c501ae08e2074c0310cae02ac4868739051a019c07482cc82cb18ac29c93831f91058e0b181651cb5046e131811a8bbf1064001422f8a2a1cac32b822f0d69170e131876c8b7b1cbc10c416b84c60dd441b415d824a033411381d4823700c45cb408b85aa27da029c05302362bda029c03117b214b429c845f1026043c86d8d0d20ae014c618808b1bf220c208dc52d2242046c0188813021e0684098815d106213640b583c7186105ae018905117b10576296815c8237204c08d852d14ca014c618803117b2047c57b889f0f9612cc0aed0db0a72117c686808b9a523442029c03117b214b429c845f1026043c86d8d0d22420f943b589a70df2484c02980231b960fcc07d82a525ae07fc27a8d11078245cc8128fff04b6098c5b780050ffa022c877405380622f64296853908be204c08790db1a1a44841f289a7026234440ae8b6f00a605ac7a08d13059e1994758415d84c605720b5c35f00a629320aecfff1a2103b66bd816b01da05740b48e4681db05ac0768e428b37285c2048a288213042473740e583aa03940e94491a3f6389a058c491091e02c4351456b9f1a123a0f6c715246a074c0f692968acf4b644fb453d80ce12b429e454f8da237c47f140e583da0392286c50d1c31152e94992b323ba133a2a4c6e520564a3c80345338dbe1b7466945318c4a1764978452b87ca107498e87a48a3f17bc120450b8b16327a0f8c1f1047913e62b593091c3913568f18720809304ac024853e89a319948f8871e89930f94903847b02561502258c879117111ce15586ad09a91176066897a887f160c2bf855915ad10f62b78d70883f02c424943df80ee01cc183435384b6043c1a943a5811e11cc3b841358cca04d217bc0b901761a42156d0710c1220ca078c0310ed611bc83888330ee203c42de42518a0a21e2112c009022f00c408b41218cca1e241d2812110f106663ff91da822f106c43182ad044a117c7f88d2903de066432f809107e21b6c12881d30312045c21e8a4d04b623fa128c10f04a10ab60f781990836218c7f8879f021e089422f8d2904a3197c048802b1ede35fa112c1ef25ce06660f783f10332089432b872d0ec23fec29c8435087e000c27392c4844b09442a081ef033208b4112841b10c621847f4810f0ef21f1c17b82ad083e11744e38e6b161106660f7819907be3ab424cc4c926b90f7e0cc87790e5e07bc1a883e507bd117620f92a487bf122c3ac84f5217d0a5e1f2848e81c7038c03341998332094620d845f10c63fc4694802b0bd2117459541f192c60a5a0ccc779033207bc1f881f10e5a211a0f8c1ef24820fc420d886310c23fc47f481f104a2464c1568d2d1a52096c22f84f90a7e351c05c86d505a6417a156c02b0bd22dac5ab82ad1655094620d81990db607bc087812505ee134443187c703de0fc420f92a50cca12620f8c41b10c63fc40f890d11ad634a420f8b7883e3106c0cc86db03de043c09282f709a2218c3e381ef07e2107c9529137093106660f783f1033207c408786db05ee1bfc4318ff104a2134432b872d1a523fec8a241f1839e07c4085853a84a31b6c0cc82f70dfe218c7f8810f09a234a422f81ef248212c47ea825b10a62e4c095811f07be42d428590ad26ee094436b450b8a72352c7f144b185f607bc1f88f8b09621cb43b08369013112c60f783f107f6066436d82f70dfe142c698845f0962043c0f884f889631b6c17b84b10dfd13e627c81ce833307bc1f88125039e07c40cc44b18b9e4df443484b509a2474c43087cf10c61f1c95285e909622e540fe8bc28a1721843e788630a0a281c5c881fd177d14163ec87c708cd13e6085853e89a341ec01544b1907a17a40158a0b2662281a24fcf330c36388c902449990c63fc4694845f10d2))) (q (ReplayFast.packedGroup 6 0x186620d8869096a1b6c0159007259a2f9230bc6651b45060624a877905563a9a053c1810cea281c1588a0d0472029a0c0c0a70e221c541f8925913f627849018845107a13ac4268d9d229227e450583c90301185616a84ae8adb100c2574181941a06044fd8def0b0e15b428a90bf014d15b6501858b140106069b08a0c81d3108c004802b13f61b6c20d886310d2218441e84b51fd215b450285d101d2400450340e9805618544f0841b10c63fc44fd8009107a21847f4856d140a34b42e881811416002437b841b10c600ac4fd883d10c23fa430a856d140a174431580e9005627242c18d3b140515b62b68a0720de19849b0456d805640ac794856d14011856171841b10da141c4308fe90db600ac4fd888d1116100c77e93611ae2466c3c481df0cf619f498645f18da217c429f46118b22319a0e9c3f70122074c7a04609867219846ab45b984b64a6202ec5d70cea01722dac4091aad017616a837900b90e6e1cd85b90b69180e01881308a9f11243f94543a41e089476241018262040429c4175808a07140ba83cd206113e62e88091108213ec27c450388060dd4281453d85aa140e33283e3265e13ac35d88810f1113b617689b70f691356332927921f9074e0e982cf1d2513161fe809c895f17446fa86bd265d127e1248329093d09265268249129d1096201809c879f1bbc385428d851a27721d8c65d0d9a1b1436586cf0e224bfc0ec827d25961a2421283b100061314163830a87630b1c04c437da5ee140a13ace692111069e13a854f0f49027604e810f02ee1f143e3817b0fce3e943ae409d81220fdc3cf81d304060ec2021c09d0086321c1c5837d06720f3c8fc82cf034e253c5be82d51a450f3e1be838b0086321c25783cf16fa477c1a08d190be634921e7c3cf06f912be1c581a686fb0e2c0218c87080610a43fd87e70f8e1f640bb875d021e0b3c12d81a71e82477c6d38d18834f010c643840317ce2c04006888106fa05dc2fa87c502f6069c93d437d821e204c67384d50b2233fa1a2c40301220d143f387c70fb205dc740927a868b487c8cd82030672185c5268189208501ee396881a8087010c1a28b008087010c2f983c1187e103c03d80430cba13b43448e1525c6180a021cd190086348c2e883c1187e0de427686e7081e1c7c43c883d10b2476c2b88cfe808701ec32c83630e5a0fbc1e08c3f0a3a1b3420785431a1e0784624873500860df429e82f705c2086a03dccff095e180c03d8b7c8c07150c68745f98dce180a257c58116010d162c08cfe813b00c45f3407b80f60f345f3407b9a460b5467f807b0fba13ac25d888117d2349427687f90ada205a03dc37505aa0fa41f1818907f649d411683f1039e0b1408781d100f60ce4397927d16fa027468c8263068a0e5204ec219043a447c04e448f8dca199486e44258bf21c3c36b4153806200aa058c4950162477424792b3004a054c257435982b2125405891dd091e4acc0128153084908a6502884f1415066e32c8db0819f2e7c5eb83411625032e06580cf1de902fe1ac8229017d03be3048ad30336330c3088c53079a03bc3088c53079a2ed40cd8cc30836218c3e380a30c22314c1e68bb50336330c5ea8e6a8c23100c308819b19863fb465f819b198619842118cbd20de0022308c19b19861824569803101dd18262c08ca48ab70b5418cce7f02ed066e0cd855b195e0f6c51f83d70632314a2adc55b07ae314a2adc55b079230322adc55b15a60f6c51f8e250335156e393855b079230341bc8609001e0f5c629860f039a28fa307c13711c226a42c985870fd22042304c72701520f249ab83e50c0b18bc341455b8ab6103c606455b88060f1462944f186e610248b4446d881e0fb21a4c52d0de21de429d846d09e10c6610982eb8bea076c0878813001d076e302933a833700c45da40ef996e2ed467d8b4b01de096c8fb40ef8122197c37e8f41059e381434d400f81de076c623819b1926003c17584ab04b60c646008f310f8a05ec59f9305192d0c660ed83c1188d0bae0ed8c47001e1cb418c405d881e4cba007c00f192a3264335914b00ba326c20d82eb192d01760ed805c8633066c0ec8c9285d7175c80d41eb8e02218c3e38395021e203a0edc00f2296066c64983750806076c717871f04b621e444087d90a0e0034900919b158e0b3c19c82e5167e19746d841db801e325433a8c968337066c0ed8263243a325a0edc00f192a452c0cd81eb1932076c59f41eb88060dd42e78deb08ae4d6c43c88810b6e3fc43e387d910b200342f381771fe603cc225857306920d820edc96912d6003c64a914b0336076c64d83c90cb238e4600866120aa3a0c12d887911021f64283800d1e0a0fdc56341db88063bf473e8cfb1fda363c3a580d103be0c6c3358f2483371794623819587ae055e1e083ae810b17a42ad400f832a003c02ec3d7188d003e0ca860900ba32640ab8c93010a19842fe896b12d2003c077c0311751003e74188810a0e21ec2c988790f8e102482a837320a22064214842b04be099c81b819b03b6498c077833d0efa003c18c419580ba326417582e3010a19844b5896919361b6c8758fed1bde1c0418981eb10d21d3434b8403251501761758157192602143308c9700ba326c36d81951fda1c0412d8863107a45f416781850806311a02ec2eb06be) (q (ReplayFast.packedGroup 6 0x3fb4718934121d2160c08940d581aa13741be40e38b0e19ac9748b1f229243a45f784fb0b5a42fc602403f8ae209440ca8c4d080600fc65c86db0e0247dc73e874b080e096c167833905ca2b340cd8b44807f065462684030716094413683c90c7e301c20c86e70696078c31f87250cae00fc28a80e283c70f241758c0681c71fb430486b8807f195c31f872510760f6c10d8003058a00fc0f180e2869709443928acd07f2160c32b8477207a32a2136c26d159a160464f426d832a10946264251993e0d2c2c38251180e09b462680ef078a32e48858dee86970944603826d189a0f341a58cb907b21be47a784d18a5a1cbc40985c71cba3b24818855487b31b6c077870110c23fa400791e519690d2e1288c0704da0f14626425184da31341d0934f19721ca41288587193e142c2c88ca926ae003a128c251159a103c7f088790fb24a9c0c78c9e84a309b462683cd175e0fc41a58ca9045a103c1288fe0869709b462683cd175e103c7f088790f8e05dc08783a1269e32e41368c4d079a2ebc1b983d9102628e41f6800e84db134460383af09fa09b4175cca905d617dc00742eb9952108c8309059175e28e41a582ea8bef35341ed8a3884db0ebc27e8c0706f2100c13687270152003c0e6860f147113f656684fd19661bbc2c18ca904da40f22b8c031175d134665a80ef0cca4d8426844fd81de47d44408031001a2eba268c3c9197109b6077840304da2d141a0919b22b61fa433587a91966106c3178cb884db100c07782e309a232e40188fed175e19cc33291f71cfa09b473544d1880632d4018862f175e32cc1ba86e323ea175c822887b0c1a15c464f41d986ba2f64179835917ae1cb406781d90d222f421aec3d705e50d6601580cf09fa033c97f8bd306b20bcc0678edf078a0b3c3648bd886b30bcc06784d117a20d645ec92ff1dbe0d745e94359819e0d64268cb8d09a22eec37680cf0cbe143e207812089a32e343bc845f081e1b9c26842f38056138c5eb80cf05e62f4c97f84fd97a213e454b44e389c62f641798bd3152e033c974823917a1138e17982b117a50bce06784e305e62f6420d886d0a0e21847f48b9f05c6246c48e92bf1fda41f433f8681243e4d1c8cd44e385e62f6420d88611fd247d45cf42f385e62f5c5cf83c9171a3664067832106b313f45e843218b9e4d22179c3c90ed218fc39280a5175a2eec5c685fd06b20f6c50141e389821ae20d9c6ef0c42438c2fb40cf83662f6406783c91719033e015805d17ae06cc5ec83d7019e10145cf405d80ba2f4c0d982b117b1017601581b317b22c4c1e4805d171906ce0d98bd30dba2c4c0f18bd70e02218c41e861883c72a5c0d98bd30dba1c04431883d0be6078c5e841b3a59a2f440d98a9684ff103c29e41e3962605e401541b38836218c41e81b3162608e45eb81b5a56200aa0d9c41b10c620f47f886db051600aa063c0c704c60d0417981b3036a0e520d9c7c70fce06cc6d740c784c61ed40f4836d0fd609fc1ca403b84c617441ba82d522f2381c41b87cb0f8a00ec0f484bb02f6210c176864d0ca21d7406381a90642138c0f1913281bb11bc3b5850f06a2369486590f501b9149e39681d888d719c42938f80882b35ac7f8884d10523fa43358deb109e38646cc84150d310d6609b835888af1ca4073444f88063232217c63b0a49102e5e78aed113e309a187c30f19b1046e08d8b2c850b15fc52d42298afe2992089c4dd062603541be40ff8062029e0538a0b050a27f422b8a0301fe27fc94e86e5081600aa07fc44f0c3e281c317828513fa029c5058457140614044478229014a2814389870d085e11ac08980ff1025187e14289fd014e282c22b8a030a02113c2fe861f045228141e483488c3f1b8c14289fd014e282c22b8a030a024a746ae4457889e029c393850d079227e45038a0b07ae27ec204845723e64d6a286c6ef0d7d114e3358ce922861a5a227ca0d01d22814447852a850b0a1450680e90cf22812142c285089e280a142c28508a511c6286907288a742142878e91140e161c2298a050cb611c496e4453814e4d2c50540a788a6187c3b4863313fa281434d80a68c3f28340748a0501b611e430f8a07083621847f486a5253a2084015445393921acc22940a7892a1acc5018695253a1ad40158633140a029c41c85a11c5518ce31985248d6b28342f980e914091ace32b888f01b61cac28a8a0501d22834356d34d17451a5634a911a8d4b1a6c86d8a048d3703a435246958d2a27f434d86a5941a1a8e39286f123a11a6e0748563140a036c5014695a3162834074894714090f3e31083ce8453113c50185e50d261de4054845f045218bc50340e98dfa283407489fb0d230f0408b40e981d2283233ec04b020119e644782808cdf160456a466980622eda320c675005513de3bf84f68c6f100c59e411b823630e230dc3e5239d13e6332865f09f10416948915702091866998802a8a4b424423c891f0481102e280903a84d70da439a420584d618645ef802b0db6102c469845f21921de49c84093808e11e432d812707ca081476780931daa4c02224cd290055102e20d8863107a3fc436d802b034218645ef82251a521744145845f16320b54901878d1c1e19ec22486f7054a102c5eb933d07822e92205c86110c61b6c2d4877902de2f0c292840b0265) (ReplayFast.packedGroup 6 0x1be4012801d002e008c07d81ff09ea0fcc0b1838701d6087c06d8dc6843f18ac29a8025003a008c0278f8f000a197c18385e3065a0a9a075c6f9004a007400b802301f607fc27a8479009e3e3c1e480050a3a197c18382bf10ca03ac2dd873082c707d40a58387002e1be4018836b054a0ee41e081630eaa019a0b1c38700620dac0a586f90a6a00941e0801d002e008c07d84f5054a0ee40ff8f8f20460b340ff91a0824f10040b1812683eb008c00e80251f11078e10f875a83c31504020827082bb05743af415fa14a4a8c2e3415d89ea1dd43169016824f39440b68efa81d30e5c79a40dfa6321234341852d096d033e8ee8464819b04dc009409380622efa03cc17f01be10b4033405b814e364425c91a913ad00be02d80cf005e479c1f2806500f215a4049845f1b7205340748cfb23dd024e067802f00b601948f380792586091a03cc0130ac2003a032d0c9044e05740669057024a132c0e78dd1100d016e067802f23ce0df401f855d03ba33741ea929b05b6316c66f913f16a500be02d80cf00ca158436f855d0e0221847f4802f00f2234c22f80931592083424780ee8127150407880dc80f32b4403c89da805f15742b08581005e328c52b8079906604a40878e6b005500be2c086df0e02218c41e8ff10aba15844698d2d0f3200f401782cf00f2227451a81e101aa296203cc1ef0dbe234c22f85410aba0efc03c80dd1e8e2eaa03cc6df11a6117c2a081270e02218c7f88d2d04b614e436886cd0d8e21840fa83710cbe4954119829f0675019602d81ef019e01e42e880650b021b6c469870108be218c43080930ad2430c1df926f1771024e4ba8977001e078406a8ccc80cb01e402d806500622a4a032c6db25a1016e02d806501262b6a032c5810126331a02dc065019e157402d8581012600fc4c3898903c2035467b405b80b6232c564828115c9016e049803f08de016c57d85912369024e049815580621042032c0cf00f215842ae80650b022be404989da80cb328c0328cf480f301e456f40cf82aa078c0af915f050e15841f2846f106636e40a6810f019e2d4467d83751e2641dc3118532850f291436f870110c611bc41987c71b72043c1ec415f8dfa15fc2b18559001e457c0af41e382aa1bf41928383024a1504143856303c50a1e36d845f11a611e4766415582aa10fc143855d066237bc816866527060bd20aac5ab05fe115c2d592e90122197c1f284dd1d9a3b3c0aa8cd488af379c2d58457094a1f6426e8cc519aa15bc9828d9f07d2304c62c83bb03b113762b0855d2302457c49444a58b560bfe8168795050e16042ae8983130224a406a938305fd11de01881d888af46e45ad444d8e4a196431f8ee2882734b4015441188f2011c33e841c880b043c6c943dd9a5a00c413180a683af075c28d9085058a0884743431380620f7216bc6e10f4d09b61eb83c9083106ce0d9826d0cbe14342a5427182021502136c65f0152001474783c907ae0b2c90c86fa847f3fa46cc41b3836227d428683c913e2278c0d988290f8a35ac22f90930a8106ce2528ce8836318fc0d880a913d21b9439a8f77067219841eb83c913ca16d44f141b18c7e4ada009c0131479066e2ec81b2802700c4053826d1446004c0cd86390bca226444b811308120dcc0d880ef0cca454420285ff20aa21e41a0823f04b61f1c4f392c920a2173401c80f28363066c2f28031014e044c1368a23002618e439286550362198433a86b114760aec77541b18caa1b9c1b990551d0616d412d887b06720b5c2c9934504e1066e00983d7007e174401880a70026226444b8a230822099c12f819b01de03cc1e48a1081e71994204915106e61b9c43c88810f8e20f442c850720a2192c22680f3085606c43a1419b8822096c5118031014e0c4c01f801307920d7c71c8a110cc210243738e831bea21e444082cf0f8e141c0cd9051085606c44e7441194460c4c01880a70026104407783c91c72199c5084411944600c4053803f0cca38bc3729083001d0c4e01f8031014e279c131826d243a288a136c3d7002703fc136831301de17cc1368a41007e106c2e882251bba33ec434825b13ce0fdc32c835f002649ac33a8a3a862709b45208313007e17446ee8cfb21ce096c5e389e6862709b452085e508361994873886910c23fb419c874d1fd20fec26a8a3724ea288c8a8811284db290444c8897139e09b407780d58836199487388690b063fb46f783130e9a035434b426d8062029c4e78a41083610444318a230b060da451b822f04d910464e783f9880e106a1ecc177014d0f1639384568763188c29840f58cae03d2144c91f05110df648f852a863b4df418e434b840a2fb2175c6890ac904360ac810c840f195c103405b8cae016a07ac72b01e904e6376813882e7195c0b9426d81b600fa0f1c559001d065638683b0822700fc07183c9032a078c20d85a90782218c3e38113014609a2089c1130836218c43488610fb21d347f4891701de104c7f693611aee10444a88c4f268203548744251a2f249c412d85cd100906560ca81e392e614aa0cac3c1022603bc20d886910c21d347f492cd082637bc34b85ad195647d4625411381b60f242f9847905ae096c8fb8fae81c700fc42a8937126a18d431c862501de303c604841b1c6221a43a680e31546106c434874d0cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c403785af085625943fc896083ef1bbc3928627014a0b741554103838e085411381c703ea0854378806b00de08ac755841903ee0f2c08581030aa908ae20783c9080624ca113c1bf102508562fe929283eb07d40e341f98dde38020f9c887112a0d0445841c780d2071c16982bd017a38d20f3c06b00de08520e6c06d00d601bc0f341c780da01bc79e81c70399079e4ac88f91342209c3d787b2839b01bc0368f3f0e3609b479b41c780da01bc79e8e630cc2130c79c81c70b623cea0e3c06d00e201bc4ac899d104e26e4327406980d2024432f84d30ef6009425040698122079c0e383f700d601bc6a980691072127a0e3c0911cc6071c8d1894e838f02440e681c683cf109c73487e103ea0734048806d00d63a7474f871b1d29073604883f7039a07e40f981d0839b024432f90a90b49071e035806f1d663abc38d8eaa838300c448741bd8e4e06f492c807100d601bc40080911aa607d46ac41bd8e4e01c4035806f037a200489c8d531bda460c26181e70b9106f60b18031037a1c9c1a841bd8e4e01ac03781c7121e12fc48988e31d1e06f449687b30f6a07340e08593014e24543c883c9121506f6034806d00d634dc28a9009037a0724113822b24ae3a6426b8e9b095a127471b41c7838e3a3c32b806f046623ac48285031201091e1e7863c8477239c11bc6e72419071e11b81c18e4e204c3bc81c7039607042e584c10f0108de2868648846701b4035806f122e05d470387dd021e098c0f48da904661ecc31c895a846718fc31c89ac8463229406d88b0842b1ecc8cc8dae82c70f5c0b141f59d4a09d20f1c19d1001058e0b181b991be16044c94163937e00c4497816313621e6442284eb122d058e9748907137e06e41fd816300e201bc018892f03c626c406d89c303ea1f141e0894d20a2043c409897f0dda37da0fac16303c626c406d89c300e201bc25387f883c701ac037857c8373058c93a835b120e058c93a833900e201ac037836913860bbc3d884a70ff226fa0b1c16307ae15fc4c941759006245a0b1c3d71349052e32d88d0829300c45cd40fb8d2203ea0a2c4d5005503ee07d8cfb006245b417940fb80621b6c38088611fd233ec0ec80d9a67a16ac6b840bf8e5a078c05f40d38e5a1cda04bc65705a1021e2c188ba80eb05dc0ec404b82262eda002d0db0ef200148049337010d001681980070ed60014025859f07ca01cc20c859d0bbe197c004921105d601d48b7831280eb1bd472e88130a5a47f499687fd00e9012e3bc84cb10261dac003852d0b8a05d42aa804b0dea19143314005800e177c32f800509a64044004865f09a6204c3bc80070a5a48a48958dcb0e1a262c32f876b000e14b430d841924220bac37a824d01b1021e00380050bbe1a2a025c4db0aa90076002801d1d824164012800706260f9471d852d0096047c0438be301a5021e994801d000e021c10a8f70810f14b429c876b010e403c34e9204810f025c00e80870ed640648099204812f41640258025000e01ec1894075800e001429686f5209a0e241259282809741643b580070a5a34ac3629033000621440fd92610aaa0f442c28d96804b001c1eb80250093106493240258ef24164409852d0de2114408f83d720c2001400e8049043e1c9c71e802517c63f3a00ec52d00ea204c095811f037e06e400e86f10ef23554228821f00522f8c38980d8803b4164003831306b6253c82c80070626204c0df835b037201d40028787088a1c4c00e811f0a5a186a00ed1c10615005600f801d0049001e3b5800705820054003809700961be4296877900460cba070c01500620c32011c2bf01350056003827b00960054070801d1026008c3bc40e1802a001428e865f00960f1c8d2873907be1a9c4c688130b82257c30140158a5a121c24485390e1e0f1c00280e1002a0f7c075c2c7013503860189221206603846e3852d000e412437c853b04de03ea070c52d000e4124386870f078e05144098279011e0c9c196894e800f03840a4852d0ed6197c3bc853b08f6060c00340e18ed6204c32f8e5d01c2001402d8779000f00141a6804b0a5a33f4228858709ea1a0c011870d07a248840038303065a371c0ff8278804714b469780f71726008a070c005069a012c37c852d02961de402680e108aa00a412a8f410062023a070d033076a000a06cc255236d025e6ef8e5d009614b40ca90751a5e176c002865d04fa0d341f98276811f008c098404b86fe0e141c3808f0cbe49540258301104600a409884590ef5023e04b8385070e023c039900c811f025c047838706fe14b406c8145102634f41e3813081b30e141bf8387000a14b43b5865f0c36247c09f898d1cbe0f7a04bc3850095023e1c2809700970014296865f011e4c84025813e812f1b3c002851d070e0e141bf80d9102617042df87ef012e04c206cc387070a001422080e101b200a2070d245046d036606c846908820e1401083010ef608d206cc385070e39143bc405b81ae0384033402580524424098402388de058c15d83c10df2009400e8017004603ec0b183f301d607fc0fa8535070e016c0bf823101b208d411d85bf20ea0e7c10fc0050a3903ae0a583870df2494202dc1f502c6052c37c83f3002e00c400e80250a6a008c07d84f504b60e1c22f83fb03fe03ac06b82c11f1e41d4093805a81d7) (ReplayFast.packedGroup 6 0x1d1a0c5c001031505d600084de82c7000417c414b80021d2200cc14b02c605d4018841b10c620f401585d10c56006411c8d3a82eb058c08e814b04c618ac00c841b10c620f45a482390701058e20d88611fd2218c7f8803102c600ac5d88d292056117c3bc800f0b222eaa0b1c41b10c6047413186570a2a05d41e0816282eb2d245a386750345058e32b835f1c1608bc330936118a1052e12d811d8062379c7f887c722f2104a086cb3322b22d6a081c263117e3cc2061c0c30416082463240c3944e083c52840c1979a2d8c67d8cf681530c8c1ca408b83a6419c7c0406f88fa0844402406b8dce3762034cb070cca2c1201dc01b050a299200dc00100d201bc5188a750062029c459801b1e9627dc0458a6d007601aa045c06f146201a400d83f10e5e0864365880480d700c4053806f146201a400d8f4b13ee29d42b3839501161f2c3e2837503d205ec176893b07c5006e4ef806914ea00c4053801b13ee022c03587cb0f8a07a425d817b22620fa402181ad04d2210c536406b80d600c41ec401b8cbe01bc51883ef00d6277c034872f086614740ce8a5b031e359410e801b00b501ae4ef806900de28c43978a750062029c459810f008e20cc536806b13ee0fbc32f8fef0a3a4c8452d805b07e90256048924a80d300c4053837500de28c4397809507de3fbc054810f14ea01a4536825b236502a60378a310e5e02541f78031014e096c53a806914da0e4c3e584b31fde46fa04ac06914da29d412d8031014e27dc04a83950f9612cc1ee4095806201a44fb8a6d14ea029c459806b800200ea034c25b00d602543e587c503d205ec0348031014e0dd453a806f146227dc04582ed07d2489c178833907f606a493a89de812b096c0189179014d01ae12d8031014e385c0378a3100d6021e1f781950b7901ae4fb883f14ea036c53b933100d50206000841480e319646b9920501021aba037c06f01860fdc0188345014d01be0378a7714b601c453680db045101c64fb8031014e098c90e8a7480df29d401880a700de01c44fb8567068213b2038c06f14da29d452d858109f2277a037ca5b00de4ba4060406f93ee1a4c53a8a5b21b6293c173811d091d01b608781d280d74b340214069821e0a22000c00100d201b4037841b10c61f644134069800201a438086db000101a6034886307821f64018891700da01bc1f5890a80d301a44758031038d01a6034800100d61c0436f800712a501ae0e0838b1266000416b87db037501a643187d9006206ea000c00102c6021c44a803100e223ac487806f00d6025408a90d906fa256a000c071000201a401888e280d3000404a807100d201b40358087110e082408a81b70f1e0db444f83c911cd021e1ed8068800301a41ed80a9012a00042c188a0800302a401880010206021c0ec4103812a0824054806900da01ac08a81b70f1e0db444f8583079224f2054c06902060f6c05483c9112102a6034806b015201bc081810d0f66143431e823f0f610436086814b07b608c20a5c06b00de0802086c3c907b62242081c0a9012a01a4036806b00de082408a81e721b206dc3c7836d113e040c1e480db1285040e1e4894a815301a41e48031097e0254034890b07b6029c10481e7125a18fc054891503ae04dc489855f0c7e043204ac001020600040b188c300e222dc034806b00de052c39288db0f661ec40bd8094829700040b1838b00e2078c0a5888280e305d40dc80710b02260a0ddc917121d01c60dc8071108a13ac2c0816300da01bc413895680e301a4393807100de06ec329824700e201bc3fc8653137a18f43778627207906ee2c0898e837300040ba88cd037612f40dc41bb80d21c9c00088c903c601b4038882b043e23120dcc7df012905d600085830afe2322081c03111750256000816300da01bc41388c280d306e4000c1630002259c018892f00d2241c036806f122e05d470387d9021e096c3f38f8080d300040b1896700da01c4035806f006224bc48b8e070fba096c13181e9097626c43d989c31bca20544df400182c606f41e480690206070c20c85df00da01c4035806f104e100c2758f451f223ae444081bf03763b947af80011f5a1c846e886d9247d0006000893d0afe24e2000c06d00de209c3ed8593080606843738379012a00042d7840c838725642bf8956820701b408185870792070c4999171231e3f820e1c0310792040c2c3806d00de070c11b890a838701a408185870792073420c8dbf00d201b4035806f241a100c70386e30dce3a5412d82630c7a24f426389430386189c6c041cd80da01bc11d41c7921e01b403781751c0e098c087825b1b4e256a0e1c40303e5040e034806d00d601bc0e381f5020637cc75781c303ee25640e688270e4a23a43ee899909761e644ce41f7820601bc0fa806d03ee1b9490683c900de08520fbc06f020607d40e3806b1d5e06fc0fb881312a5085620c8933081e3e520fbc069020601bc036920d08061b8c31e81f703e5040e034806d00de040c31e821511f223ac2c6882711de1f7425d8227120a1c9431380a4844f01c403787f91201085611581030c7a01a4036806b00de0f9c3ee81e9097608540e6899d0f320bc47978998842b040c31e822b00da01bc1f387d90fce1f7425d81f7042907ce036806f07ce1f643f3921f0852084c1ed81f2842b)) (q (ReplayFast.packedGroup 6 0x11c37180ef0cd6097485e8dbd00d621e402a8291105a020422580f9007a06a2089c6a30031038e023801901c6044c1be8725007e18fc1ed80130332029400741998b9e103c1b986e303fa0c5c09b87d10ea226a43e387d9105a22042cc8f31113e1d74294892504be0c6c33a930a8227038c2fe80ef04ba21e43e38177021e204c2a640e3808e038c077811300321b8c1e483db07ae38e40098bef1ec619841bb89251ace080c43c8aa307ee1412089cf6b0031038e023801901c62c7c9a18403025e044a071c66b0d2617f4000801901c606641fb87190d1238541e4801907ae3d8a0ccc1351805038e00c87270e5206648938007001e2ad433586e301c60ddc56585b721a5066600c87290e2a4ba401f84f9068a3142025c3411dc1011e023801900620f245c3837500320f2401882e306fa00fc0d28b870b9e1b8c025838e808f011c1be803f006200648ae83d71731012e3e587c5074612cc29191450b85011e018837d007e173c081864106fa00fc20486e31d06355c20b887905ca1f6495e40018cbe012c01f8047000200c45cc8b0d08060664077834108521f9c41e81b480971c5c00c870f21ee03bc023800100622e64586802b05aa0d048a783c9170d0006000804a83331c5c38788390031000632f804700022cbc62880d586ea45da000c70f00321c5c000883901dd000632f80d511da2d242e88665026a2c7c1b98000826b0f2400c40e3a3ea003444040d584c606ea042c66b010900068a8840920aa035443c888104ce097c3e3850725e6000206ad15123fe2062025c65b007d011e1eb8019809600c402380d5007e106c4318ff10032104c0158d29007a106c4318ff11a52117c4308fe910d21d3441e8779001e066410680ee8033012c06a803f044a106c436850710c23fa4434874d10c620f43e38ff1008e35b412d8267026a038c00e800f00320f0407781cd033334a4332913b091e0662071c04b01aa00fc36d8cfb0836218c7f8886101c62d220e6c46b18a104d636d841b10c63fc4430813501c62b4209ac6db0836218c7f888610b02328c071cd290ba24b3a06ac04b008e03542f281710225035606d80ef0062244401580e301aa2a42071c0310056036c07780e30e5e0fc411683b281c700c49748b0d0056036c077913f1731011e09a80470742044c01881d90afe2eaa023c135007e012c00483cd01c61b84380886310d221843e3874d1fd2011c2f980ef02e205160a28358808f090c849804682cb4b8412d84aa826b012c112841b10da141c434874d10c61f1c7f88031039a03bc0f1865f000e00bc09a8165195a00ac12d858315a202442358e0518a1078e20d88611fd221a43a680fb169213545a141cd809603ec95d804b044a106c43088630062001c007802f0dbe059412d81cd195a160c6d68ad0839b20f47f8828b1a521744967824283873bf410181c18806119a025c04b0cd1055e4028479050609cc64e85dc80970dd41b38ad50096055c62a80ef080602745a6853d1981055e361804b01de0f345db837502ae2d340e085e5198209fc08941c1969a012c077803f04c645e43e584bb256233020abd2e902ad012e0e1804b169a329c0188bb70382036c2938cb118aa073456a818f041e4b920e6c5f30383329c9278031176e012c5a68ca7038231542fd809d0cdd07060258b4d07de0d8c1e180130e5600fc6608031176e012c5a68659012e19841248ad524d604543e581768097012c3968ca70afe16046588a7d15a9012e0188bb718aa012c01f82630381071e33080968097070c1d080310bca012a0e1cca7075e036c92741c1a43a33020dfc5090f76172427981c909a506f61ea803a8373173c2eb8d1c834f3f1c7e8857b1e99062e1f883b72559050619483348127204c0ee408ba2f20762043c08719b6024c4be81a6810f0504524818b0086106c43187c7010e31740188bbf012645e40bb825b021e04540458adc82830f1c0a0418b8792050660b808718ba00c45df80930282334c11280430e4e131456e800d110218a42c385c7040617d40d583e08283305c0438c5d081200c45df81410c523fdc1ab4141810e3174049887911021f1c283900b20962b72049c09319b605040188bbf16aa098c1e48c1719c617440438c5d1e6a1f1c3f387c51fd246141d389490b5e062a0a0c09319b62d54021803119f62efa049cb55012605045248b55037200c40de8bbe837300c45df808718ba036c1e48cd3037e305a0a0cb5507b6024e02181b90125021e1eb8043010e1a4466d4087808600c45df81b916aa05040438cd28283010c0a08cdb0382305c18e8093222a09920e0c14119b6010c0e08b5503720eec5df41c1a5d2496a0a0c043012616a407d8b5507de0d6c2d4841b10c61f6407d8b5523ee096c0a08a4d059e2b743ce818f1991062e4bc86290812252474184e5085203440ef8315031506fe1b981bf071e0e4479a825b021e369c66d41bf84261f1c3f38948837b06f41eb8c5c837b06f412d8263083a336a0decce503770d043fd41b992fa06e420d88630f8e028e0518292837306e40b88c1683732b7446a841b10c61f1c06d8ce522f2106c436850712fa096c08c9381100a292428f83c115ba44f462e41b78b9e106c43484b51b3503ce0ec8d1109da2dba000c00101e5035600080d4835300043f841958002) (q (ReplayFast.packedGroup 6 0x49a2028c3c118de100c006805116ca027400c4051803231bc131921d1a05006e00d8cf908f2003400d8cf9132a090400d8cf90cb6426a00dc00d00362d94023c031179e0dd4040401b89f2340a00cc031179d003606180cd001a03746138373008e01446828aed00360154681801919f2031c2e88b65000a333c37680df021e41443e383fd04a61f9c88640df8a761504291845f0c0100660c3801881bb0f1c00c40cd87b6006201fc4090f8a1f1c7f487e7007e18a2061c031003200341ed8bce80a300641e3801907b6006c02a800d008e309c804805107ca40642ef401b808e006400683db18dd006600c801b02aa294a00dc055001a006400d8727008e289c01880a7018628540668a5901ba098c81790550672071a06ec019019a296400680550362006a066c031008e00640538a27001a015400d89d3018e023c0d940c38032003402a83c90035003620d886d008e006406e800d019a030a006ca27001a274a06ec0c30062006405380cd878e07ba061c0310032030c5e48187014d030e36d80190186274c572811904b607aa061c0c30db611e420d886310c21f1c36082508187106c4368047001a319a00cc0550062056400c8001011f00a41d282ac81070df460f40198032020c02380c318de082404781150be9030e2b486db003241e4047c0310032011c5ce8083179e1b6c2b4870310da141c92f401981062bb436d80310ad21c0c43187c7152a056400c88130ef23974087808f0185006602a80cd0b52020c57686db006215a438188631fe2231c54a801907622b946b6855104be099c83d83610222058a066c08315da15a40668ad715da2b9c00c83a100aa16a436d870310d212d443187c700622a5406e8ae508b6181c18f8245052a0d3c3d040dd80aa036c5758dfd15d100660188a9501ba0062066c08315da1b6c01885690e06218c3e38a95092a0564409836b021e030e8288aa6810701540418813092a14342a6408380aa125401881590a1a15ac37883c901bd01560188a9701060f2407c80ef00aa2b8c55389d306e6102427883ed01c5015606680f9008e030c077808300aa389473286a3230103e61ed808281df011c55c4083808e2ae40418cf315c600c41fc81d8810700c4850808304b642bc8bc87c70fce1f147f48d33243e16cc6b84083a15e10742c18019083621847f48ae501f62a04003933b15ad0066023801903de307a02ac2f5008e2ae40188a9701de160c0418aed00aa2a9c07c83db13a636d427840f995ae35341ed89d280ab03bc2c18055010703bc2c1840301061e4c5738ad7267a158c242800081df00c40ec804718ca2b8c67880ef183a101c20d83c919e503be006888122a233ba071cdb515ad01561e48aec809b2d8467d8cf4808f0f041eb804d215e01540238029000101561eb804d008e000407890ae808f011c02683d700aa33e401880e307de340c32f8f2b0f96102c0de40e387ae011c026805519f22d940188bcf04c6309c373837315da103c85e85e91b2212e43e8846308c206b40d5818d075236cc86c4055808e01341eb8031184e061c01d840b0f8a3fa4966825d00850136026803100aa038c0b88a9681c72a9c066c583183901560268031019a000402a8a9501bb05c455340cd901211d420e905d07aa040202ac04d0db600c402a8b8b21b630442ae9079030e285202ac04d006205c486d8bb90aba4c1c20780a7067e21d2026c1ef00622f2460f8ae51b1604541ea8a52808f0f5c02680471a0a07bc67b4047809a01540f78047271e33b2023c04700aa01340f78c1f15ca362c08a8c4914a50156026804707ae2bb46138cf9019a01541ea803b022a103c18c82cf030a0b0413540cd87ae2d946138373010345dc681405587ae42ba026c3d7009a341406d90ae809b011c02681711849013602380db02ca048a023c03107ae2f345e781ef179200c406d8a96807b0df4663402981ba20ca00cc3a10011004e68380fb16d10006018801907ae0002007c6e5081e216a000c001001e0062000c03d189e004c00c80010e4e00f401486c70db21bcc29d8c09021e102482887c50f8e3fa43f38721007f46b4215402980020064009803d207a00a4201803f013a2d1a01fc019008e18e401f40478032004c13187fb1c3e0d040774029807a2b3c2c08ca08027006401e8bb1001f1434000c13500320f5c000908b1895000600c928700260004565803106ba38940234001802625bc943840900320154000803106ba003c01288130ef20ac45a1811f009a114407780290eae00fc3179086801f4a1c00c801300620d741b98081034225b402a8001001e038c3e380cd1e6216e401f40e388121f443f38879206e238409c84290c523a0c18f80d10b2e0652066d2870032004c018835d0102080c3e387d91e6a2d0c1fb81c08103004c943840900aa006421587e70fd21f1c2c9803106ba0dcc8288f31103240dc087825b051e0204409819b007d020600c8f35168600741ed80cd001d004e94380810026084c204805508561f947f48e6501c603bc8a8858b1945038e158801881030f6c00c406b8426399202ac03d195600f42bf8ca0808f0f6c009403d807a038c0188135170d00f61be840f06f2038c02386e3003200fc01e8055001e00c41ed8b0d002638e409b8661075647fc4924055807e044c01ec5cf081e) (ReplayFast.packedGroup 6 0x6248b8404d822e2c9c8d383f1045a01bc61a4049822e012201ec117007a012600d80191852106c6c58861021e3fa44098ec51fc100f601e8047845a1cbc1f7865f012a49640488f7124464314889813e807b006c01e865f001a05f40ce818f00ae4aa201ec11715562be41b9841b10c621847f487d90db6003469c8fe1081e4af432385788037045c1e6800100362f7c01e804706b2140430b802a808f0f3400d811717be1cbc02383f1045a0ecc0154047879a045c15a403d8ad20f5405340358b02003200dc3cd0002006c2b48563014e31240ec401b879a045c00d8b8f162a00ac195906a80370f3400d80258032076200dc3cd0e5a045c5c783630732025a00cc57f001b013400c83db004a13ec00c80490036319c01e8001006a31b4280800d18ca2e8c1f2875e804b012400d802518da00641ed8035806a1a8c00c4035808e006c0248bf3144e315c09b803d0002157c0188b9d06e6006401a850d016100d6023801b00922fcc2368c64804b0064024801b18ce00f4000845318d2009462b8035144e157c317850d18ca168487c8fd0804b012400d8c67001b012400d8019001a4184012877910262e74599845f080901261eb8018807b00641e48019007a00340128019007a0f5c00d8bf3010a319c599848518d200c48ae8b9c807b006c00c800d007a42141eb8c690092289c7b48dd316fe13ec2c38d5f18d901260ac8019007a0f5c00d8c57210a1c9c1e4864317e6057c09b80830a361dbc0248f2d03ad012602482208107006c6348c6d0cd61a24791403d80320f5c023801b18ae31945f98035042e289a00dc031003600f4041408587a60062041c37d179100f6018803c80ab074491e8306807b006c01e8047171500f602a803d003600c45e68b11005601ae1bc827e80ab00f400d800d00622f3427c802a807f1994015403d807e056401e86e7003218fc7bb87350cc20ce42da40498286248201ec0190036108c01884e30d4600f201fc01b006a03fa01ec5a9003600c4053868f00d5006e00d803587b6006200dc03500aa00f400d821304c6493201ec055003600fc1b9840909e20fb401e403f808e020a00dc01b008e020c00d805500320dcc20480490e4e00fc3079051007b043c409803c80930df4676401b80360064393803504c6021402483c900320ac470f8c210d8e173c29d8539021e117c2f58394809300d400c8727010a011c2868048810b00fc79a4049806a30940428c20803700d402a82630716006400681a101160dd43e28fe90f9e05ec1e4801b183900d601a800d003a00641e48049016e2604662800d006a0fdc02a8423183a02bc1b9813711c226a43e887510b2604142cc87c711021fa48288e83085210ac0878175040605a42a080ed00163c6a05bc0490846003401a83f700aa084c02380b718220dcc20484f10f92043c12d809101ca293205bc21303b500d6024842300322d6c08680b7006a39941e48b22816f0124211810d1026043c2fa40498032012405b8b6301824d4c5a740c18092011c591840906e60064393860f00a902de02480471646102405b8b5d003204bc2868b5e8093011c00c8727001a108c0249258816f006400680b70e4e030470186cb15e5030605b8055008e2c8c1b98b230812006439383d30c1e0f3c1a48b4e816f015402380b716462d6c1b9840909e20fb40878813169d015602a89eb14ae26cc1be8a5280ab1094006404d809a1494006404d8c720062023c3c900330064060805501f6013420d88631fe234a422f883d0cda011a02ac047001a17cc060804d05aa006402a8c67006239f45e440c1801a030c00c841b10c61f1c02380c1018e00c400c841b10c23fa4023805517922e7406d8efd1ae20bcc2d9933c818f0034061804d0032106c431883d1fe21b6c14540c380aa2ccc00c8efd083621b4283919b01a223cc4308fe91ae2077c023869326c20c54026867b0295013606380c3003201340a940c7808e17cc00640c380aa00c4635800d07ee0d1401540c1a2f20d4c0bb40b7a5d20032023c00d008e4ba406080470032106c431883d1fe20034018802b016e207c5e440c180320034061804680db1f643e38051a2f205dc12d806c808f01440608047018e2d8400c841b10c63fc45ae8d2908be1744066c7c710c21b0436d9270818f006402a8cfb18ce44fc67a4047808e006420d88630f8e45e40604047808e0032060c051003201540188b9d005644fc58840b788262f22028c05100622f32028c019071601440604081883621b428388611fd2218c3ec8ff31cfa3bf46b8919b26c2079418d80d109ca451a02ac03100aa02045e480b700320034061c41b1cd647dc431810f04b61f640e940b780aa02045ae80550102006467a841b10c61f6498283c1183d0206348801880df106c43187d91cd60d0c1f4405580aa014600c8051001901560068055006217cc5e640558032106c4308fe910d21d34006803100aa01bc12d91f70289015600c800d00620fc4397822d076600ac028d1f7008f096c037401b8dce103c7f0800f22e21c7c05b83aa8033003400d8d05003217cc67c4019801a0144613805518de011c5b284c5003101560288c27081e0de400d8d050cae00343968ffb1a06174402a8b65260a1f6c1e6858f179d0156396865707e21c640488beb06c64394124821b0586)))) (q (q (ReplayFast.packedGroup 6 0x68c33080f48027005400082391bce3fc4009807f08be0602009c0310472106c4308fe90026017458540138bca00342bf8f75002502060448f0280ff34a486b405d81b2017202fc40300bd01f620d886310c23fa403e811d04c61f64006858106ea29ec21e923280fb00c420d88631fe21124018841b10c23fa422f807d001a16043bc80639f462a4a02fc0c90a2e363a02bc0150011013612f80808093499421a80910315003e85b804d0936015c61c840f190208b41f8872f00920dd428287d107aa00ec0078ce11d7e172c3bc84cb01f90136024800d08464bf41ba805f19c20eb4372872110f21f64026920080bf108c97e849b013a204c08781970631015e1e08c80809b065c64084030b022bf404e804980622f82022c40f188500a66948b7516e237f45a94027801a18442384017804231840068657002e1c944aa857f18b21454356402186fa316c0188b9b00422cc41318375127e317a010c02106fa316c62c8583156e13e462f4021802e0f24010850d010d00861be8c5b0baa04ba00bc0311736318c735801718b600842e88c5e8043043c63186db00622e6c20d8863002e316c010838d1d45008663180311ada2e6a00bcc630836218c3e380311736008400b8a250232096c054402198c6005c51289550042009c62d402198c6008443187d90f8e00c45cd8cfb00a22cc2013c125235e04642f881568043106c6314017802e316c37e8020802f106c43187c7002e255401880a3173500860a48c63002e317c20d85d110c63fc441e85e91a5234b44498b30802f2adc0188b9b022a39aa00ac031002e005483886c722fd005e00a83d720e21b1c23780212192190c3858e3d002a41c4363801707ae11bc01086430e161c54389852f00ae10643b585a1001a1b4436684c9004e0a840fc8483005212a476e877b0d420b3412d801906ba0f1425c856f0aea3eb2014c46f20e214bc8e484ce804f005483886c70c861c2c389846f0ed614bc18284a925b9008600a83db002a41c423781e107ae005c3b58d010a5e0034010862d004e15fc0624027846a049a010c643060900560188029002e00840138225002a0cda019cfe1185100a632d8029002a11bc29c883304e21b446a040299066043c01080170ed6009c014801906ea440483b4029906604a40108015152d009e00a90af004300540788028802b479c2378541085e04b4087846f2192003400b876b002a0894024401588de432401d8033025a1dac00b854300c6168400a8027021e3404006814d1d9e07140268ef900be393c0b68020806711bc864812d0ed6005c2a180630b42043c680800d092a0114026803300bf0b2c7904045805e0112019c1a11c9e3c54019807f1d16071426384cd01963c642a7805e80c711bc86480170a220c4a024cf1327161c0c0248862809b013401d401588de005492a84c88043011400c88491a2230c4689827f16dd0056095812d08de432400b8717099200840cf8014809b15fc18740498afe1f1c03a4045844a3b141128705086e218c43087c71fd205dc87e802a8083399c7ac81611e11005e1e38031008211bc022801704e101160208031106611bc0318131008a0122020d1e70ed611bc03180410836218c3ec87c70032495401881d900ea022c087825b0a7e46bc0e986c70da21b54767808d1a8e0a7c12c82d3216a02e402683b880830f1c0188041011e0f24857404187824e0c237854123ce0f24398876b0b42483c031800d0106072c38c86cd053a051c2a290b1058a01047d48e3281074bb4031c65f07921c4c1a880630cb642dc03183c9001a00c432f871306a2195c2a2857f16de076413183c101e60d0463c406380c6196c32f871306a2195c237841b10d21d3404186f7054a0f0404280fb012a14fc00686d10afe18746858bdd18e1025632f871306a2021407d80310836218c3e3865b021e05dc85540858cbe1c4c1a8803108362184431865b08de1dac042800d0afe07645b38b510ba23652042c01916d5020e32f80310cb6021432f871306a2195c32d83c9006211bc3b583c10105018e1e080630cae197c38983510ed618c41e480310cb611bc0418085810a00ac5bc8f7516e502163b5865b0cbe195c3898351083621847f48085010e004c09e8b7a810b106c4308fe90ed602145a98b6722a62dd2042c019036e2db2041c41b10c2218c07d814f010631ec5d08c7d0bae49ba041c0fb029e106c436850710d21d3443088630106021400991b11a2d02162eb8e5324de0d2a041c0fb083621b428388690e9a01be68d91b11a11018e31886570cb60f24018804300de0f04031808300563a141a5408386ea020c6b18d1c81070dd474291771a3d018e6408063191501be32f83c900de0f0459e406f8cbe0f2431880430e260e843b592df0dd20d445b780311636196c0dc846f084601bc2c18a8b219200ec83187e724de1f92037c65f079218da031c0d5174d015e237876b00c6144c16f841e809b3aec0a840419e661a240c180411d7600c415b8481002a484c39d92d6809319dc989403d88e613a4881400986fa002200dd049073d002600483d50036045c000803d0ad2024c50c810f1b1500f6024801b007a0f5408b906b009a361c087881310c2202c006858100ae2b6c6a889d680af006c01e804920d6218c0268d87021e1f641f8822d039e) (q (ReplayFast.packedGroup 6 0xac1ba88c1011202840288069013d00de01b804300fe436c3bc800908be00346b58581105202242538179001d01fe021800f001a160405e8549005100de054865f001a160401b807f011a4c9c0288e0b0faa499203fc00d0b020054021837d00120c849a5825d017a0384013407d8dce143a03bc0e9009d01ce2bf806280bb033c0004055a38e0762028c3c100a20f341f788af06c61cb432c80550d160f5402e8851013210d487f405d8006139c7c6922080ab014405440218cb20084048801d07ee10940ec80a3080617bc0ed933b0672080c43c87d900a90086028801f80320252007c01f004201fc2018035001e021200fc02100fe100c00f807d00ba008403f917509f601cc0049033207d01ce00f807d004201fc02e834108521f9c2f48152803f007c006857f00ee4a6c00a80730cae1cac0b98d3701ae0a6c0e44073802a000494d803b0abe05cc69b8073038a204a007c09d02a50026004800e80d30024034403b801200ea062c009089d030e004811a8183002427b40bd80121dfa05bc0090bc1010e004804280a7002402940b580124892058c0091c3500de0048036815f002490b40ab801242ca054c009215d029e0048930814700245e24095801231e2049c0091919023e0048af6811b0024583408980122a2a042c0091609020e0048ba6810300245cb407f8012322a03ec0091a4d01de0048d1080e70024675406f80122e0a031c00916dd017e0048b3c80bb00245c0405b8012242202bc0091a25013e0048c30809b0024622404580122b1201fc00916b100be0048b1a8057002454f402980122b82013c0091565008600480310056007c010822d0782310c02283f10a0a21e473b90648043002400c8d10803f002416c401380122e0c3328b80802300fc1a5400986fa106c4308fe910c61f6400480570062004c69a80210569002600483f70cbe0244008894f05760c22008c04d00120fdc32f82db004e11ec00a8011010a293402d80ea80230024047802708d211ec00882550a6e0ef2008c077240d0026047802708d211ec00a8009003e484c0178029057a093c16990b504ae02e405e92c5077234bc0084029802a0024013847b08d2007c909837d0836218c41e87c700ae00c40098029017202f47c7804f021e047c29b817701ee00ac58a8bdb05aa44c2027c01500260df4000802f0126204c0048029054602f405c801f004e11a4264853b1a96042c00691c90582169c0d3402f802a0f1c0044029802a0024013847b08d2007c909804d0836218c3e38029005e45e40bb825b021e45043958657053e041c12c86cb01ea0bdc91b81be805f14541be80570062004c02f8ba0805301341be841b10c23fa443187d90f8e015c0188013005200bc63f807f040900a6027802708be0df400a8009083621a425a88630f8e3fc4018801316e62c548bc817704b6043c08388130051013e00f84c8805f007c1be841b10c620f402b803100264d7c5d08c7d266200bc63d401f809a009c23d837d002a106c436850710c61f1c02b80310026007c03b8073015602d44ae892311fa1174486804f06de019c0bb88a7135e059c174402f802a0024013847b08d2484c0268057054a00347ae802f1a5e4b04819815a805f023c1be80150012106c4308057005e04cc02e404d86fa004c006804d0afe3422026c37d0026003403180570836218c3ec803100de15fc0268d0706ea0fa42b98d8280df020c00e808d0019018e02b837d0026005420d886d0a0e21a43a688630fb21624000800d00c600740448081012a15fc0378c71132e342c5b384ff00fa09841f482d51b5e0b243d94081801a018c044825b20b20df4009801500120a9402b802708d211ec20d886d0a0e18ac24491c90102019c16683390afe466c638409580ae00c4026408f804e11a400a8dc5001102361be8013055d009e3bc802701070034031c37d0026015c20d88611fd2218c3ec808d0afe00846384027a5ce0054000818106fa0054000801321920774041802706fa004c02b8b370062018c58a4027a1920df400a800100260774004841b10c2015c018935f1742005c444810f0a7e003401386c70daa47a463d408396ea0df4041408d86fa106c4308fe900ae00c40098ba11f462ef2044c41b10c61f1c018801901150216160802280df015c20d886d0a0e21a43a6801316e601bc63e408380ae00c40098205247231fa02bc3c100ad01ee395809680c7106c43187c710c23fa43ec807e80bb004c91c8c5a80a3012403d401380ba089420d88630f8e1f64009805100c6106c4318ff10bce117c066805c80c700342c0841b10c23fa443187d90ba20f040108ac080bb089420d88631fe200c4209825b107a00ac00985d11a52117c2e98691001a106c4308fe90b02001c0318a8e809b15fc17940138d22004a010cff31ae215bc0064013809a106c431883d0026008401881b50409013667d8021809a00c4585841b10c61f1c0bb810f0026218459d800d1026008402e85d1167101360188013083621847f4804d040a100c36d8789005501f619e83fe809b106c4308fe910c61f643e3804d00fa01fe77e81c31ae2080c38a924880bb1b7c1bd404d8026106c4308fe910c601743e380310db6100c06c878905e623dc026808a80bb03645b6401380fa379c32b8031002603ec2f485150056) (ReplayFast.packedGroup 6 0xce3858002805f1c24001402d8e4e000a015c707000500a63778002804f1c940014017801e005a011c00f083100860078234803f1c4c239401d80020a5a00dc50d0005004e1ed800280230f24001400f87ae000a004c5910b162912002c62f00070df400280090026000a004c00f003e004c00d80090022000401880a3005e02d404286e5008600746fa401f802a004c00f80310022000404180a303b202d499d858d006e21e443d87d90b2a35f4900401f88fe009a009c0110026007c1c58009001e008c01084f9008d008e004800d136601ca009c02b003e00240008403005200fc37280230672003c016806f00261e241bb812110f2080c38b8504805b01ec11784b080530024131802880570054000865f012211ca00fc0150022000400b801f005a0b6c036803b101a0114015402d803e00441ba8001002e0054004805f00ca098c01d838f008a1f14405802b8a8e003200fc011003d00a690e800e804b1b9403f8720804701fc09d401d8c564d6200dc0110062100c04140118082000400680ab078200442bf804f1fc2160443c808f0fb201248b892bd03120b3c7b8894f08864962008c3c1001a00442bf8057009e018c035800e80230f0400583650012195c008819f0c560da4412800f0cc21a143438005017e0fec30a401180a20064031400b8002005414b4007855600f426740038062009a000c01b0066006c012801b000a000400d80070582008c00180d30625000e01891890002436c00d825b102600242f6883109b2043c1ca80848003006c019801b002a0004001800721b613ec018800b002200a400e80090a5a00ac22f853f021e416c2e8800e805700a400e805301d2012c026402980de012c031401d83b2012c1a54011a21e0042005c01b004a016a001c01b004a006c86d805b0e5a000427d80070a5a0da432b860b0d72000c315800507e21d6c17b81410841000e3968051087610d43b08035000601c410d40038ec200d411e400180360014000801b21b60054003852d003a41643e68029005a26d43bc802b09961304005852100b2389c17d800308823fe202cc3f1007607546aa90cf1c9210c40388108805b001c82c80588053195c28c806700521f4c1894029813608f4355807103e2086a000c02d0036001400d803121b6007402d83f1002a001c01d80090a5a00047be8dcd059649dc73080691ef202dc0148375127e003a034c3f1086a3d4415981611dfd00061f887cd00e201a47068fb5000249dc6d0406980e2030c1f8800910a2019c14c800f24ee125c058400187e2108c01d80091c1a3ed415c927705960b1c7c18e6d1f3a4b6c1888001229a1efc034834680e3103c061406984c600a202dc00700b3006c189405383b201dc0314033803a0012016d059000a006e409852d22420f9429c80070de20f6c0188e1f002a436c1eb802d0aaa372c0fd90cf026202cc05c80ad01760074903836f00ce168c910801b054218bc166402d87ca016c29691210de20f6c70f801521b613d434180530c5e1c2c386802d003a481c5c9801b054248b4199868c805b1bc41f2805b000e0f6c00a86830b0e14b489085390062387c08790db07ae01642e686130832117c019802d046a3d9c14682a9145d00ce03a87cb0f8a12cc7f485e7006501868328bf480b7001c37880150e4e40f4302935680a702cc2d24007a1b6001a012d0590009001e01883c91026043c37c80070a5a0024002811f0256014c00785d100b600943bc92c108be11a49098d2910621364030804302ee00ba030cdc102b613bc7c740258012204c0878005001e1744003805320b200ec012905b00c6459402f405b80b6416c053402f801e00bc04180af0c8215b2029c00d1026001408f80610afe014a030c3f10ef24b041168ead099642240e84047818a00c4049809d069501061ea801180d23b242c3804100620f5c038872f00d20fc40239275001e0fec0ff82e124ee086400480610026156c0084061801e42ec39192810169010639780611d7e0f5c0028061044602ec1ad8369067200c41eb803b00e216a40d083f1001e3ccc91783c1058e0b148e68105013616f400485d1002a122c2238079008202d41ba83910f961f1425d8fe90746192c38e84e10aee05ba03cc0110026098c03c406186aa0f5c040850900fa0f5c04084f500c10216014802e810306bc002407f8b22003203ed0bf000901e6007801109da004a038c10f0a820e74034c3d70009016640980a50e1a4aba000c0590001012e2808000808b157c00040378aae000201ac01500f100ae1168498804f00d41a580510106100c01586610cb20014013870d001a15fc0ec801d0a2a024404b80a32396382421c87d6805700d41a58051010600ac004801903b21cac20180051b1a385400784af059e14544a7869f00e1009e1718027000900d6007802b001213e4002402ba5d20012014c011001e17e4040800f069600a41e080828053012c20186bd0a79009e0178d8d0041001601a8027011a001401b80a90c5609ac39a83390181009e1be8009006a0014014800f006200ac1ba91770112197c372807d0242009c20183c100890016054800d0b02436c004877908be003c03f8005008a0224201816b0c2a00ac0348a09040d01fe0548037001a1604819800f21b600243bc845f1026043c37a83cd09a2))) (q (ReplayFast.packedGroup 4 0x4003801718261b9c01881d919ae002400d800f0f123352004ccd71826005c04391f50026003c5224007802a002400f8007006600a400e401f800200ac00f85390d9a1b547d8401f80021282001c04d000e0004250931700050036274804a80130024005c0050015002601f8477007e008c1c5801f001a0024010818f0322064c2c880251f6e3d947d988790f8e022c03a803902d2154c35440218b223d22004c03f000e00040c48009021e46bc2a0853b006e042c25180bb0915007e00085a0800f0054003400985fa0152003c013000e035c000801e800f00ec008800100264e64010802f005a0f940039117001a1d7c17d8127073600240228fbc800f00b40138713000d00ee000802d004e1c4c01e4021805e00b40138001000a004c023804300b9006e009800100360064522400f86e621e443d88810f8e164c283839124e62062002c005002200a4019802d0026008401d812d001d00ee0148033005a004c000803b235e0054245400f805a0034101810f0afe076403a804100aa1f142fa856f1fd2003a021c02d0042035c0bf8042809b00b42e3404b8002124c3a09316801f003c030400382ba000a024c44d0005011e0078490808b003c2cd4043801e07b2020c00f01cd00fe88280028077003c8fd40379b9e000a01ac2b10005) (q (ReplayFast.packedGroup 1 0xc01f4001802a0004002801c8003000400380030011001e01a800d000300040188007007e304c0ec800906fa00d466880870b9e040c0248b508013) (ReplayFast.packedGroup 0 0x22006400080410016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37913 : (runProg 6 (evenMask 217) (s37913,get4 s37913 0) p37913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,(R Z4791 u109 109),Z754,Z754⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2631,(R Z6520 u108 108),Z2631,Z2631⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z905 84),(R Z4929 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1794 99),Z5641,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u63 Z2843 63),Z6889,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4239 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,Z5049,Z1123,Z1123⟩,⟨Z2047,(R (R Z5832 u109 109) u117 117),Z2047,Z2047⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7211 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4621 u109 109),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u121 Z1270 121),(R Z5308 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6184,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3427,Z7567,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z788,Z4811,Z788,Z788⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5483 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2694,(R Z6668 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z313 7),Z4023,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z947 84),Z4953,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1845 99),(R Z5682 u109 109),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2913,Z6934,Z2913,Z2913⟩⟩,⟨⟨(R u106 Z476 106),Z4291,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1149 7),Z5213,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2081,(R Z5863 u117 117),Z2081,Z2081⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7290 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4663,Z652,Z652⟩,⟨Z1341,Z5346,Z1341,Z1341⟩,⟨(R (R Z2448 u109 109) u127 127),Z6272,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3500,Z7704,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),Z4847,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u92 Z1651 92),(R Z5503 u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u84 Z2711 84),Z6731,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4987 u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u102 Z1951 102),(R Z5703 u117 117),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2947 57),(R (R Z7032 u52 52) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,Z4345,Z517,Z517⟩,⟨Z1197,(R Z5250 u109 109),Z1197,Z1197⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6016 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3324,(R Z7349 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z684,(R Z4716 u117 117),Z684,Z684⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5386 u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2500,Z6348,Z2500,Z2500⟩,⟨Z3548,(R Z7810 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3858,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z881,(R Z4885 u117 117),Z881,Z881⟩,⟨Z1715,Z5622,Z1715,Z1715⟩,⟨Z2825,Z6801,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5027,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5805,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z7114 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,(R Z4455 u117 117),Z551,Z551⟩,⟨Z1222,(R (R Z5288 u109 109) u117 117),Z1222,Z1222⟩,⟨Z2252,Z6100,Z2252,Z2252⟩,⟨Z3375,Z7456,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4768,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u29 Z1461 29),Z5406,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3703,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z770,(R Z4795 u117 117),Z770,Z770⟩,⟨(R u63 Z1560 63),Z5449,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u99 Z2642 99),Z6572,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u102 Z288 102),Z3984,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z909,Z4934,Z909,Z909⟩,⟨(R u99 Z1808 99),(R Z5647 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6913 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1127,Z5193,Z1127,Z1127⟩,⟨(R u102 Z2058 102),(R Z5839 u117 117),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u92 Z3115 92),Z7237,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z599,(R Z4627 u109 109),Z599,Z599⟩,⟨(R Z1282 u93 93),Z5318,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2402,Z6212,Z2402,Z2402⟩,⟨Z3443,(R Z7623 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3775,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z798,Z4831,Z798,Z798⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2698,Z6688,Z2698,Z2698⟩⟩,⟨⟨(R u7 Z317 7),Z4031,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z961,Z4959,Z961,Z961⟩,⟨(R u99 Z1851 99),Z5687,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2921,Z6971,Z2921,Z2921⟩⟩,⟨⟨(R u106 Z482 106),(R Z4299 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1165 71),Z5217,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5956,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),Z7296,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,Z4675,Z657,Z657⟩,⟨(R Z1363 u28 28),Z5354,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z6288 u52 52),Z2454,Z2454⟩,⟨Z3517,(R Z7730 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4871,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5590 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6750,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R Z4091 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1015 84),(R Z4994 u109 109),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1962 102),(R Z5791 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2957 121),Z7041,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z529,(R Z4356 u117 117),Z529,Z529⟩,⟨(R Z1204 u20 20),(R Z5254 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2212,Z6036,Z2212,Z2212⟩,⟨Z3331,Z7367,Z3331,Z3331⟩⟩,⟨⟨Z692,Z4735,Z692,Z692⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5391 u109 109),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2504 u110 110),Z6368,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3566,(R Z7839 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨(R Z885 u20 20),(R Z4890 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5627 u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2829,Z6830,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z370 71),Z4196,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1082,(R (R Z5032 u109 109) u117 117),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5811 u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3032 57),(R (R Z7168 u52 52) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z559,Z4477,Z559,Z559⟩,⟨(R u84 Z1226 84),Z5293,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2262,Z6116,Z2262,Z2262⟩,⟨Z3382,(R Z7475 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4775,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5412 u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6460,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z775,Z4801,Z775,Z775⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5473 u109 109),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u99 Z2649 99),Z6592,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u102 Z293 102),Z3991,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z932,Z4940,Z932,Z932⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5673,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z443,Z4265,Z443,Z443⟩,⟨(R u7 Z1135 7),(R Z5200 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2068 102),(R Z5848 u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3199 126),(R Z7263 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4636 u109 109) u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5322,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2413 63),(R Z6228 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,Z7654,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z805,Z4836,Z805,Z805⟩,⟨(R u92 Z1633 92),Z5492,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u84 Z2702 84),(R Z6704 u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z322 71),Z4039,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z4963,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨Z2926,(R Z6980 u52 52),Z2926,Z2926⟩⟩,⟨⟨Z487,Z4308,Z487,Z487⟩,⟨(R u71 Z1172 71),Z5238,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5972,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3315 u127 127),Z7320,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u46 Z665 46),Z4687,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 Z1369 92),Z5358,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2459,Z6304,Z2459,Z2459⟩,⟨Z3527,(R Z7787 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z4876 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5594 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6762 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u29 Z1025 29),(R Z4998 u117 117),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5796,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u67 67),Z4421,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u84 Z1209 84),Z5278,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 Z2232 99),Z6052,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3339,Z7406,Z3339,Z3339⟩⟩,⟨⟨(R Z702 u110 110),Z4742,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5397,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2512 57),(R Z6396 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R (R Z7849 u52 52) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),Z4896,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1750 102),Z5632,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2833 63),Z6855,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5037,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5820 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z7190,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4495,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨(R u46 Z2300 46),Z6136,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3388,(R Z7486 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4779,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1542 126),Z5434,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2596,(R Z6480 u108 108),Z2596,Z2596⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z4807,Z782,Z782⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5477 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u99 Z2658 99),Z6628,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z304 7),Z4003,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z941 u20 20),Z4946,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,Z5677,Z1831,Z1831⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6927,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4284 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1143 7),Z5205,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2072 102),Z5855,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7280,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4651,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1317 92),Z5340,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u63 Z2420 63),Z6244,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3489,Z7659,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z809,Z4843,Z809,Z809⟩,⟨Z1640,Z5497,Z1640,Z1640⟩,⟨(R u84 Z2707 84),Z6717,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4056,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4983 u109 109),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z1894 u38 38),Z5696,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2930,Z7003,Z2930,Z2930⟩⟩,⟨⟨Z512,(R Z4339 u109 109),Z512,Z512⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5988,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3320,Z7338,Z3320,Z3320⟩⟩,⟨⟨Z679,Z4703,Z679,Z679⟩,⟨Z1393,(R Z5382 u109 109),Z1393,Z1393⟩,⟨Z2472,Z6332,Z2472,Z2472⟩,⟨Z3534,(R (R Z7792 u52 52) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,⟨Z859,(R Z4880 u109 109),Z859,Z859⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5618,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 Z2813 126),(R Z6789 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4108 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z5022,Z1046,Z1046⟩,⟨Z1977,Z5800,Z1977,Z1977⟩,⟨Z3018,Z7083,Z3018,Z3018⟩⟩,⟨⟨Z546,Z4443,Z546,Z546⟩,⟨Z1217,Z5283,Z1217,Z1217⟩,⟨Z2248,Z6080,Z2248,Z2248⟩,⟨Z3353,Z7433,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4746,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1439 92),Z5401,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z901 84),Z4922,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5636,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2838,(R Z6876 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z405 1),Z4227,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1108,(R Z5043 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5826 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z7199,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u92 Z575 92),Z4601,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5303 u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2308,Z6168,Z2308,Z2308⟩,⟨Z3417,Z7534,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),Z4784,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1547 u93 93),Z5438,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2611 u122 122),Z6500,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z4792,Z758,Z758⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5446 u109 109),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6524,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3958 u117 117),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z906 84),Z4930,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1797 99),(R Z5643 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2848,Z6892,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R Z4240 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1124,(R Z5051 u117 117),Z1124,Z1124⟩,⟨(R Z2052 u38 38),(R (R Z5833 u109 109) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7223 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4623 u109 109),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u121 Z1271 121),Z5310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6188,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,Z7600,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z794,Z4826,Z794,Z794⟩,⟨Z1606,(R (R Z5484 u109 109) u117 117),Z1606,Z1606⟩,⟨Z2695,Z6672,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z314 7),Z4024,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z948 84),Z4954,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1847 99),(R (R Z5683 u109 109) u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2914,(R Z6942 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z478,Z4292,Z478,Z478⟩,⟨(R u71 Z1158 71),(R Z5214 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5864 u117 117),Z2083,Z2083⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7292 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,Z4665,Z653,Z653⟩,⟨Z1355,(R Z5348 u117 117),Z1355,Z1355⟩,⟨(R (R Z2450 u109 109) u127 127),Z6276,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3501,(R Z7719 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4868 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,(R Z5504 u117 117),Z1652,Z1652⟩,⟨(R u84 Z2712 84),Z6733,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1012 84),Z4988,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1954 102),Z5705,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7033 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z518,Z4347,Z518,Z518⟩,⟨Z1198,Z5251,Z1198,Z1198⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨Z3325,(R Z7351 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z686,Z4723,Z686,Z686⟩,⟨(R u92 Z1426 92),Z5387,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6352,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3550,(R (R Z7813 u52 52) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3859,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z882,Z4886,Z882,Z882⟩,⟨Z1728,Z5623,Z1728,Z1728⟩,⟨Z2826,(R Z6802 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),Z4191,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R Z5029 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5807 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7119,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z553,(R Z4456 u117 117),Z553,Z553⟩,⟨Z1223,(R Z5289 u109 109),Z1223,Z1223⟩,⟨Z2259,Z6104,Z2259,Z2259⟩,⟨Z3376,(R Z7457 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4769,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5408 u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z6444 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z4796,Z771,Z771⟩,⟨(R u63 Z1563 63),(R Z5450 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u99 Z2645 99),Z6580,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u102 Z289 102),Z3985,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z910,Z4935,Z910,Z910⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5648 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6914,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4255,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1128,Z5195,Z1128,Z1128⟩,⟨(R u102 Z2059 102),Z5840,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7244 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u29 Z602 29),(R Z4631 u109 109),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1288,(R Z5319 u109 109),Z1288,Z1288⟩,⟨(R u63 Z2404 63),Z6216,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,(R (R Z7628 u52 52) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨Z799,Z4832,Z799,Z799⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2699 84),(R Z6692 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4033 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z969 u67 67),Z4960,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1857,Z5688,Z1857,Z1857⟩,⟨Z2923,Z6973,Z2923,Z2923⟩⟩,⟨⟨(R u106 Z484 106),(R Z4300 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1167 71),(R Z5218 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2105 u42 42),Z5960,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3304 126),(R Z7303 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4681,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1364 u28 28),(R Z5355 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2455 46),Z6292,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3519,(R Z7783 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R Z4872 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),Z5591,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6755,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4092 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4995,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u102 Z1963 102),(R (R Z5792 u109 109) u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2958 121),Z7044,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z535,Z4359,Z535,Z535⟩,⟨(R Z1205 u20 20),Z5255,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u35 35),Z6040,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3333,(R Z7388 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z695,Z4736,Z695,Z695⟩,⟨(R u92 Z1430 92),(R (R Z5393 u109 109) u117 117),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6380,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3568,(R (R Z7844 u52 52) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z886 u20 20),Z4891,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1744 102),(R (R Z5628 u109 109) u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u63 Z2830 63),Z6838,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z386,Z4203,Z386,Z386⟩,⟨Z1088,(R Z5033 u109 109),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5812 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z7176,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z561,Z4479,Z561,Z561⟩,⟨(R u84 Z1227 84),(R Z5294 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2296 46),Z6120,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3384,(R Z7481 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4776 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5413 u117 117),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6464,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,Z4804,Z777,Z777⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5474,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u99 Z2651 99),(R Z6596 u52 52),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z294,Z3992,Z294,Z294⟩,⟨Z935,Z4943,Z935,Z935⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5674,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2878,Z6921,Z2878,Z2878⟩⟩,⟨⟨Z446,Z4267,Z446,Z446⟩,⟨(R u7 Z1137 7),Z5201,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2069 102),Z5850,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3201 126),(R Z7268 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4643 u109 109),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5323 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u63 Z2415 63),Z6232,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3470,(R Z7656 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z806,Z4840,Z806,Z806⟩,⟨(R u92 Z1637 92),Z5494,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2703,Z6708,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z324 71),Z4041,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1000 84),Z4964,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1885,Z5693,Z1885,Z1885⟩,⟨Z2927,Z6981,Z2927,Z2927⟩⟩,⟨⟨Z493,Z4319,Z493,Z493⟩,⟨(R u71 Z1174 71),(R Z5239 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z7328 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z667 46),(R Z4693 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u92 Z1372 92),(R Z5359 u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2461,Z6308,Z2461,Z2461⟩,⟨Z3528,Z7788,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z4877 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5595,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),(R Z6775 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4103,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1027,Z4999,Z1027,Z1027⟩,⟨(R (R u102 Z1974 102) u110 110),Z5797,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2962 121),Z7057,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4435,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1212,Z5279,Z1212,Z1212⟩,⟨(R u99 Z2233 99),Z6056,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3341,(R Z7407 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z703 u110 110),(R Z4743 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5398,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u57 Z2515 57),Z6400,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R (R Z7851 u52 52) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),(R Z4898 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1751 102),Z5633,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 Z2834 63),(R Z6861 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4221 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5038 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5821 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7193,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4508,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u57 Z1239 57),(R Z5299 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2302 46),Z6148,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3412,Z7489,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),(R Z4780 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),(R Z5435 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2607 u122 122),Z6484,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,Z4808,Z783,Z783⟩,⟨(R (R Z1602 u93 93) u127 127),Z5479,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u99 Z2659 99),Z6656,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z308 7),Z4004,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z942 u20 20),(R Z4948 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6928 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z470 106),Z4285,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1145 7),Z5206,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2073,(R Z5857 u117 117),Z2073,Z2073⟩,⟨(R u63 Z3231 63),(R Z7283 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4655,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u92 Z1326 92),Z5343,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2423,Z6248,Z2423,Z2423⟩,⟨Z3491,(R (R Z7683 u52 52) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,Z4844,Z810,Z810⟩,⟨(R u92 Z1644 92),(R Z5499 u117 117),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u84 Z2708 84),Z6719,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4059,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4984,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1895 u38 38),(R Z5698 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2939 57),(R Z7005 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,(R Z4340 u109 109),Z514,Z514⟩,⟨Z1184,Z5244,Z1184,Z1184⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5996,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3321,(R Z7339 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4709 u117 117),Z680,Z680⟩,⟨(R u92 Z1421 92),Z5383,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2488,(R Z6336 u108 108),Z2488,Z2488⟩,⟨Z3545,(R Z7793 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3837,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z864,(R Z4881 u109 109),Z864,Z864⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5619,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6791 u52 52),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4111,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1072 u117 117),Z5023,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z5802,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7095,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z547,Z4447,Z547,Z547⟩,⟨(R u84 Z1219 84),(R Z5285 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2249,Z6084,Z2249,Z2249⟩,⟨Z3357,(R Z7440 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),(R Z4747 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5403,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u121 Z2541 121),Z6428,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u84 Z902 84),Z4924,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5638,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2839 63),(R (R Z6879 u52 52) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4228,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1110,Z5044,Z1110,Z1110⟩,⟨Z2030,(R (R Z5828 u109 109) u117 117),Z2030,Z2030⟩,⟨(R Z3069 u127 127),(R Z7200 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z577,Z4603,Z577,Z577⟩,⟨(R u57 Z1250 57),Z5304,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,Z6172,Z2310,Z2310⟩,⟨Z3422,Z7538,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),Z4786,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5439 u117 117),Z1553,Z1553⟩,⟨(R Z2612 u122 122),Z6504,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,Z4793,Z761,Z761⟩,⟨Z1558,Z5447,Z1558,Z1558⟩,⟨(R Z2635 u52 52),(R Z6528 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3976,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z907,Z4931,Z907,Z907⟩,⟨(R u99 Z1799 99),Z5644,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2857,Z6901,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4243,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1125,(R Z5052 u117 117),Z1125,Z1125⟩,⟨(R Z2054 u38 38),(R Z5835 u109 109),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7227,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4624 u109 109),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u121 Z1276 121),Z5314,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6192,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3437,(R Z7603 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z4829,Z796,Z796⟩,⟨Z1614,(R Z5485 u109 109),Z1614,Z1614⟩,⟨(R u84 Z2696 84),Z6680,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z315 7),Z4027,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z952 84),Z4957,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1848 99),(R Z5684 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2916,Z6959,Z2916,Z2916⟩⟩,⟨⟨(R u106 Z479 106),Z4295,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u71 Z1161 71),Z5215,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3301 126),Z7293,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨Z1358,Z5349,Z1358,Z1358⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6280 u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,(R Z7723 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),Z4869,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1656,Z5506,Z1656,Z1656⟩,⟨Z2713,(R Z6744 u108 108),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z336 7),Z4087,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4989,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z1957 102),(R Z5789 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2954 121),Z7037,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨Z1202,Z5252,Z1202,Z1202⟩,⟨Z2196,(R Z6024 u52 52),Z2196,Z2196⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨(R u92 Z1427 92),Z5388,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6356,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3563,(R Z7833 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3860,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z883,Z4887,Z883,Z883⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5625 u109 109),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u63 Z2827 63),Z6818,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4192,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,(R Z5030 u109 109),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5808,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7139,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z555,Z4459,Z555,Z555⟩,⟨Z1224,(R Z5290 u109 109),Z1224,Z1224⟩,⟨Z2260,Z6108,Z2260,Z2260⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4771,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5409,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2560,Z6448,Z2560,Z2560⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,Z4797,Z772,Z772⟩,⟨(R u29 Z1564 29),Z5451,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2646,Z6584,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z291 102),Z3987,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z915,Z4937,Z915,Z915⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5650,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6917,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z436,Z4256,Z436,Z436⟩,⟨Z1129,Z5196,Z1129,Z1129⟩,⟨Z2061,Z5841,Z2061,Z2061⟩,⟨(R u126 Z3195 126),(R Z7261 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u29 Z605 29),(R (R Z4633 u109 109) u117 117),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1296,Z5320,Z1296,Z1296⟩,⟨(R u63 Z2407 63),(R Z6220 u108 108),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3446,Z7634,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,(R Z4834 u117 117),Z800,Z800⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5490 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2700,(R (R Z6696 u52 52) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z320 71),(R Z4035 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),Z4961,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1860,(R Z5689 u117 117),Z1860,Z1860⟩,⟨Z2924,(R Z6978 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u106 Z485 106),Z4303,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z1169 71),Z5220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5964,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3305 126),Z7308,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u46 Z661 46),Z4683,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1365 u28 28),Z5356,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2456 46),Z6296,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3521,Z7784,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4873,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1677 1),Z5592,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6760 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4095,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1019 84),Z4996,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1966 102),(R Z5793 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2959 121),(R Z7049 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z538,Z4363,Z538,Z538⟩,⟨Z1206,Z5256,Z1206,Z1206⟩,⟨(R Z2214 u35 35),Z6044,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3335,(R (R Z7393 u52 52) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z700 u110 110),Z4738,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5394 u109 109),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2507,Z6384,Z2507,Z2507⟩,⟨Z3570,(R Z7845 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),Z4892,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1746 106),(R Z5629 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2831,Z6851,Z2831,Z2831⟩⟩,⟨⟨Z387,Z4205,Z387,Z387⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5034 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z5817 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z7184 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z564,Z4485,Z564,Z564⟩,⟨Z1228,Z5295,Z1228,Z1228⟩,⟨(R u46 Z2297 46),Z6124,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3385,(R (R Z7484 u52 52) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4777,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1539 126),Z5415,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6472,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,(R Z4805 u109 109),Z779,Z779⟩,⟨(R u63 Z1571 63),Z5475,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u99 Z2655 99),Z6600,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z302 7),Z3999,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z938 u20 20),(R Z4944 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨Z2888,Z6923,Z2888,Z2888⟩⟩,⟨⟨Z452,Z4279,Z452,Z452⟩,⟨(R u7 Z1139 7),Z5202,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2070 102),(R Z5853 u117 117),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3203 126),Z7269,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,(R Z4644 u109 109),Z621,Z621⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5324,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2417 63),Z6236,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3471,Z7657,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z807,(R Z4841 u109 109),Z807,Z807⟩,⟨(R u92 Z1638 92),(R Z5495 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u84 Z2705 84),(R Z6712 u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z325 71),Z4044,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4979,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1888,(R Z5694 u117 117),Z1888,Z1888⟩,⟨Z2928,Z6983,Z2928,Z2928⟩⟩,⟨⟨Z499,Z4321,Z499,Z499⟩,⟨(R u71 Z1175 71),Z5240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7332,Z3318,Z3318⟩⟩,⟨⟨(R u46 Z670 46),(R Z4695 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u92 Z1373 92),Z5360,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2463,Z6316,Z2463,Z2463⟩,⟨Z3530,(R Z7789 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z4878 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),Z6779,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4105 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1032 29),Z5000,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5798 u117 117),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2963 121),Z7070,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u67 67),Z4436,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u84 Z1213 84),Z5280,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2238 u108 108),Z6060,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z7419 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z704 u110 110),Z4744,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5399 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u57 Z2516 57),Z6404,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,(R Z7852 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z897,(R Z4899 u117 117),Z897,Z897⟩,⟨(R u106 Z1752 106),(R Z5634 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2836 63),(R Z6870 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4224 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,Z5039,Z1103,Z1103⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5824 u109 109) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3058 121),Z7197,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z573,(R Z4589 u109 109),Z573,Z573⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5300,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u46 Z2304 46),Z6152,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,Z7503,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),Z4781,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),Z5436,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2608 u122 122),(R Z6488 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3742,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R Z4809 u117 117),Z785,Z785⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5481 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2661,(R Z6660 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z309 7),(R Z4017 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z943,Z4949,Z943,Z943⟩,⟨Z1836,(R Z5680 u109 109),Z1836,Z1836⟩,⟨Z2910,Z6929,Z2910,Z2910⟩⟩,⟨⟨Z472,Z4287,Z472,Z472⟩,⟨(R u7 Z1146 7),Z5209,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z5858 u117 117),Z2074,Z2074⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7285 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4659 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u92 Z1328 92),(R Z5344 u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2432,Z6252,Z2432,Z2432⟩,⟨Z3495,Z7700,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R Z4845 u117 117),Z811,Z811⟩,⟨Z1646,Z5500,Z1646,Z1646⟩,⟨Z2709,Z6720,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1008 84),Z4985,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z5699,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z7007 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z515,Z4343,Z515,Z515⟩,⟨Z1191,Z5245,Z1191,Z1191⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6008,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3322,Z7340,Z3322,Z3322⟩⟩,⟨⟨Z681,(R Z4711 u117 117),Z681,Z681⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5384,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2489,Z6340,Z2489,Z2489⟩,⟨Z3546,(R Z7794 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z163,Z3841,Z163,Z163⟩,⟨Z871,Z4883,Z871,Z871⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5620,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2816 126),Z6794,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4113,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5024,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5803 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z7107,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,Z4448,Z548,Z548⟩,⟨(R u84 Z1220 84),(R Z5286 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2250,Z6092,Z2250,Z2250⟩,⟨Z3372,(R Z7442 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4748,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1443 92),(R Z5404 u117 117),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u121 Z2542 121),Z6432,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3594⟩⟩,⟨⟨⟨Z268,Z3884,Z268,Z268⟩,⟨(R u84 Z903 84),Z4925,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1757 102),(R Z5639 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2840 63),Z6884,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4232,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨Z2035,(R Z5829 u109 109),Z2035,Z2035⟩,⟨Z3071,Z7203,Z3071,Z3071⟩⟩,⟨⟨(R u92 Z580 92),Z4604,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5305,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2321 u61 61),Z6176,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R Z7559 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),Z4787,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u29 Z1554 29),Z5440,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z764,Z4794,Z764,Z764⟩,⟨Z1559,Z5448,Z1559,Z1559⟩,⟨(R (R Z2637 u35 35) u52 52),Z6532,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,⟨Z908,(R Z4933 u117 117),Z908,Z908⟩,⟨(R u99 Z1805 99),Z5645,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2858,Z6905,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),Z4247,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1126,Z5054,Z1126,Z1126⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨(R u92 Z3106 92),(R Z7234 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4625 u109 109),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1277 121),Z5315,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3441,Z7604,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,(R Z4830 u109 109),Z797,Z797⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5486 u109 109),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2697,(R Z6684 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z316 7),Z4028,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z958,(R Z4958 u109 109),Z958,Z958⟩,⟨(R u99 Z1850 99),(R Z5685 u109 109),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2920,(R Z6969 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u106 Z481 106),(R Z4297 u117 117),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1163 71),Z5216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R Z5869 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),Z7295,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z656 46),Z4668,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1361,Z5350,Z1361,Z1361⟩,⟨(R (R Z2453 u109 109) u127 127),Z6284,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3505,(R (R Z7728 u52 52) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z4870,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5589,Z1659,Z1659⟩,⟨Z2732,Z6749,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z337 7),(R Z4089 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4993,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u102 Z1960 102),(R Z5790 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z526,(R Z4355 u117 117),Z526,Z526⟩,⟨(R Z1203 u20 20),Z5253,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u35 35),Z6028,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3327,(R Z7366 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z690,Z4734,Z690,Z690⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5390 u109 109),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6360,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3564,(R (R Z7838 u52 52) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3861,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z884,Z4889,Z884,Z884⟩,⟨(R u106 Z1740 106),(R Z5626 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2828,Z6828,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z369 71),Z4195,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,(R Z5031 u109 109),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z5809,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7143 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z557,Z4463,Z557,Z557⟩,⟨(R u84 Z1225 84),Z5292,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2261,Z6112,Z2261,Z2261⟩,⟨Z3380,(R Z7459 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4772,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5410,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6452,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,Z4800,Z774,Z774⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5452,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u99 Z2647 99),(R Z6588 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u102 Z292 102),Z3988,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z917,Z4939,Z917,Z917⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5672 u109 109),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2876 u127 127),Z6918,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z440,Z4263,Z440,Z440⟩,⟨(R u7 Z1132 7),Z5199,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2067 102),Z5845,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z3197 126),Z7262,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u29 Z609 29),(R (R Z4635 u109 109) u117 117),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5321,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2411 63),Z6224,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3454,(R Z7641 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z803,Z4835,Z803,Z803⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5491,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2701 84),(R Z6700 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4036 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4962 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1870 u108 108),Z5690,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2925,Z6979,Z2925,Z2925⟩⟩,⟨⟨(R u106 Z486 106),Z4307,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1171 71),Z5235,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5968,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3306 126),Z7309,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,Z4684,Z663,Z663⟩,⟨(R u92 Z1368 92),Z5357,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u46 Z2458 46),Z6300,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3522,(R Z7785 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4874,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1678 1),Z5593,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6761,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4096,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5794 u109 109),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2960 121),Z7054,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z540 u67 67),Z4364,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1207 u20 20),(R Z5277 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u99 Z2226 99),Z6048,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3337,(R Z7394 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z701 u110 110),Z4739,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 Z1432 92),(R Z5395 u109 109),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7846 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),(R Z4894 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5630 u109 109),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2832,(R Z6852 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),Z4219,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5036,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5819 u109 109) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3046 121),Z7188,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4488,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1232,Z5296,Z1232,Z1232⟩,⟨(R u46 Z2299 46),Z6128,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3386,(R Z7485 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4778,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2589,Z6476,Z2589,Z2589⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z4806,Z780,Z780⟩,⟨(R Z1600 u93 93),Z5476,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u99 Z2656 99),Z6620,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z303 7),Z4001,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z940 u20 20),Z4945,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,(R Z5676 u117 117),Z1829,Z1829⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6926,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z461,(R Z4283 u109 109),Z461,Z461⟩,⟨(R u7 Z1141 7),(R Z5204 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2071 102),Z5854,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3208 126),(R Z7270 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z626,Z4649,Z626,Z626⟩,⟨(R u92 Z1315 92),Z5325,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u63 Z2418 63),Z6240,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3472,(R Z7658 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4842,Z808,Z808⟩,⟨(R u92 Z1639 92),Z5496,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2706,Z6715,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z326 71),Z4055,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4982,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1893 u38 38),Z5695,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2929,(R Z6990 u52 52),Z2929,Z2929⟩⟩,⟨⟨Z503,Z4323,Z503,Z503⟩,⟨Z1177,Z5241,Z1177,Z1177⟩,⟨(R u106 Z2171 106),Z5984,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩,⟨⟨(R Z673 u30 30),Z4699,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨(R u46 Z2469 46),Z6328,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3531,(R Z7791 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R u65 Z856 65),(R (R Z4879 u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5617 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6784,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4107 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1038 29),(R Z5021 u109 109),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5799,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7078 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4439 u109 109),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u84 Z1215 84),(R Z5281 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2247,Z6068,Z2247,Z2247⟩,⟨Z3352,(R Z7430 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4745,Z705,Z705⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5400,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2518 57),Z6408,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z899,Z4901,Z899,Z899⟩,⟨(R u106 Z1753 106),Z5635,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2837,(R Z6874 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z402 1),Z4225,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5825 u109 109),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3059 121),(R Z7198 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,(R Z4591 u109 109),Z574,Z574⟩,⟨(R u57 Z1245 57),Z5301,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,Z6160,Z2306,Z2306⟩,⟨Z3415,(R Z7510 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z4782,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u122 122),Z6492,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3743,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z787,Z4810,Z787,Z787⟩,⟨(R Z1604 u127 127),(R Z5482 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2693,Z6664,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z311 7),(R Z4020 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z945 84),Z4950,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1841 u35 35) u52 52),(R Z5681 u109 109),(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,⟨Z2911,Z6931,Z2911,Z2911⟩⟩,⟨⟨(R u106 Z473 106),Z4288,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1148 7),Z5210,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7288 u52 52) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4660 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1339 u122 122),Z5345,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2434,Z6260,Z2434,Z2434⟩,⟨Z3498,(R Z7703 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z4846,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u92 Z1649 92),Z5501,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u84 Z2710 84),(R Z6727 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4064,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4986,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5702 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R Z7023 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z516,Z4344,Z516,Z516⟩,⟨Z1196,Z5249,Z1196,Z1196⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6012,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3323,Z7342,Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4715 u117 117),Z683,Z683⟩,⟨(R u92 Z1423 92),Z5385,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2490,(R Z6344 u52 52),Z2490,Z2490⟩,⟨Z3547,(R Z7796 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z873,Z4884,Z873,Z873⟩,⟨Z1712,(R Z5621 u117 117),Z1712,Z1712⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6795,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z5804,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z7109,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z550,Z4451,Z550,Z550⟩,⟨(R u84 Z1221 84),(R Z5287 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2251,(R Z6096 u52 52),Z2251,Z2251⟩,⟨Z3373,Z7455,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4749,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u29 Z1458 29),Z5405,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u121 Z2547 121),(R Z6436 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3885,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z904 84),Z4928,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1758 106),Z5640,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2842 63),Z6885,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1116,(R Z5047 u117 117),Z1116,Z1116⟩,⟨Z2036,(R Z5830 u109 109),Z2036,Z2036⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7210,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z583,Z4615,Z583,Z583⟩,⟨(R u121 Z1265 121),(R Z5307 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6180,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3425,(R Z7563 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4790,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u29 Z1555 29),Z5441,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2626,Z6516,Z2626,Z2626⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37913 ok37913)
