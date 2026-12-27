import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33516 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 999890383721447462) (lf 90117)) (node (lf 56628540137507) (lf 7379562406379015110684) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874311) (lf 1144037459110920268) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 7305766414088694906892) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 10470088732) (lf 1071971072872398928) (lf 106507)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 1103486373048336416) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 108864000393286) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008900880974135340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644833497) (lf 855765302188163080) (lf 16644833497) (lf 16644833497)) (node (lf 14093884496544902398014) (lf 7305766419586253045782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506840682637) (lf 125353386082380) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 1144016568389828666) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 675621317361451020) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7453376406470775062560) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138823) (lf 3408225) (lf 8781541985277836836906) (lf 1138823)) (node (lf 102816082665643) (lf 1035913683047989276) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 1117019159478976598) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757368004680) (lf 1071933684510949388) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95118293049477) (lf 1026906483658555403) (lf 999903577860980798) (lf 95118293049477)) (node (lf 864788446912544912) (lf 16643981388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206729) (lf 1103490771766001706) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 936857584076980294) (lf 1728691) (lf 1728691))) (node (node (lf 5838921751) (lf 1026920777309929483) (lf 5838921751) (lf 5838921751)) (node (lf 105015911211163) (lf 8486340043499488362550) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 693629116385280008) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 136348502523990) (lf 6375858207) (lf 6375858207)) (node (lf 97322144410151951708749891) (lf 1026926274868248640) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961617) (lf 1071938084570775564) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 855785095276511268) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 7453376415266868084784) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 119858310889516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 855768601528352794) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695883) (lf 1105996) (lf 8191264204709729747014) (lf 1695883)) (node (lf 2523186) (lf 126459138850916) (lf 2523186) (lf 2523186)) (node (lf 186923151409220) (lf 1103492972131467326) (lf 186923151409220) (lf 186923151409220)) (node (lf 16712130791) (lf 6125039690877872898070) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1116994970222805003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 1035927976699068470) (lf 69823350956079) (lf 69823350956079)) (node (lf 761933) (lf 7969741112153366380552) (lf 761933) (lf 761933)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687))) (node (node (lf 105563922071696) (lf 1144037459715145824) (lf 105563922071696) (lf 105563922071696)) (node (lf 97926681079912863791333380) (lf 9371981922920320254016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 6125057699778824273932) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 8191246171619522560036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122439) (lf 3539321) (lf 972885284000301124) (lf 1122439)) (node (lf 3288719403) (lf 105565599039546) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947084) (lf 134700913033248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 855774099086491684) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 15435874315) (lf 8781587038866296668234) (lf 9731940489)) (node (lf 135802505339063) (lf 864785692227010604) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 1103512764146368586) (lf 6510288983) (lf 6510288983)) (node (lf 136905573990584) (lf 7674593214670058078230) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10478164982626875817996) (lf 1144019866924613643) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551833775) (lf 9371981917422762115126) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451407) (lf 8191237149027105013768) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 8781388857392947822624) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 8486511190180933402696) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134568224772871192612) (lf 7305676342096147333132) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162443) (lf 972878685722574886) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3490135) (lf 855785095679164458) (lf 548871)) (node (lf 10847144912193109417990) (lf 900805692481929244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 1144040757645852748) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 7969876222341210996748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 819740897712504843) (lf 122058139566174) (lf 1155211)) (node (lf 8781505959783715651750) (lf 13422477384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 134700912672800) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 122058139926622) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 837769595577647158) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150566939844758159404) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 972858892500008968) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 855766399552307222) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117414157133615939724) (lf 136347495530507) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 8412697184591615311930) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 747678911399510028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 7969903254934091546656) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3539297) (lf 855785096081817648) (lf 1204363)) (node (lf 12550791339) (lf 8412724189696705167388) (lf 12550791339) (lf 12550791339)) (node (lf 119310502125705) (lf 9150593986731289870426) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598295112) (lf 765694409957523478) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 774704907479523466) (lf 11543085067) (lf 891820485338775620) (lf 774704907479523466)) (node (lf 417827) (lf 15301640278) (lf 417827) (lf 417827)) (node (lf 1008921229322158224) (lf 1103490772168654896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 1071965572898340934) (lf 2023543) (lf 2023543))) (node (node (lf 12215050374) (lf 1144014370239397942) (lf 12215050374) (lf 12215050374)) (node (lf 846779546229620890) (lf 8265006136212335362102) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867162) (lf 7231844327605877866504) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 8781559988681230073878) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 139647305891926) (lf 4362346525) (lf 4362346525)) (node (lf 15235326147) (lf 981890277923536960) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764496) (lf 7453160222693544607756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522871) (lf 972878685588357156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 972874283515314224) (lf 11074084997)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 936823497538797576) (lf 13893198019) (lf 13893198019)) (node (lf 1648378493358686254) (lf 101165808386080) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 927837190414745734) (lf 704523) (lf 8191291226307494019142) (lf 927837190414745734)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1103490773510832196) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7969714098252183502870) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 900825487919087680) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 1008906378532274230) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853149) (lf 7969786148149640167432) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543))) (node (node (lf 123158188531856) (lf 1117019160485757030) (lf 123158188531856) (lf 123158188531856)) (node (lf 109964384813188) (lf 1008916274136842312) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859747) (lf 7969732107153134878732) (lf 1859747) (lf 1859747)) (node (lf 3522881) (lf 8781623046772594769956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3391869) (lf 936857586492899398) (lf 1122313)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 16443179156) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 101166211039270) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715081) (lf 17046757502) (lf 8781623070961850581072) (lf 10805715081)) (node (lf 105015642841255) (lf 9150449846254446313516) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 1103503968992739416) (lf 8120967257) (lf 8120967257)) (node (lf 1007725) (lf 7674611229068567592982) (lf 1007725) (lf 1007725))) (node (node (lf 88521223397517) (lf 981894678989979720) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287656622) (lf 8043645209526441345082) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 105785658228184424664121374) (lf 8191246156226359771144) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 828755800662294560) (lf 3391773) (lf 3391773))) (node (node (lf 6778298403) (lf 139648446742556) (lf 6778298403) (lf 6778298403)) (node (lf 127007486173379) (lf 123151745466444) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099004218327990436) (lf 765688909446594572) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 7231979452087373643814) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 972878685991010346) (lf 286739)) (node (lf 819750800901554310) (lf 1008892084881031196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 1117012562409111638) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071983720075411622) (lf 891789699013197836) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 900805696441352220) (lf 7453376422963449479230) (lf 1155085)) (node (lf 1369129474381430800) (lf 126457259802696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712209) (lf 1103503965503078436) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 891817189756682302) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 100060658843659) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 6493929528659879837704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243140798) (lf 7969876227838769135638) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846487) (lf 119852807929867) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 900825483691229248) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12986944728738600452128) (lf 855765302456598540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 7010510435711887654948) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3506533) (lf 972878686393663536) (lf 1597587)) (node (lf 26941055131685) (lf 9371972895929856196636) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 8486529217773582450784) (lf 119311039013001) (lf 119311039013001)) (node (lf 15235375275) (lf 936831195797913622) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 12483354682) (lf 7969930296323065118788) (lf 647199)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 134701986414640) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 999913476418420816) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959241) (lf 900822184887795723) (lf 5972959241) (lf 5972959241)) (node (lf 12685107357) (lf 900819986804178998) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 720650714149552136) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 8191327228716233981974) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 1117012562409111563) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 8265123235300205346880) (lf 14161633475) (lf 14161633475)) (node (lf 1013430876934635680) (lf 6272586616372495335436) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473723) (lf 7674701308757696561188) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 909831590682116158) (lf 13221601413)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 81373256704012) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 909815095591780384) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 14630871130) (lf 972886378143219782) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 8043600165833586163756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 1103503967650562116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161192) (lf 7010501420816051503126) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981870491076804746) (lf 981890277923356683) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691405495) (lf 8265123229802647207990) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034775) (lf 891813890416492552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7453376403172240179226) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 125357748953220) (lf 981894675970048072) (lf 125357748953220) (lf 125357748953220)) (node (lf 55531981545509) (lf 828753600296828940) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 7010555472807673069606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 1071965575314260038) (lf 110510650499205)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 134702523662358) (lf 5302214727) (lf 5302214727)) (node (lf 1949872) (lf 101166479474730) (lf 1949872) (lf 1949872))) (node (node (lf 14027071633) (lf 837764092583575563) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322663) (lf 8265042159511796252716) (lf 135802505322663) (lf 135802505322663)) (node (lf 991321) (lf 666609719791681544) (lf 991321) (lf 991321)) (node (lf 2007261) (lf 7453277321781414592534) (lf 2007261) (lf 2007261))) (node (node (lf 103914386186389) (lf 1035937874518523976) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441187619047604256) (lf 9150449853951027707962) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862875) (lf 909801898499457032) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 855785095008075808) (lf 3522845) (lf 3522845))) (node (node (lf 125905692565637) (lf 8043600157037493141532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 139646433149004) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616103) (lf 855785093665898508) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 855775195645329446) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3293535) (lf 7969849217236121141290) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1144000075715411996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1117015860944044118) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 8781559983183671934988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 85770967367708) (lf 7969903271426765963326) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 14630469708) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 1103500667102363686) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 891820488291565636) (lf 2023635) (lf 2023635))) (node (node (lf 10470203524) (lf 981884783653765174) (lf 10470203524) (lf 10470203524)) (node (lf 11585104751532957843482) (lf 837769591349788726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 8191029983444245594120) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 7969885235038023893014) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 123154631229526) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 936830095749414924) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391797) (lf 7010528450110397169700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3309929) (lf 7674701315354766327856) (lf 872488965)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 9372063005305799114848) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15168258218) (lf 720660612706992154) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187975) (lf 12885426187) (lf 8781623064364780814404) (lf 1187975)) (node (lf 12550824099) (lf 125359358771296) (lf 12550824099) (lf 12550824099)) (node (lf 6241804357) (lf 134704134553680) (lf 6241804357) (lf 6241804357)) (node (lf 7986798679) (lf 1071975468502990936) (lf 7986798679) (lf 7986798679))) (node (node (lf 153937533730824) (lf 981886979388424203) (lf 153937533730824) (lf 153937533730824)) (node (lf 1564735) (lf 100061330112566) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 7969732104954111623176) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 7453223280784909303834) (lf 3326221) (lf 3326221))) (node (node (lf 106113677893777) (lf 1035951068658057312) (lf 106113677893777) (lf 106113677893777)) (node (lf 5167980613) (lf 8486511185782886891584) (lf 5167980613) (lf 5167980613)) (node (lf 15504023779) (lf 8191048000041778364428) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 7305793448880598712356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3424633) (lf 104465953521726) (lf 73735)) (node (lf 846773498580123788) (lf 123157516910646) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928820162629) (lf 134702523580428) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 87970863185952) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 15033524320) (lf 1071965570348154950) (lf 5435957257)) (node (lf 101717107957927) (lf 8043618180232095678508) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 1103500669249847366) (lf 8120901719) (lf 8120901719)) (node (lf 136905708437720) (lf 7969732112650693017622) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888236557) (lf 1035933476472012864) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 8486511180285328752694) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001951) (lf 7305793433487435923464) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522841) (lf 7010501426313609642016) (lf 3522841) (lf 3522841))) (node (node (lf 12013838499) (lf 109961632350236) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1117002666804428872) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162274341) (lf 747674510937079820) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109960357789828) (lf 3408255) (lf 1071967774337515594) (lf 109960357789828)) (node (lf 12819243183) (lf 12885606464) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1103475377529241626) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 936845489449074736) (lf 1007735) (lf 1007735))) (node (node (lf 1812127763) (lf 981879282806915079) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 981879282807177260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 720657313366802440) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 936849887629803542) (lf 2089087) (lf 2089087))) (node (node (lf 88521223348365) (lf 9328836684) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 102260353368122) (lf 175926222913568) (lf 175926222913568)) (node (lf 139653010940122) (lf 8191327221019652587528) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260711) (lf 972878685319921696) (lf 3260711) (lf 3260711))) (node (node (lf 125355399856260) (lf 837755298369716252) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 1144034160575987788) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798918) (lf 936849886958714892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 8781541983078813581350) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8781650069469870669862) (lf 155653)) (node (lf 10846928735012479320070) (lf 864776895462899740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1035953265466703948) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 7969849200743446724620) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 10469212171) (lf 999917876880851032) (lf 221195)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1103489671583268896) (lf 16040730831) (lf 16040730831)) (node (lf 1007699) (lf 111063023648842) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 1144008871808172043) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 1026915279752052780) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644776136) (lf 882786899952435208) (lf 16644776136) (lf 16644776136)) (node (lf 14093884496544365527102) (lf 7674701301061115166742) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6936696433977169445004) (lf 125351037075467) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 1035930175722405946) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690051105) (lf 693635715870965772) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244331) (lf 7969885240535582031904) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3440993) (lf 7969903260431649685546) (lf 1204359)) (node (lf 11745468587) (lf 1116978477548617756) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1144040757645852758) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 693636815919464470) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 7453376426261984362564) (lf 6346382602072256233604)) (node (lf 1466419) (lf 17046683724) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 134701583761450) (lf 123709085524113) (lf 123709085524113)) (node (lf 1108019663920054450) (lf 972886381096009798) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 1035927978913873974) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221098) (lf 864791189114060854) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 6125039683181291503624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7969903249436533407766) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 136347495612427) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1035933474257207360) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 6272568601973985820684) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359031) (lf 882806693040783396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 7969885249331675054128) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 123156845821996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 1103489669972656136) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 909811797056897050) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 622603) (lf 909835983359918150) (lf 1433735)) (node (lf 20669939748) (lf 136354743648356) (lf 20669939748) (lf 20669939748)) (node (lf 186923151458372) (lf 1103500668712976446) (lf 186923151458372) (lf 186923151458372)) (node (lf 16712130743) (lf 828750302432985110) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 1144016568389681163) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956063) (lf 1116992771199696950) (lf 69823350956063) (lf 69823350956063)) (node (lf 761885) (lf 747672311913824264) (lf 761885) (lf 761885)) (node (lf 3293455) (lf 8781415875692177211418) (lf 3293455) (lf 3293455))) (node (node (lf 123156108116112) (lf 1144037459110920203) (lf 123156108116112) (lf 123156108116112)) (node (lf 125907571876035) (lf 9372062987713613070400) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 6272631652368769122316) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8781541981979301953572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3187075) (lf 999906881764573252) (lf 1237127)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 87970863341600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 936838892379308068) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 16644104312) (lf 8191327257303536304202) (lf 10805715085)) (node (lf 101717107859607) (lf 8043645201829859950636) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1103500669920936016) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 7969741119849947774998) (lf 1040507) (lf 1040507))) (node (node (lf 1279072873654468620) (lf 109960223096904) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 864796144299327662) (lf 9372062982216054931510) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364418639) (lf 882780300735184904) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 828753601639006240) (lf 3293467) (lf 3293467))) (node (node (lf 12013887651) (lf 125354795368476) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 9150593976835685220424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134568226422339960868) (lf 7453250294686092181516) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3195211) (lf 999900283486847014) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 891813892698193962) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8412616103305648078876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 1144050653250650188) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 7453376395475658784780) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 819740903416971292) (lf 7305793463174249873470) (lf 1269899)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 134702523777060) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 12349243496) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 864791193073483830) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 9371927868729675431980) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 999880490264281096) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 7305793441184017317910) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414155484147122316) (lf 139646433067019) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 9150566947541339553850) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 765693309909024780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 8191327234213792120864) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3391845) (lf 891813893100847152) (lf 1335435)) (node (lf 12550758563) (lf 8486511165991677591580) (lf 12550758563) (lf 12550758563)) (node (lf 119311039013061) (lf 9150612001129799385178) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040878283) (lf 101165137297430) (lf 16040878283) (lf 16040878283))) (node (node (lf 774704907278172292) (lf 11543863340) (lf 8781541999571487998020) (lf 774704907278172292)) (node (lf 417811) (lf 15435874390) (lf 417811) (lf 417811)) (node (lf 1728595) (lf 1103492971191943216) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 936859783100235850) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780937) (lf 864793392096739386) (lf 2214780937) (lf 2214780937)) (node (lf 855786745484361882) (lf 8486367065097252634678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 7305631303900850290696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 7969930271034297679894) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 1008926169741606923) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 1008911876090413120) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 7969669056758351577100) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359035) (lf 101166076461092) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 8781623053369664536624) (lf 13221568645)) (node (lf 103915460059301) (lf 139649520484396) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 1103500665089097736) (lf 14698537163) (lf 14698537163)) (node (lf 1648386740299874350) (lf 855771900063236128) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187857) (lf 1138774) (lf 936857581124190278) (lf 1187857)) (node (lf 65424633159703) (lf 139654620758136) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1103496271069052996) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144050661371723958) (lf 8191075027137100775446) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120409073885339) (lf 105558217064459) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1035927976699150390) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 792708308187611144) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 8191210137324945391642) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 1144040758250029158) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1026930672914759752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 738667311682322444) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8781650068370359042084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020805) (lf 3416479) (lf 972886383511928902) (lf 4899020805)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 12349243515) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 855775198598119462) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 17046683659) (lf 999913473465630800) (lf 11879456905)) (node (lf 105015642841239) (lf 9371810775139363586092) (lf 105015642841239) (lf 105015642841239)) (node (lf 794713) (lf 134704670769240) (lf 794713) (lf 794713)) (node (lf 1007709) (lf 7969759134248457289750) (lf 1007709) (lf 1007709))) (node (node (lf 103914654638235) (lf 1008916276754251848) (lf 103914654638235) (lf 103914654638235)) (node (lf 1144019321196298414) (lf 8265006138411358617658) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658228184424395685918) (lf 891787499989942280) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440925) (lf 7305676353091263610912) (lf 3440925) (lf 3440925))) (node (node (lf 6778363941) (lf 774704902915325980) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 125351037157452) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 134155788124324) (lf 8781415867995595816972) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490125) (lf 7305766428382346068006) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 999900283755282474) (lf 548899)) (node (lf 1035923583015338118) (lf 1026906483658948636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1144034160575987798) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108012517094375590) (lf 8781541968785162420236) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 900805692213133323) (lf 7674737351848366751806) (lf 42334217805837)) (node (lf 106114751783085) (lf 136352864600136) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 1103478676869480486) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 936853186030469182) (lf 2007251) (lf 2007251))) (node (node (lf 10470203538) (lf 100061329932299) (lf 10470203538) (lf 10470203538)) (node (lf 34638576050203) (lf 9371972904725949218860) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 828744803935240200) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203706269886) (lf 882787997316579350) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228128799) (lf 119856096297046) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 900825484362317888) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738332016672) (lf 882786900220870668) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309873) (lf 8191102056431446442020) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3539301) (lf 101166881767472) (lf 1597603)) (node (lf 26941055131661) (lf 9372062967922403770396) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 9150612004428334268512) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973761226) (lf 972859992816943126) (lf 15973761226) (lf 15973761226))) (node (node (lf 647215) (lf 12482723851) (lf 8191291225207982391364) (lf 647215)) (node (lf 12550856883) (lf 126458467762266) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 134703329247300) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 114359142252624) (lf 8523800679) (lf 8523800679))) (node (node (lf 153937533730838) (lf 102259682131979) (lf 153937533730838) (lf 153937533730838)) (node (lf 12953559213) (lf 8265042165009354391606) (lf 12953559213) (lf 12953559213)) (node (lf 6510321755) (lf 7231862342004387381256) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 972859989864153110) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 1144034161180262490) (lf 6509830161) (lf 6509830161)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7969849213937586257956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 936853188446388286) (lf 11074183301)) (node (lf 103915460010125) (lf 12214435894) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162635) (lf 1103466580496564236) (lf 59928820162635) (lf 59928820162635)) (node (lf 2089199) (lf 936836693356052512) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 15033171975) (lf 8781623065464292442182) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 8264961094718503436332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 134703328591940) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 7231862349700968775702) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981886983818403978) (lf 1008911876090232843) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115691405487) (lf 8412697182392592056374) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 936849886690279432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408153) (lf 7674737332057157451802) (lf 3408153) (lf 3408153))) (node (node (lf 3422904355) (lf 100066027552796) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1008916274136924232) (lf 1630279) (lf 1630279)) (node (lf 59930430971973) (lf 7305658327697637818380) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227973) (lf 7305703377987562766374) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 936859785516154954) (lf 79174032212100)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1103489670912180246) (lf 6375989323) (lf 6375989323)) (node (lf 15973613744) (lf 972870987933220906) (lf 15973613744) (lf 15973613744))) (node (node (lf 14027202705) (lf 900814492534374444) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 8412616112101741101100) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 7969624018563054534664) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 7674638250666331865110) (lf 2007229) (lf 2007229))) (node (node (lf 121506572230805) (lf 1117002667811340360) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028272) (lf 900822185156345914) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 7969930263337716285448) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 891813892027105312) (lf 3162407) (lf 3162407))) (node (node (lf 94569074278532) (lf 8264961085922410414108) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 1008926169741606988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 882806691430170636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293521) (lf 8191237165519779430438) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7453376411968333201450) (lf 1204357)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1144037459110920278) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 8781623033578455236620) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 85767678558219) (lf 7969930293024530235454) (lf 81000834017453136398098442)) (node (lf 12953460909) (lf 15033172044) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 134701315325990) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 909834886801080388) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 8043618185729653817398) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439179) (lf 675614717875765256) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 8191246163922941165590) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 125353386082390) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 105558888251456) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 972858892768444428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 7969759141945038684196) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 7969849220534656024624) (lf 2483101701)) (node (lf 59926672416805) (lf 109962706092076) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882211819656) (lf 9371981942711529554020) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130857051963562) (lf 747682210471264282) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433745) (lf 12886040640) (lf 999906876395864132) (lf 1433745)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 1531274456747098180) (lf 134704671424600) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 7986798647) (lf 122055723647070) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 981884780365316150) (lf 35738356244535) (lf 35738356244535)) (node (lf 794717) (lf 738665112659066888) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 6272640667264605274138) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938193) (lf 1117015860944044039) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 9150593972437638709312) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 8781343810401557757964) (lf 1876195) (lf 1876195)) (node (lf 3309887) (lf 7674728330355460833316) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3449251) (lf 891820490707484740) (lf 188423)) (node (lf 846771849111306380) (lf 125356540198966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 1103486371706159116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 765702106538917924) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 15301640203) (lf 7969930299621600002122) (lf 3288604689)) (node (lf 101717107957911) (lf 9150422824656682041388) (lf 101717107957911) (lf 101717107957911)) (node (lf 729175) (lf 134703462809670) (lf 729175) (lf 729175)) (node (lf 136905708437688) (lf 8191093041535610290198) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129237069837) (lf 1035933476740448320) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 7453367386077380771848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 7231862355198526914592) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 10469605404) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 8412697192288196706376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134568226422340206660) (lf 8781397853597086302220) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960827576454) (lf 3441023) (lf 972891881070067792) (lf 109960827576454)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1103492969715548186) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 972874286468104240) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1008900880974053420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 738671711876317192) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826438225983) (lf 972878684648833046) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914654638229) (lf 119852807847947) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421881) (lf 981886979388571706) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621479630) (lf 972852293282758664) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309863) (lf 7305766425083811184672) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 8043618171436002656284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1026943867054456908) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 972878683977744396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 7969930279830390702118) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 7305703380186586021930) (lf 286725)) (node (lf 10847144907794593103878) (lf 8412580074508629049372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 1117018059967332428) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 8191210129628363997196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 10470121500) (lf 118759604682840) (lf 352267)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 1103492970118201376) (lf 13893198023) (lf 13893198023)) (node (lf 1007667) (lf 114361558532176) (lf 1007667) (lf 1007667))) (node (node (lf 12013723795) (lf 837769595309211702) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 1116987273641639980) (lf 12886417590) (lf 12886417590)) (node (lf 136354476007624) (lf 891794099207192584) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310388959) (lf 7969849206241004863510) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8117288054694580748428) (lf 125353654517836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 1116994970223034426) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 720657313635237900) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 891800694129475616) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3490145) (lf 7969930282029413957674) (lf 1335431)) (node (lf 11611234467) (lf 8412697168098940895260) (lf 11611234467) (lf 11611234467)) (node (lf 119311039013063) (lf 1144050653250650198) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282196222757368004680) (lf 720658413683736598) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 702640716170477700) (lf 1116978477548142603) (lf 7674737355146901635140) (lf 702640716170477700)) (node (lf 450611) (lf 14630469718) (lf 450611) (lf 450611)) (node (lf 14027399313) (lf 1103486374122078256) (lf 14027399313) (lf 14027399313)) (node (lf 2040053) (lf 999907978860281926) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 1116992772206690358) (lf 100065692762246) (lf 100065692762246)) (node (lf 855787295844221082) (lf 864791189785149494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 828750301493461000) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8191264178321450680342) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 139647037456470) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 1116998268757835840) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 7010438364923710062604) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 891813892295540772) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 8781541988576371720240) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175256455500821782538) (lf 1103490769484300296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826438291535) (lf 738678309751390240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 1138764) (lf 8781560015069509140550) (lf 1695879)) (node (lf 2523172) (lf 139653278580836) (lf 2523172) (lf 2523172)) (node (lf 52232775721031) (lf 1103503967247908926) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 7010483406417541988374) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897410068490) (lf 1144016569262653498) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 1144014369366573110) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241755165) (lf 8781397851398063046664) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 7305703371390492999706) (lf 3326223) (lf 3326223))) (node (node (lf 123158188531868) (lf 1117018059967332363) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907571875973) (lf 109956934762568) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 7010501415318493364236) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7969903257133114802212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3219847) (lf 107764488405060) (lf 1368199)) (node (lf 4228259887) (lf 12482871354) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114897932) (lf 134701181468708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 972867689398337572) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 16643981323) (lf 8781623067663315697738) (lf 11879456909)) (node (lf 135802102669479) (lf 8265006130714777223212) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 134704133898320) (lf 8120901719) (lf 8120901719)) (node (lf 1007707) (lf 7305676347593705472022) (lf 1007707) (lf 1007707))) (node (node (lf 1279072873855819788) (lf 109960491532360) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1144019871287689398) (lf 864793388137316410) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 69825364418591) (lf 7674737322161552801800) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 7305658338692754096160) (lf 3326235) (lf 3326235))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 9150611991234194735176) (lf 127007083520195) (lf 127007083520195)) (node (lf 134155788370116) (lf 7969759128750899150860) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342667) (lf 101166210678822) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 909828291207708714) (lf 286731)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874309) (lf 1026940568519524438) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846534) (lf 7969885229540465754124) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 837755296490422283) (lf 7674728344649111994430) (lf 1400971)) (node (lf 11215908654132681342992) (lf 123158724870216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1103486373316771876) (lf 16040714439) (lf 16040714439)) (node (lf 13651140118577370775602) (lf 130854232948846) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9150593961442522431532) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 81372988112904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204243271902) (lf 7453367393773962166294) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8117414157133615890572) (lf 139647305891916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 9371954898024021098554) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 792714907673296908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 972865487422292000) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3424613) (lf 909828291610361904) (lf 1597579)) (node (lf 6862972516324592599178) (lf 9150593952646429409308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 9371972930014716657754) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040878251) (lf 855766402505097238) (lf 16040878251) (lf 16040878251))) (node (node (lf 253969) (lf 12214919222) (lf 7674755369545411149892) (lf 253969)) (node (lf 3959873587) (lf 17046683734) (lf 3959873587) (lf 3959873587)) (node (lf 712787) (lf 1103500667773452336) (lf 712787) (lf 712787)) (node (lf 8121147495) (lf 972888580119265354) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959255) (lf 864793387331960843) (lf 5972959255) (lf 5972959255)) (node (lf 12953559227) (lf 9371810780636921724982) (lf 12953559227) (lf 12953559227)) (node (lf 990912328639266970) (lf 7969714090555602108424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 936831192845123606) (lf 3227913) (lf 3227913))) (node (node (lf 35736342732817) (lf 1026940568519524363) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 8781325796003048243212) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391803) (lf 7231979450987862016036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 882809992917844030) (lf 10000375941)) (node (lf 95119232770189) (lf 102266795671606) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 134699302060040) (lf 14698504387) (lf 14698504387)) (node (lf 13503584176538181550126) (lf 882793497827508256) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 14630838362) (lf 8781587036667273412678) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 6863008545114027376684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151174) (lf 1103500669115629636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 720658410730946582) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 105562176667712) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 1116992771199778870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160135155868) (lf 855785093397463048) (lf 123160135155868) (lf 123160135155868)) (node (lf 3277079) (lf 7674728324857902694426) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 1144050653854679160) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1035937872303718472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162520133) (lf 8781388846397831544844) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359043) (lf 828755801064947750) (lf 3359043) (lf 3359043)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 999907981276201030) (lf 4899086345)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 134704134258768) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 972868788909965350) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940553) (lf 17046790270) (lf 1071975465952804952) (lf 14026940553)) (node (lf 100617327796375) (lf 900814488574951468) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1103512765085892696) (lf 8120901705) (lf 8120901705)) (node (lf 893021) (lf 7010555464011580047382) (lf 893021) (lf 893021))) (node (node (lf 121506840682651) (lf 1026930675263766600) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 8412580091001303466042) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 8781541966586139164680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473693) (lf 7305703374689027883040) (lf 3473693) (lf 3473693))) (node (node (lf 6778298373) (lf 9150359765465805717532) (lf 6778298373) (lf 6778298373)) (node (lf 8486430125394151096454) (lf 126450683002956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7010555458514021908492) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 7969849215037097885734) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 101166479114282) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1035913683047907356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1026943867054456918) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 7969903243938975268876) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 85767007469579) (lf 891817186803892286) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 139651399532616) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 134702523793446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 972881983049498686) (lf 2007219) (lf 2007219))) (node (node (lf 10000416900) (lf 100064886964278) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957909034) (lf 9372062976718496792620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 7305586267904576503816) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3187075) (lf 7453376400973216923670) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 123154362794070) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 8412616123096857378880) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944727638820388896) (lf 891794099475628044) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326257) (lf 6494019616045590200356) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7231979457584931782704) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 9371972933313251541088) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15973761194) (lf 999881590581215254) (lf 15973761194) (lf 15973761194))) (node (node (lf 81605370723245044590002182) (lf 12483387450) (lf 936856481612562500) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 134703463465030) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 999917874464931928) (lf 8523800663) (lf 8523800663))) (node (node (lf 153937533648904) (lf 102263641784378) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953559197) (lf 8412616117599299239990) (lf 12953559197) (lf 12953559197)) (node (lf 761947) (lf 7305649318299359805448) (lf 761947) (lf 761947)) (node (lf 3195149) (lf 8781623039076013375510) (lf 3195149) (lf 3195149))) (node (node (lf 6510092321) (lf 1144034160575987723) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 8486484164185122619456) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 8191210142822503530532) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 972881985465417790) (lf 13221666949)) (node (lf 846773498580123812) (lf 12214517814) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921869) (lf 720652914447876108) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958095) (lf 972865490375082016) (lf 1958095) (lf 1958095))) (node (node (lf 2214731785) (lf 15033491552) (lf 999907975907491910) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 9150404810258172526636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288983) (lf 1103492972668338246) (lf 6510288983) (lf 6510288983)) (node (lf 206716307046488) (lf 7305649325995941199894) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 981886983751221386) (lf 1026926274868150283) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200686117051) (lf 9150566945342316298294) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701915) (lf 972878683709308936) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 7969930273233320935450) (lf 3424537) (lf 3424537))) (node (node (lf 11208532131) (lf 102265050841116) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1026930672914841672) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930430971941) (lf 7453232280287582666764) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162439) (lf 7969786164642314584102) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 972888582535184458) (lf 900799099506311300)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103496267982045206) (lf 7449731147) (lf 7449731147)) (node (lf 15973613744) (lf 101166882127920) (lf 15973613744) (lf 15973613744))) (node (node (lf 7674638256168252833928) (lf 94567060389932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 9150485875051465343020) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 630578721601978376) (lf 6510288969) (lf 6510288969)) (node (lf 1810621) (lf 7969786155846221561878) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186381) (lf 1144024265575612488) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 900822185827434554) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612367) (lf 8191291192222633558024) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 909828290536620064) (lf 3211559) (lf 3211559))) (node (node (lf 125355869642914) (lf 8412535038512355262492) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 1026940568519524428) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 891813890684928012) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 7674737338654227218470) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 7674737340853250474026) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1008892084881113116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745161) (lf 1117018059967332438) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 999876090070286348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743109) (lf 981870486713761803) (lf 936853183077679166) (lf 95117487743109)) (node (lf 11879686289) (lf 15301640268) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 1103478677137915946) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 936856484565352516) (lf 1859795) (lf 1859795))) (node (node (lf 3691241495) (lf 1008906378532012043) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 8264979114614571089974) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 7231817306008113594376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 891795196571336726) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 125351037157387) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 981890277923455040) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 999880490532716556) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 7010555471708161441828) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 855780693203468336) (lf 4630585349)) (node (lf 59926672416781) (lf 11543347244) (lf 59926672416781) (lf 59926672416781)) (node (lf 972891882211803272) (lf 9372063008604333998182) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315693645) (lf 765696608980779034) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 13422878792) (lf 7674755370644922777670) (lf 1695889)) (node (lf 837769598262853778) (lf 136354475212896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 186923151458386) (lf 16443179112) (lf 186923151458386) (lf 186923151458386)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1008906378532192310) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 828753600028393480) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778593349) (lf 9371954901322555981888) (lf 6778593349) (lf 6778593349)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (node (lf 3326271) (lf 7674737337554715590692) (lf 3326271) (lf 3326271)))) (node (node (node (lf 319495) (lf 3473785) (lf 909834889216999492) (lf 319495)) (node (lf 846773498580074636) (lf 126456051843126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928820162573) (lf 1103490769752735756) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 792723704303190052) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 15301959780) (lf 8191291228506517274698) (lf 5436088337)) (node (lf 105015777091751) (lf 9371783753541599313964) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 1103512763877933126) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521802424) (lf 828753600967917590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478164982626875817996) (lf 1116998269764829248) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551866551) (lf 9371954895824997842998) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701855) (lf 7674728314962298044424) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 7969732118148251156512) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 10469687324) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422340206628) (lf 828755799320117260) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 999913478834339920) (lf 109960827576452)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1103478676466827296) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 104465953882174) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1026915282369413164) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1116987273641558060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 747678911131074568) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529118) (lf 999900282413105174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 121506840682645) (lf 119856096297036) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421873) (lf 1008908577555447866) (lf 106115691421873) (lf 106115691421873)) (node (lf 139653010940110) (lf 999873891047030792) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247))) (node (node (lf 125355869642884) (lf 9150422815860589019164) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 1035951066443415628) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214755541699262988326) (lf 101164465848332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 8191291208715307974694) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 7969786166841337839658) (lf 548869)) (node (lf 10847144912192639614982) (lf 9150449837458353291292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 1144039658134208588) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 855760901994168332) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 774704900767711243) (lf 1071975470918910040) (lf 614411)) (node (lf 16040583343) (lf 13422395464) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1103503965234642976) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 118759605043288) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 837769590141796363) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8412697176895033917484) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 936830095480979464) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310388927) (lf 8191210135125922136086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414157133615939732) (lf 126452897726540) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 1144016568389910586) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 738671712144752652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 8781541979780278698016) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8781623050071129653290) (lf 1597575)) (node (lf 12550774955) (lf 9150566931048665137180) (lf 12550774955) (lf 12550774955)) (node (lf 114912455614601) (lf 8412724223781565628506) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598311496) (lf 738672812193251350) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 774698310208405636) (lf 1144000075715018763) (lf 8191246189211708604484) (lf 774698310208405636)) (node (lf 483379) (lf 15033172054) (lf 483379) (lf 483379)) (node (lf 15101206673) (lf 1103489672657010736) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 108861584113734) (lf 2007269) (lf 2007269))) (node (node (lf 10134634630) (lf 1144014369366392843) (lf 10134634630) (lf 10134634630)) (node (lf 855787295844155546) (lf 8043645207327418089526) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867210) (lf 7010483398720960593928) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 909809595080851478) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 139646433148939) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 1144019866924712000) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 7305586270103599759372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424567) (lf 936849888569327652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 7969903263730184568880) (lf 10000343173)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 1103496267042521096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1648386740300070958) (lf 765699907515662368) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1695919) (lf 1106006) (lf 7969930297422576746566) (lf 1695919)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 134702925938750) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783927) (lf 7305631311597431685142) (lf 17114783927) (lf 17114783927))) (node (node (lf 102814874558611) (lf 900825487650652224) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 981884780365398070) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305051) (lf 765686710423339016) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 7969786158045244817434) (lf 3162391) (lf 3162391))) (node (node (lf 1008911880453062800) (lf 1144039658134208523) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125357748953282) (lf 981894675969966152) (lf 125357748953282) (lf 125357748953282)) (node (lf 1859779) (lf 7453223273088327909388) (lf 1859779) (lf 1859779)) (node (lf 3506497) (lf 8781587017975575740452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 3375485) (lf 909835988728627270) (lf 1630343)) (node (lf 7449485359) (lf 12482953274) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 134701986775088) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1071946881200668708) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 16644137080) (lf 972891875701358672) (lf 14026940557)) (node (lf 135802102669463) (lf 8412580083304722071596) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 1103512764549021776) (lf 6510288969) (lf 6510288969)) (node (lf 1007675) (lf 7453250300183650320406) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397525) (lf 109960223178824) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287689390) (lf 864793388808405050) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 105784551419033653416149022) (lf 7969885227341442498568) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 7969741125347505913888) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 119852807929932) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155788370084) (lf 8191120057635816423436) (lf 134155788370084) (lf 134155788370084)) (node (lf 3391821) (lf 1071957877524906022) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 936849888971980842) (lf 548875)) (node (lf 127005875364007) (lf 981870486714155036) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1035947767908483158) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 8191246158425383026700) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 864776894657298443) (lf 882809987549134910) (lf 1663115)) (node (lf 1369121227842879504) (lf 125357748158536) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040845519) (lf 1103492970386636836) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 882809990501924926) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 900819990092513334) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 9371954890327439704108) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 5903633718300100444168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271870) (lf 7674728322658879438870) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 119855827861590) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 9372062984415078187066) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517664) (lf 101165003014156) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3457381) (lf 936849889374634032) (lf 1335443)) (node (lf 1417261) (lf 8486529180390187106332) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 9372063002007264231514) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040681643) (lf 882788000269369366) (lf 16040681643) (lf 16040681643))) (node (node (lf 647185) (lf 12214255627) (lf 909834883848290372) (lf 647185)) (node (lf 3959840803) (lf 123159932829786) (lf 3959840803) (lf 3959840803)) (node (lf 745555) (lf 1103503966308384816) (lf 745555) (lf 745555)) (node (lf 8121147479) (lf 972891878654148688) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972877321) (lf 900822189115768890) (lf 5972877321) (lf 5972877321)) (node (lf 12685107373) (lf 900819986133090358) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 8191075019440519381000) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 8781587010278994346006) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 1026940571136852058) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 1116998268757917760) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 6125012663782550487052) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440955) (lf 7305766427282834440228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 891817192172601406) (lf 11074117765)) (node (lf 103915728511141) (lf 105565330604086) (lf 103915728511141) (lf 103915728511141)) (node (lf 981897982089117834) (lf 134700107661324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538181550126) (lf 891800697082265632) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 14630469643) (lf 8191327255104513048646) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 819749695282135084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 972885279906660420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264484952) (lf 8781370837496880168982) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 837755303000948874) (lf 105558888153099) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96114251522628260181950494) (lf 1144014369366655030) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 882806691161735176) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 882790196339834906) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 1144050653250650123) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 1117002666804346952) (lf 125357547602052) (lf 125357547602052)) (node (lf 59930162520101) (lf 6272640659568023879692) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178821) (lf 828759099599880230) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 108864000032838) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 134704671129688) (lf 7449747535) (lf 7449747535)) (node (lf 1949904) (lf 999890386674237478) (lf 1949904) (lf 1949904))) (node (node (lf 11879587985) (lf 819749693805658123) (lf 1071978764487688286) (lf 11879587985)) (node (lf 105015642742935) (lf 900814489246040108) (lf 105015642742935) (lf 105015642742935)) (node (lf 729161) (lf 134705073422430) (lf 729161) (lf 729161)) (node (lf 208915397443676) (lf 7305703369191469744150) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 86322065875085) (lf 1026930675532202056) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 8486367067296275890234) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 7674755336560062316552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 7969786161343779700768) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 819740899189112860) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 136347495612492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029942616135) (lf 7969786150348663422988) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 8191210143922015158310) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 7305766430581369323562) (lf 1106053)) (node (lf 1035927981531652230) (lf 1116978477548535836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333810761) (lf 1035951066443415638) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 909804097522712588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 85771235721244) (lf 8781541996272953114686) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 704588) (lf 12953460911) (lf 12953460911)) (node (lf 12396576851988690042896) (lf 1103489671985922086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 104463537602622) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 981884780365135883) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 7084387493895012302902) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 7969669054559328321544) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 7674737329858134196246) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 123151745466379) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 8486403099391829803072) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212121) (lf 909808497985142796) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375413) (lf 828755800930730020) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3228009) (lf 7305766433879904206896) (lf 1089541)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 9371981940512506298464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973564586) (lf 82473305047062) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187979) (lf 12886007872) (lf 972885278631592004) (lf 1187979)) (node (lf 12282388627) (lf 139652607492186) (lf 12282388627) (lf 12282388627)) (node (lf 119860928987282) (lf 134703731900490) (lf 119860928987282) (lf 119860928987282)) (node (lf 8523800631) (lf 118757188763736) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261056276323024904) (lf 102260353220619) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12684992669) (lf 9150485880549023481910) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 7674584199774221926408) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293649) (lf 1026943867054456843) (lf 53330676293649) (lf 53330676293649)) (node (lf 4899512387) (lf 9150566950839874437184) (lf 4899512387) (lf 4899512387)) (node (lf 6778806307) (lf 7453178237092054122508) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 855774096133701668) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 999903583229689918) (lf 13221798021)) (node (lf 792728653582860428) (lf 119858981978166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 1103478675124649996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 999887088139354144) (lf 1958063) (lf 1958063))) (node (node (lf 3288473609) (lf 15033171979) (lf 8781650087062056714310) (lf 3288473609)) (node (lf 105015777091763) (lf 837764093791649836) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973401673) (lf 1103496271203270726) (lf 5973401673) (lf 5973401673)) (node (lf 136905775325369) (lf 7453223278585886048278) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 1026926277485690944) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 8412724203990356328502) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 8191210127429340741640) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 936833391868379162) (lf 3490073) (lf 3490073))) (node (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1035937872303800392) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 8191102043237306908684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 111063023288394) (lf 900799099506311300)) (node (lf 11879702695) (lf 12885524544) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 134700241584150) (lf 6375989319) (lf 6375989319)) (node (lf 1704112) (lf 855780696156258352) (lf 1704112) (lf 1704112))) (node (node (lf 1204243) (lf 94563771711499) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 94563771973676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 675621317093015560) (lf 8120967257) (lf 8120967257)) (node (lf 16376365244) (lf 855785094336987158) (lf 16376365244) (lf 16376365244))) (node (node (lf 121506572230797) (lf 5771984907) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 8412616119798322495546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269373646) (lf 936823496263729160) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 936849888300892192) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284114751620) (lf 837755297698627612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1117012562409111628) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 909828289194442764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 8191246172719034187814) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 7969885246033140170794) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1026906483659030556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455614661) (lf 1144039658134208598) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 8781650055176219508748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293082253) (lf 1008892084880637963) (lf 972881980096708670) (lf 95118293082253)) (node (lf 12953460881) (lf 15435874380) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 1103489672254357546) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 972885281584382020) (lf 1859763) (lf 1859763))) (node (node (lf 5838725143) (lf 1008906381418037302) (lf 5838725143) (lf 5838725143)) (node (lf 105015911276699) (lf 8412553067204515938358) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7674539163777948139528) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 8781541974282720559126) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 126452897726550) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1008911876090331200) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 81373256548364) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 7969786163542802956324) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 7969876242132420296752) (lf 2483134469)) (node (lf 59926403915789) (lf 11543429164) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 134700107628552) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 101165405732890) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 13422911560) (lf 7969903275824812474438) (lf 1433739)) (node (lf 20669939748) (lf 139653010145376) (lf 20669939748) (lf 20669939748)) (node (lf 186922882973764) (lf 1103489673596534846) (lf 186922882973764) (lf 186922882973764)) (node (lf 17114800375) (lf 8191048005539336503318) (lf 17114800375) (lf 17114800375))) (node (node (lf 85231410240267290920763402) (lf 1116994971229945914) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 1026920777310109750) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321693) (lf 7305658325498614562824) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 7305676349792728727578) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454609) (lf 1117015860944044043) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778626117) (lf 9371972915721065496640) (lf 6778626117) (lf 6778626117)) (node (lf 15369789603) (lf 7969714092754625363980) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3506553) (lf 936856486981271620) (lf 581639)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 134700241944598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 101166076821540) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 15436144742) (lf 936859780147445834) (lf 5436219409)) (node (lf 105015777091735) (lf 864785691555921964) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 1103496271471706186) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 7010510428015306260502) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279072873855819802) (lf 1116998268757737483) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 140200551866543) (lf 9371972910223507357750) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 7969876220142187741192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 8191093047033168429088) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 119857237147676) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 8412724213885960978504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134550210374361710628) (lf 7010528436916257636364) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3539327) (lf 114361558171728) (lf 1138699)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 134702523744288) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 107764488765508) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1144008871808434220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034163400) (lf 101165002981384) (lf 15034163400) (lf 15034163400)) (node (lf 14093884496544902529086) (lf 101165136936982) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103914654638221) (lf 123151745384459) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 1116994970222952506) (lf 106115691421857) (lf 106115691421857)) (node (lf 139652943790286) (lf 1071931485487693832) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162411) (lf 882793494874718240) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 9371783744745506291740) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1117015860944044108) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 7231979437793722482700) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 8191327237512327004198) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p33516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c20183dca2b345648e7527981ae11dc2f992728e7f02d439f872d00dd1d163a280b4a4ef1bec1a751278b12449a93ac72d0fe149ce204871980b21c62938c73b016907f60fe8204a2b34564148484d90d62134346526f867a2932936c3a3079149ae029810ea4d30a6c1c9526786260d2a932c72d0f21498e1b78290a4c3162424c51e9a3d2082292fc6fb06991ee642187b88f0b206c3c2525d87060c3a093c06301f6049a3e9c8530fa5496e0eb8258a4b303ec8e9525780c6049a3efc7bf0fbd4956180830aa4a748948d5d1ab242d479e8f380b4a4a3013c126924f83ae07ca39ec73d016949361c6830ea24f02d424c91270e75492e13d866ea49348c41bc51e583aa4792923c06302494916366830ea4870c3c17d52418a6612c42a8850ea47f154461a51c580ca471291ec27906cd48ee19e83728f5b21ac3d6523980c2011c8dd5237a44a48d615391aca2bf0184023915ea4671fd43df873887d7019c23f83a307d548c642c87c48e37206c38d522f84ee0842916c6d124571bbc42b886b10d1476603191d8a45312bc278853523691c8e39187fea38b09dc8e25227a2d6163a912c6ab0da1488e43c880d90d62032910c6430ce1216642d8858a43f1d0c05a521d894216c290dc809104e21f23fcc86b0ff1486615382c08e031ad42ab8700a42f0a9c15f52158c32443243ac87710ea46ba909c48301914846247857a8e3f038438f520f81da19da8e9c06323a5191602e87410ef202d4322820aa3bb08743c0c0b523ba1e023bfc8630efd48360e885f70415482e4298776a4130b7c094472d90a61cb2094c063025147ae02d80b523d6048a3d5c8770f55481e07885a70391481615f878fa3561b42053c089014d1cd63c78734a4071e043c7c78f051d48064328734a3ff472c14751118d1a1bbc888884a8e4f1c9c38051fd8e4e46ba8f8c08500ba07448f8821d0eea47ee4328780a3d347a43bb51f9837a0e5a8fbc05d23e1479e39d88630e651dce11c828e8e3f022402280a28e3b1f7c05a871f0e891c563b9877b0e2a1c7439487dd23cd1f6639f80b48e3302d439d873f0e2a1c6439487d923cf479c03751f590a61f628f9c77b10361f728f8c1d1040947be1cf84cb07c50a3604a828d0e6a1e3e432878ea3db023c23e80c88e97214c3a551eb8e9647a6429873e8f271c743c951e7800e0f723a3c8630e8d4796141806505ba08423b0c8430ec1478e04480a4a3af475c3b951e190c61dca3aec8650eb9477e243857e8fab218c3ea51dd90ca1cf20a9c08b02a5476e0708072a3b303ec092474d8e9a210c3bc51d790c61ca28eac71d0ef5474e16f812483fb1dec05a871d0e8507d60fa801d03f94746217807882ab022c0aa51cf83a2080a0aac10302a9473614691cb816a1e34431873aa39302ec1b551c780ca0a0c8e2c1d5042101e60308078a387019c1d183eea383007c8dfc03303e510b6025842ca37b1bfc393c8750e4e219e43386eea37703a403951b9811605528dbc48b0afd440e35591028f53196438747258e4a1ea28c9d1930f55077e0ef81e10d4546d625e91b38ffe1b4c391c72310bd46c629f81ab0b1d46be3559196a307460c3d551ad858246ae42b879990d61e62390c8590e421f141b951a985160dca8d3c7150fda125a8d2c6c30d4a0c0c36d51a3818e15f28d0c6c30d4a0c0c36e519f8d6e1c028cec1b506e91e8e43b87a2a33716348ccc7f910d620828cbc6e30e011e6e3cd83750e421f128cac875232721dc3cb514585821bbc8a2879aa3231244337518f82420b42427c84f0d1946363b587fb90b61fea405c80b10ee1d9a8c5c6bf0e1d1d5e3918756a313204c41387b2a30f1fdc8c2c8771015460e43b8854a30303bc15046d98d4a1b628bfc1bd0b6145f639087a705a145ee3fb880390ee200a8bcc76b22ef216c3cd5175853e0a5c06451738d7a138409084cea2e30cd437b516f84fe08b28b6c58d22d7216442d88228bcb1a9c2f25169895a12ea8b3c01b00620f228b2c1d903ae0ca2125c1d7049608b28b1c35506494586030915f81d601ca892c3ab224945768ae8d730802359a8aed1511aee10146b2515b821e00bc0fc51598ee6218c3c65157865e0ca28aac3330ded454e05e81c2a2a3105c1ff8d6aa29f019c1f5407580c203a403a514d8fb6452e421874ca29303040628034a28f1bbc416914590b621b28a1c1d903b61a8a8a0c067090a0faa89fc6bf0af144f603386d90d820fca89dc66f0cee09ec89cc48f019144de2408576a26b3ad471a84c91d491b7e36086dea26703a4898c06100e544be0748061085e01d2370c4fb0dc144b635286e0a25701840758076a25312543ea912790c61fb2892c08f090a113a2d2c5a50ded16660e185990ded447604783a52239448e23f8067083e0e8c1f651218b3e12042bd511f80c211fc21383ec885b0184076842d00e9447623e844ea23711fc21383eaa2331bbc1b9886910d61f0a88bc3370ded445628691138dde202c888c87710cd443e0ee822ca21b1b442ee910b90ae20ae435882a8487090c884c6ef0f12212443751078c1243ca882c5330a1d126e24d84a30191440e36886ff2203215487fc87710e943f635784e50da543ee0858150a1f31ac436950f78cfe0afa87ac6e7055a0cec18a50f383ba09f410c50f18a661b942a884b10a19) (ReplayFast.packedGroup 6 0x744042805d0fb2487c905878525e94cd603180c8a66716d42f05331818e12a2997c59f038d1d6e189826b0eb61dfc09f8011043d4c96072804f264904fe1898199027d4cb61b4932b85660ca2994c27925414c9e02280eb264b094405353238caa0322990c33704b54c7e02b83c8a63b018c95d531b8a821bba98cc2f305d61a8a98bc48b07e54c5613185f10c9144e61439138a627122c1f853118b7618e28f9d1f307c143961d1848b229d438e872847b21c54c3e0bd817d0ded4c361538314812f116c04b4e179c1617cc70b530b88fe453a984c47f09514c1e1d1914ea60b209c3a287290fbe01bc003c00707b54c0e35286f68c4b08143be87df10760f7c26c8624a603132c09152ffa2ca07ca97ec81b0c954bee1d183f2a5f300940f952f78a8a4a7297ac203043e0b1c979c31106c54bc62f683f2a5df013c8f152ed80de475c94952eb8e5a01ba184c6a506114ba60249130a5cf17cc972c39b07b94b8e23f83f2a5c30e0c18252df82f2478a96ec04523c54b6e2508676a5b30a1c96bc48d01914b563f68494a5a71c2c2be52d18e160a1c1b452cfa28e1782966c0e3014d4b2e2f983e0a59300bc0fd52c7850e0322901c26124054b1607380a6a5870e8c1e652c1809a02aa951c0f103854a7637787c906e94a561d483a70d454a160cd882682ff05fc0c086f6814b013c052528384c208c40e79203a406087293ec047226149e6412858ca4e703ec938c053022900fe068803f04720a32931c0f109511dce06891e10f1a098c3b9445f88be1fac43452618f9a45dc90b47358e6a0252906c0fb24d547f61fa850485ff01340bc80a485ef0bdc34d82fea3e308248f7d1f307b90a36040828ca3cf02048f341fd80ba07f28f4c05d23d11c9e37187268c8b09c4322519f81be4a728adc08724e5456613192788e3b11c438e515184c6456238ac05f0e291f9602e87e4a27b0364942510588da4982881c26524c521de043929490e709bc941487180be4832437c47323dd21b637191fc90d71b8c88148658d4a44f2431c05322b5216e03392a290a7020493e485184d247c2427c05303e52126371919e908f10648a846e18d4a1b82037c05900dd145637285148a231b94288450d8dca143209fc083027d080e02e82028133020404c421d810a08720a0c08302810516041814487bf017c1ef43dd80be0f7204ac0810129110e043844287b7017c1ed43e380be0f8a1f0c05f07c1050e0418142840f0174103420b80ba082a102c05d0409082602e82088247016c0914441810e1102222c0870889025e04080968137020404d421f810a087a223c087088d1bf637186fc862b1b9c18a45138dca144a287c6e50a1d2116372910486371b9c18d43198dce0c6218bc6e7062d1bfe37186fe8e071b8c381484390b6213a403c85b100d1e9e42d87a68eab216c3aa482d90b620b241ec86b10a11f9e43587e68ed321ac3b4401590a6005241bc853106d209e43192708fc3218c41e47cb90c61f823e4c7cb0f911ed63e587b48f431f2c3d047718f961dc23acc7cb0eb1209641388249027209c4094809904e20223ffc8270ffd1fae41387ea8edf209c3b74835909220d23f4c8490fd120be424882e8e2f21dc38b43a190ee0e823dfc7bf108d20ee3df883a903b1efc40e47f58f7e1fd240dc81b108920e640d8838902f210c40b47d190ca1f42377c8730ddd21a643886ee90a321a4377484b90de1bba3e6c86d0ddd1a36428868c8e2f212c34643a18f9a0e8200ac71700294afe189819904d60d2a949c05d252548be032922ea4831b9492047018dc61c028b7c08d22dd1b7e35286de84970234125511b80ce446a227c08f089d02ae04480aa8bcf1a9c2f3510780ca441a108c065042108660328218842b019410a421380ca084a10bc065042d08b6046822ca21f023488743ed80ce0fb203dc06100f5028e04480a28153022405445eb8d4e17aa2f4c6a70bd101de03080768db71a9436d46dd8d4a1b7287dc08b21f505460458150829f022c0a743ef80ce0fba1f8c06707e14af636086d8a2830eac8a0512b809244aa897c04b225d43ce03290f2a5770a1c90952b98b8e00d23c4c8490f11061619982548307061437a8182a377018c8dd51378b3e44da052c08901c6029295bc5a703894ad62ce81c2a56716740e243f380ce0fca958c59d0af9499e1978326a39f194c38947bb90361eea3bbc26f00ba06649338777239d1f9613781990626473c1a787778eee214c3db477b8f7e1f923adc8630eb51c6e00a871b0ef54abe01883cea55b022c950412580ca0b8c09252ab817a15fa3c0c781043d1d06030804900ed02d63a080b4a3b7011403091daa553012489952a7871a0c12952c04922c14a8e079847f01914a86079929f89020322039c025003a01ca8f3d1e7013146ee092801b237501f6025807ca53b100c24b529b86da072294cc08523d5469e3ea87288e7702d48d3873a8e3b0164043871d24f54a5e3ae87d6a2b301648ac5295873e111a8f4d1e901694a4e13491cea52303cc946528f8fae1f8e43287e2a51b023413a80c8a517016405a873b10c61ca4037800503f94a2614e80c8a50f019413b80c8a50b103c24a52838332020c07c9281859247aa93fc5cb03ed49f601c80988e8702d43a1881b108a1932939c0d708e249ca93dc46900b2)) (q (ReplayFast.packedGroup 6 0x242444582a705821e7c3ff8543294a24524ccc9991c47150c2a08896933322144cc88b49a03340409782c91cd926660148019021e02fc0158211292e26647114d019a0204bc74a4e23855a023404582c10f2e463c71181210592264c09e8e3a9c4738a41898e22a31f0ab43d187ab062e04f44c98e518d7a463a4ccc0290032043c05f80b72262525c047808b1ca214ac296854f095626642b8836b055a528c4d482c1068a1e7c7168d010ffe04bc25e4999855a2664160879f0ffe13ac25e4999a9462662728c2ad0052006408780b70a8e070c72882c10f3e1ffc4cc94a5895a136c25e4e51855a0b043cf87ff011e022427581ab0986361472884571189528e2a186bd0242136c267917b0979528625e949f858252763d08800a93702240148019011604540c15499803200ac0f954978052491aa4ad38304b5524e425882f0bb538f6046808b1c794e1e2389386a923006401581f8930b4c444c2548f8dce20f2a43c08f011a4cda720d4871c811c963588724a90f521c725517da2fa21ea392c2d10da61c94430548d8aaa143a421c84310f54f569ea87cca917500c25d54898ca619caa43c1591b21521613e81dd0425520e20a85d7151d520613b947a847f1e6441e823f058951fe0f181e50d4551f60428261243d51ee0ea8212a8f34b1419b91e2a51f11c41cf83e3251e111aa3bc0ef071a0a82a3ac475073e17dc1f154738bee0f82a38c08708e6209aa37c26f03421f62a36c5870b1635d2a34c04d28d151ae2c2856aa8d3039412480a6a8cf0c840a7546581de0322a31ce85081e39faa30c48d07e1517e13a945ea4ff08bc93f545f848e51760eb822c90eb21d442a510ba2161b42a2dd4450192022c1944981a8b2258c1de8980a8b30efc1dc896ca8af11542288d92a45748ac87c54559b3604bc6c05453a446143aa28c3050db90b5607880e31b310b36166867f05a9513e2858440a89b10642078f10a897182410c544984f20a8293ad275092d511e4128868a88b023413f80c8a88704248dc54418f860dd2a1fc057006950f636486a2a87709840e78231043950e623c85ef07b950de06380bd0426007403b5413890a504aa1ac32104fe0d8aa19c32122dd50c607280a6a85f45dc3e2542d86a20acc191542b84f20daaa14d429072d4e7619c939ca8534ca42d854278b6a1772a12c4ad09aa12f2a10c4ad2841508e412887ca843135438084bd0ff621eaa0fc6c30db5046607e814e8227046400d8112a83b1da4410541b876a12eaa0cc63d27f5505e4068821036a163aa0ac2810495504e1d583eca8231dc40b1540f85861a242f0540d8d4a445a1e8c6e310950f1e1e3801f07a1502e02b83d0a8130e941e45407854a1e8415f54058dc6500e3ff8868a803068c2d553ff8aaa14cc2c753fd8ff220ac2ed868709754fee1df84628a2b157c28a53f9867a0c629fbc6a70ded0e9e34e85e70bca015c1d383c8a7eb4f9c9f9c7af22ee48629f8c68b05814fbe1139156a36b13648da53ed86621bda9f5c5bb0c654fa634a86f6a7cf020c04293a6a7cb06f41c853e386720c929eec54927b94f863b78868a7bf1fe42ab88210b194f760a58528a7b7190c33745118aaa14429ecc85f0da54f5e0418087272e12bc40793d58ff612f218dc68b06354f4e35586d2a7a309fc1b353cf8fa21fba9e6c82110461fe442c84bd0cfa1b4a9e5c1b50b294f262df85bd00694e8e29f93a2a5130a5494453c7865e1bda9cbc535272d4f16330865f01924efc25385aca787198406453c1a4620dd29dfc1bb01914ef619c8374a7771eac3b353b9844e18d29dbc6ef0cf21b4a9dac5bb0bcd4ece3738867054e1eac18d53b1a4561b3a9d7c22706454eb6329866ea7570a6c33953a98ca61c3a9d3c2a706354e9691586d28e131c2419253a3810602049d0c1b102c14e7e920939b101d4e760d18390a737216436953998902129c0645397895e144a9cac27f06420daa9c9c05d0fba47d48ea87d9001a08129c8c08708ea209a9c7c08901c603229c6c01b03e54e2e1d18421229d3d2e02891e29e0f0c4c1a74ebf80a607e275ecebd032e3c1a75ecebf1d7a067c7a54ebf833a06640d08ebea65f03c49974f07833606647835389a4021f5a9c3c39f0812469e1ee91a700dd43ee24590fb0a4206ec2bb529f81e24a7a8a6c05b099621bc8a68122a70b09941b7834aa7071a9c0fc5381807a035c20a806ea6ff1704319537d84ca0dbc90f87bb06954dee2a5818c9c3338642fb8e0aa6f3151c0a8801b23c54dde0819246a6eb040c0a750fb8a4243ea9b9c5ef0c910266069804108b602629b8c14f02a6042c293536f8e5201ba9b6c04d02294dae12786f6a6d301440535367886201ea9b2c425248e4d549855363807601ba95cc5c925714d862848576a6bf166c86ec4810af942f686e846d08ee42f286ed0dd08d643029aec5ff0c0a1a8a9adc1d104d20c4c10f878324164d6a9a7c0ef269d4d6e1649292a6b31b1c386535789f60c3a9aac2db05ce0ebe1d783ad0d454d4e01781148f03021413583130f014d468eb8204a69f013496f534da52a0f229a5c38b0ded4d261639246a68f006c92b5345a3ae080a8f9d1f3040d4d0e2368826a6830e1c37b533f858e04a299ec04d014d4cee333870ca67316ec2f253378ca618da995c36706d20cc499552f584d2) (q (ReplayFast.packedGroup 6 0x9bc767870b1d890b2e45680b90392018c03082cb1ffa343a165cd69115a02e40e48d7909a625ac248806700ca018448d82c70242259c4a689952a8e10dca998d311a4634ac1da90ef0be60b2416589231eba349a48dc8ad017207240628061123634bc877857d00c234c40338d2b00ca348c2f9953b11bd246e45680b90392019c03280610046005c48d86c3022a532c6868cfd1a0a38d42f9953b12b135a645680b9039225ac062806700ca018c6b490ef0afa5564aab95472ab6048448d95550c26185434f870b0601556e033806300c2346c2008d14aab3019c031841b08063c740958f84aaab02e40e48067118e237c7fe83d92aaa555e03380611a621004695555588363e12aa6c3312a995516199829b072d54de03395370806103c74c553780ce018468283f71a05532e0318061219152f6201840f20b522b68d288aca2f70cd4aa150d58a924552456c8d5115a40044634923924626e44cf853b095a04848bd4d6980ce0184a5e90d5083635a2a5ec403080235f26bcc96b0922019c0318061297a35e4a6591a108761b6448790ef12ce048479854cb9cae52f418294ca9caf1b0c36c4d79a97a25ac72b806700c235e420190cea97b25ac248806700c210ec27a5265a9460afa7b3d265051d3d7696886149dc70ce41804d399db234e40958f5c9caf43bc36c4d4180ca018c0308d411dc604ac7b3496ba97a43bc72b86d889eb25ac4ca84f512cd25ae27084e312d543be06290eea97b52f472b80632a6e3cc4aa28e572a6e018c79888c71a3202e40e4812b1f1554de46384e111a93466033806300c235e468c84c91ad154ce05c8061036a072469754bd9cae52f40318067210641b477e84c9118d52f606294bca997031484194bd8dba43be35f857c9a2735540968d12a19333fc724812b1c5525664ac81b51371400e105874d024539be01180170229395ea9b8e6f1c6b03142be8023002e04540308d0b00c6395c71a4ffd91aa06d445b4e6faa6e03142be8e6f0d4a019ca0f94bf20063ff4864866d21de532c0618395072e0cb41b550ef817207240e183350dee05f47445003818a15f40318923297a267a800c53b2a65395e05c8023002e04acaa281c9022a395a737c0650046005c08a8e6e9fef43248008ff70bde400a864d0c921aa17c486b50c98be617dc8774ffd80ce019487590c90be63ff2aa9c33f109255461b9954f8f9221faaa6c5490296061a48dc91b036a242aaa5c799058155264b581b5128d551e4ca81b512995516181953caa6f530426988c711aa14eca9b88b7036a164c41087f92849550e2a486f6aa83527490c553f80ca018c1ae82b3060145ee267917b097554f64638121115954ee03380650cb21852a9cc5b90c2554de46a83032a6622b2a9ac0c5017212a2a99c4ad284a45ec8b954cb916e231c46a80c501861b6c36186bf115a23a41b4857d067e532aa98c51d089d52563799494aa5f0074108552d8c5e18c4306538583264e12a95c26303f954a638a8204aa4f0acca92c32f0649548e2a4818caa430734a8fc2710409547624a92eba5d61fc2a7bc04529ed474602591d0aa3712341f65519817a0722a8bc6652a2b17043065513874a113aa88c6c70e1d543e29091b8aa1b077c108550b8a16051293bc1a104e649da07cc19701f2048aa84c05b033e487aa83c38307120c8aa82c0e302d2028aa81c3b30d4554062919124a9ff09a410554fd80aa0f3aa7dc107248d53e60ce8122a9ef038403b54f5840a53ce3be87bf0c9139b6736864882e306d49e086d4823305c408c54f18c561a8aa77c33703124dec07e91b8a85b0cb4a1654ed80ca084c01580c8a9d713940908dab1e561154791480b90160582a74c6bf0db1539e19686f6a9cb1964362870ca5c710e4971843ca9c7011c03c54e1877a503c25f86870d161784a5182c0a81f1ff4400882f0f42503aa6fc6890585537633e867f2941536e2a585aca9b31b1c1ab8710a9af1aac36754218a76508299ed33d030d50562dd9311282a18caa6ac5b90bc950262f385e500ae5022232c6410126212c3f48464a9a714cc2aa850ca9a30f0c1e28034a99f05948c684c0a55f006c95754cd867e0dd2a65c55720ad53263e69177057d4d469a8806e928b1b8ca438944a98f1fdc40184cea98b150ca5247a98d8a1ea2a61c08f0116152429554c18d7e1b6aa5fc6c10db552f60908efca88f511c2c754bb8db652e6047808d0d2e18e2a5bc7ff097552d604480290032022c08a818aa96715049d2468d8ffe1a32484c641121152c632186fea95f194433841599c9238fc0ac8d8e930b151c4c248fd811e023447e54ad858252ae3d088610da523f631e931111f952a60448019011a00ac0fc825aa94f02240468258a94720bc3ce541186660224046829b04b1463e15282c0923f0cd4044808b123d39b640d921e9c7b50443774e3b846e08c46f64e299b8a08cc7ce499983d623724c2c08f011615c4295493b811a38f449d81591c8d24ee044808d1b15247e2a581bd03112426047808d0c7e2612445c88b066a526c0de8909066a526c0de8089005200640458115031614c42a488d1054a266449d891f0581266690c88d9123f1e7c3ff891989d6245625784bc9213022401480190116242448f82a705821e7c3ff8115031613ac29d8549097a12bc48c488b9332) (ReplayFast.packedGroup 6 0x55ae07380a8aa532534a945569891e1c2c2bd54ff83a253fa507c5350a8615045074c3d8d721abc35a8c3caacf03cc07785aeaaab100c4dc515d8d9216e430644f589ea4572423c4f51aee211c6bd44f5aaaa13d2ab2c3bf077a2a1aa87c10b2a1d558e0e6826f04054b7607092dcaac3075c0fb555f873a1144220555b86d60da41968328aaaf042c29291b88087010c20685d707814d661b3935906c554fe24385230af554de4e881eb13c554d607781c103920a84a99c54b222d0bd6308860d05ea491aa8fc22704a952ae13b8212a8db39d467f92a51cbd479e1cd846b08b6010404c91e70e6e047c8fa83daa7b301ec03c80bd26c3007c8a752f98c7a176a4cac4e909b22652888c2a5222142a62fb951ea14b14d425784ba9e271bf488086d29e171c8436a4ecd8b364d82762c6510c21352e29181509a8f168437b424b863a092a69dc1f30bd1346e35284fc9a0b0b1ca1a42538c9a0e041294d03896e1a8a67ac6990d420c024dccf0b081e1054865484f849e213a4cdc415199123d62a586f690131abc266880927b1213e00b92f884a71be41b4417b87ea031405c817b095226e4766806700c2213c1298d58909f13746b183f71aed094e6b2840d1ad505ee766806700c205ec7378d0482f705ec4dc8ecd04a6008c00b85a10a96044447a44dd88023b12129c9b91d9a213c26e82530ded23d603095371a0d213e0308023002e045461f425380c6018442782531a35213e03083fb1cde340a129c4cb0186018401288f504a6343467a90a9109e555c1988d4b045a351a129c017004a094c0f948f5899601846868d3b0bd6555c47a81eb13353b3676684151e264292854c023002e043a852c0671cde3a9a766cf131372019c7668f0ba14a106c8544ecd87ea54d403389b91e2605ec0318f0b0b4e3b32789c40908060ff44dc817b07ea031405c8063216a3c4c25485a702563dfa30acea10c2a3412799c16b03813b1e0b491e29acf1e841624d1599fe3a042018e8482f705ec1fa80270046005c68a854b07923b1c08b8d669e3b1abc3694ec78046005c08b806700c23b1c68284131d313b1e20383f91a053456a9f8d149acf019c0308d091d460ff474f4d1582f6137403395331a2a359caad946c9acf02e40be81c29a2b008c00b854b022105ee26e817b1d8e556c03380610a9e018c6b28d671a2a161426385a913293b1eaaa806709e905ee0318ec71e3a10242038f3307ea1374763953f1e3a0ff420484072956153c75b817b0b4a04ac7c64f1d9d8e019c031955f1e32107478e555f89ba54fc2a7955f2ac146b68d686d0aac3019c7518cd902f61bdaaafc4c7118d3b1e763953f87ea54d2763c4dd00ce01847638d6700c6345c26588c69d8f13742a7955f02f60fd4763806700c254fc20284111ab105ee0bd85aaaabf019c0308d051a121014686553380ce54ccaaf8ea308323a82aafc40708063abaa99c06700c254cc682555b80ce0184aaa915d2ab60ffc6bb555daaba33642098cc8aabb0ff42048407216d51b627a854f00ce018c0308d2b1ace51b468a84c71329556e033806122ba35eaaacc1d103f9555e0118017066e043aa55d4ab1999555620384090806439a8fbc26923ed213e127884eaa8f21d4912417b8046005c0bd810e9a8f351c11988f4aa7f019c0308d6b07f2358aa9dd20b040952ae01380170d4e0f32868c14b05660c9275dc6c72a7d245629a891489bb39bc26e4ea5a9564862685c67f058126e61fa8715804e005c1e444f589ea106420d90d089eb431c20e90ca89bb019c03084f51a0a1374750861588363a9a26ec4f509ba01840338d051d4a0314753841d1d46166c16589bd0c3a18544dc44f587ea031405c84f5080610242038eb71d663aec2cd84a889eb018468583f50e2a0b2c27a85051a111c56030806319ee54ec67c812d1a12166c38a8d06aa7716742cf95339a120ffc68344dd8b021372762c3fb1ab9343e37c857c99fb16e42f344dd87ea031405c8cfd09523b1416580611a1e13746b952358fc61dd2767c5b50bb533f676283f5018a02e403392351d9e107467e84a9218d3b3e1fa82cb09ba3b3a91ac40708123b141fa82cb018a02e428384a921cd47f63cc82c48c2b3b042be46118c2a1a5c30851a783223602877c3fd20bd3ff612781f29ebb402c119902a9d8f009c00b93f707953b16763841b08323b141fa8ecf8596019c28290d09d9b04ac7be4ecb8d561bf2763c2cb1d8e137627984dd13413b1e0338ec500c2343c6b34ec585960184200840307fe47f46bd4ec18d8a54ea71ac33d235d35e619883669ad30e7c2204d2f90ae349e3cc82be9a4748d436a4d0f87ea33f6165850492d702e40e494ca92b352f46a848ad8f36486238ac06700c234342008d0485971c5445682cb025635e4269896b0922019c03084ff086e0ed446a84ad097e248e3fc8821123714ec2c748ad85961c540958d691af2134c4b5849100ce01844b38995086e0ed429d858f2332130a38ac2cb1ad222b405c81c91af2134c4b5849100ce018449187152a9210dc1da95470d7a12b4a6384be8e2b0364062806700ca018c7658ecd1d8e3b042be846b0be61c544a6891b040925360098005234d248e4b582cb01b235a445680b903920314033806500c63ff47658ecd1d8e3b042be846b0be61c54104891b84e2)))) (q (q (ReplayFast.packedGroup 6 0xc9ab63c0b70392526ab62c2b9057600d2b61c08b0112062ab60c6d3164b1ac43578b24ad7f0d541c856bd830e062c07181c8ad770ce438853b790c24eda33fc6850cfe4e92b5cc62d0d455ade1aa8710ad6b06e41c95551aaa21bfab59c6130c1e5ac6246914ead5f57bc19f9550a40b079c90255bdab7a1e1ab56c2b306ba0c92b55c2b306ba0c8ab38c6e52ce15aa641e96a78f860de2b4cc1b12d320592b52c5570b19248e26a8922ad4716e42f451b18aae46c28b9c2390589201e407880722e55a8633c868529595a7e9128d27a21a215c3448d26a4cb19fc932569d8c7a21a2b4dc1ab02bd5a663b5877122ee1bbc34282c0ad1f18fcb47541d8a7e5072afcc5552bf15a5e19f8700ad2b07ac52153a183524e82b49c2770ce15a46b4885370a662ffab48cc290a7a2fdab47c1eb280d5a360728672ad1707ac52456898abe155460c5687854a52b2b42c6ab0d5e304ab41c69f064555fe152957f02c55a0629e8a2aacff450430853e3836253328d7d1af02764f8ab3ec6a505661b0c351567ba2ee58ea390c7210da159e6159832aacef18fc41e54b7a96e20c2b3ac4af095a304251cc1eb147159ce40d87dc8c2f084430b51918dfa46442c650f78f4243dab38c4af291559be1df93fc982b157c60a4bf38a6a150429d8bf2acdb06c49d0566b81260592b34c4e916ad599e34786910c194cb60a8932d064d5996a4f84c2acc720e43ee56618aae1bf2b2fc541109559760f592158b6a1ab490a565b854a1aec38b5659867246a2b2bd4a30589492e9258676acab155c39355afab5e5092b29c6c309fe1b625e9c4d909da2f4ab26d64d10d159461989302ac9f07acb03d60721f134be69786d2ac9b1ffca52564ba93e5292b24c2c505821a2c33f84c10bae1b42b23c6bf0e19591627d86d8ac371ab4b0d56438922190c33940ab809e02aab20c6432c7f0a2c33a563d83d658ee15282beaa070ec4a8156399ace1bbab1bccfd0c2219d48ae91c4ac6b0cb4981563383d60b121d9c033003e0ecab18c09308c558be07982a0ac5b1284337562b8662052c29486930ded501ea0386eea2130cb41598351064934ee88482448fd7024c43487eb08c50ece1d983a51a7528462a0853b0a86284294ec1b1253958a6321828b0ce1588619f929c906720c441987a10ffe5884161562785160952b12c4e92bab5374aea562384aa096402791e301ce19daae3c4d517dd4e8619f95c686ef1dc43e481b1065e455c191813b06724e841bb809105160962b10c68b098146463219190ac3f5374aff53cda79a1652adac47d2b69587625a814d0a51586e30c86d0ac331e7c3d087ff0dde1a0c260561786ba58563638710a7e34fc426049238aae248ca125403a806130a60ecc1d1865584e1df96118c7a522ab07c557288d5836219804b08754cb60a8932caaf755ec3884a1d89b22872b05c15122ad58268a385dcac0f0a946975605a7764f9ab01d18d2849580630e8ac0abff211c3695423a8461632afec4f709f22f7aafdc67d232d57e62ab8c0ca7371aac9cd55f786664c0a4b9c17b12e5564e3579592abeb00c400f8114a49349243694c1d89aa3072af9c30f191557c634582beabdf1adc19f86feabdb03c40c455eb902621f437e55e9a51219caaf3d1932619579619e922523064c328c4d189272d578e3ff8830a227444c9cb55e18d8a185aaefc3b32bbb0e942f255dba32a1bfaaecc2fb2baf040c0a855d58da6574e42b95d18f321fe4acb55cf8d1612f2ae6c4d32941572e0f383b50bd1572669786d4ab8f1e6c8c755a78dc6569aae2c8570da9342e41e87cd10ae45dc68586d0aa4b04eca9255c3836205929f0d3e102c95706a0184c0ab7f1b0430655bda2ee0b12423d1fd10ad13d627a8846ab775674260473b81be1ceaadcc01f03f156de34786f6ab6b122433951b5895a46d28b5d16b0da956ce8b5859490eb21d436955b18aae466ca1251b58d5e46d2ad7c8010f42463aad6ce7d1d1a1bec74455ab8f9a56a68bb918eab4f20f442b9224a9af1b8c41e885729ad569642b86ceab473a1472485891d1156860bd8890ab3f130caced49d058950760d88595283a057aacdc4250c21566635f871089cf139c27484d517b1565e9f884bcab2b1b8c35593a4ab27137c9d254cf8a86533aa8ec0d92a3953be2a594ee88cb1514232417189ee05c23c0c1990f010a36068828c9c7703a403d4e299c7638a2ac8c0df052151be02e946ea8d711b4a35514d833e4532783c26b1e0d4dce23c9372a33f11bc8cf471d81b21c728a8c0d722a15556248955489bb102426e49198a6a2462a85c19b2a1551ce23c9472812f034c04b558f84f251929bcc54b26f1145625885148a2314cc288510581ba4412881c0db2205563623a844690ef11c443b487184da21c2437c05f10dd557e234955eab17040c92b544b850a512aac4c33f1091509629d9424a8f3039ca3c53d78a6a4f5a429c0cd10a5458e1969162849709fc12548fd8c8223f24a2c6e71289443e13e910e91f723ec0f589b6ab0f17dca9455858a521a84194558385020322ac0c48b271555fe8bc82c0aafb1b8c37289b4aaf71a6c1915579837a536aabbc1d5042155d61ab9510aae709dc10b5571805e006c0fc494d83aa0852103c94d040d55be34f86128b27068c2c9556d871a54d21efc39b07bd) (ReplayFast.packedGroup 6 0x5e5e30e8ac8abbb0524aee57958afa14aabc3c0c72f0d5e4e13a827b0c695e462dd8cfd0ca2517c31a578f809601e2bb0c5bb2ec15e368148df104723e82bb0c5e72f025d82bc5d3b52eef5ddc92797898b765e02bc3c0bd05415dce353833511ea5dcabc2d201012f010404b5773866a1a9cbb986f6adef5e249da41d98d3e0764b7b5773af0e06e4bb99784af0f0cd43539787053655141c985bb06160b8416b83a70d455e262dd94092ed95e1e9da938d24e24ed49c697870a923554ba5538d805e4e32bc3c3352f0a0a6caa2839306a20c2abc2c5bb0a924ed4bbb9783a49e5e0602b85e4aeff0e9401a577dab6a113abbdce551a1204ac71957798c961efc3de57778b7618d431c86550766113abbac29b04b942f623990bcaee70a6cb7a5771866a4fda1d8c3b1089d30a62dd974698235a24608855718511e6e3cd82beaed705dc37b4c21987a3082bb3c28304253556bb38d552ed6013c0f985bf0bc95dbe19e8374aedb16ec9f5863903ae5d8abb3c6a7066e23d404f8d552ece17aabb5cd550bd55da682a90830df6421abb3c2512de95d66364975d0d4549be52f8a7306762a1280cd75924de293a5e9c4f717a53ece81d8fb304624062bb2c2fd020e1a8aa18c0bb06cd3ea68188fa9046240426aac0511aaa50c46aa975f0ced5d8e31c865704595d862dd8639249e179abaec2b52eb95d7e02892c4ae8f5d1c31a575d856e00d2badc481095135566aa8251013e0cdc35388f52deb5bd433b5759867e0d14530575782f622f2baac28504255bd625484830ce141fe35596f49e271aac789506b8cfa12ea6aac0510b7b179c2de83c881370cdc32a86512e8e18bc1128223011a086c01385bb045e5d542f285e728be093404d8677175f10ac4e0c6d9136744b4361830492bb27044d985511349026e2f381e70d4e23d404d906f0e665d242788bae8e67136c533409b8bca055c187809b0bca1a9c10987332eb20c3c47a85011bf640c483a8fe120d6355406885f300724e1a04dc42d085e026c83a839f084641aa399d75b0bce079c2f286a711ea055cbab895d061e41dc6fe8733224641fc22a84eb15351cce39984a5019125764ae9749132a24fababc5e52eb25d5abadc5e50d4e23d4bac906f2ead5d661e183f2aeaf055c187908508561ccabaac6a7066e23d432a9747004e16ec9da945f049a179433b91672ea712a407891b924e2060a04dcdfb206241d483d80d108aa11a404d5751867a0c5215ec2bd25295d3e02a8114ae9b152c98140ff81fe0404351506f957e13dc5654b4d8d562d32399d0770e660e7c8375033856e0be2399d07720de40cc6fe907f08e2034422a809b88861ccc04d574ba372060aba4d217067a579aba3c3370b761a9c31c84890bca0e94aa1844e92bb2574929892aa32b4654af7478183a21e02a77c09f03114efe9df80c9013e53baaeec4b50a51561618796ce98471ab461154b389b252ca013c3370b76089c31a8027291a052c2a49585064e0a1c385932aa91b16ec11386350c721224aee844ea1ab0cfca4640278d4e435411385bb0c7218d4244808f089e009c11397430cae03221a9c35301915d162a59154ae870cdc04f829904b15d0627784db17255cfe27784db17b12ebe26d8baeade312bc29a96f0ae7b10ecb069130ad3f07acb4f573b82f623cab9cc14b0a5930863598c20ae6f02ec1b457358b5216c42b993beae67128421d57318a6a150459d572f84f20da2b96c33f06e55c861df9720ae570c1436d56c380320454b615729893e16c2b93c6c32c895bc6b788866a4371ad490d86fc969b1ad435b8b4cae4b553c37f57238d825912b90c3bd179d5c7e1af86610e1d5c762b98712a78b152c9e2870ca45748acaca8b5ea4cb49942ee4ee382363b8ab8dc55f0a1d486e90d84cea35f12bc287c85710aa203487f91af0a1d4e6e3fc919090eb1aac43a487b8e024e6c43d539f89be4e7aa46c53b0aaa52349118848ace315045fd55c589d214ec33f883d2ce2175cae2571981be125ab8bc1eb0cfd5c5632c94e50ce24ca433747338f961ccab89c61915755c46a4e84c0ad6b5ad4064570f877e0ef45e454538d6a12c42af9453232d5c3618294c0ae1707ac52552c980a64b22b84c67d10895c1e27595cf8f9a45143fd95ceae0b14ecb1c541789c214cc9208551282d46568ca963aab7b07acade82448eb31d64414570381d20632b80d19d2dff50bc16056fd8f321d4ab7dc4870aed4b5e03392d6a77b06d49de56bd82965af2403c4b10aa2201c92056f9854a527ab7bc5e500ae07caa63c4ad298d5bd636991010dfd4e7e357939eade71b143875191904221e48c856f1a30a143ab77c4ff22594d4e00e9352addb466c85251918d6a155c8c852cda59a01440c5549fa93e2462b75d4d10bc946fe8df83c8add30b7419156e78d662f5ab72c02f006612dab71c0bd0af95b8627895d4adbf153c38856dd854a0b42b6dc4d917d15b660da8378adaf13b41dc91b321495b568b686d2a59b061c966818aada7007401983c8a87b4e9433e948aa76f1a9c2dc943c8cff4edc3d0867f057d5236257948c8043022c01096ca89cf5b1419144d789ce2f4c26b56d18aae400226bcbe309ae30625b0c6ab0d621ab45b056cfa4ae0bdab66c4870912591ab5ec3312d795b2e1928327011a5b12b64c08b011a)) (q (ReplayFast.packedGroup 6 0x364c6c48d9508f207341cd83f923dd344ec1b8d129a233444098812b1de93446688812d1a9160de098812b1df560d610b821305ca077ac19c5bb2f264a82c18c335031151fea3f822c9d4f3acc2018ea6b05f121ca89582d873e142c2234cf7825a33dac15c50902a160a6a3f916e86fb0df437b4e37825638dac13c5f32a510fae20f83eab04b1e4c8814db1810a020c6d851cb84ce472cac8535b9b2236046c18d8926b6362a15ec03300620af2c11c26105214d9e0769366b04301242f281f89f233e442f98faf0bae422a7f4c3372e993e467c885d71fd1607e0ee827d04216076abb8049017644c2c0dc0470229606624283ab07e5605e2f895210efa20ec3115815a7260f74c09c00f002607f2b39d6730c91163623d846f0b19604623d864eb01f151c2b88528a4cb0a1410b4d279a4e19ec9324d279a4e1b42c06c5432ba9602e06b8f6700dd1c8e8b487231e395ace2348496a38316e467e94d52382015cb59820d03e521ee26f887a9087210c8cb57f9890e113abf9c6c92fe3170430757edab6a195431956df889a149ab5dc643275549a61999268a603015c6f2517d89b25f849e9513580c65b2c0818034a1c311cc236847b21c143960b781508e7f016439f479581be0a3c24b87f50f29433e22880429f17023413e80c89d7711c41cf83da937b107c87241e5845a0794319493f8206352a1bfc37f0ded24d60cf9300925716ec31a49258ca619c2485c6530c69160e4638899121653a446a858309c2433a485c5831132140409089bd0596153c388833911aa1af415282d12fda1e92482c3392dbd1d5606b806e8b07160c2a782cb113223543aa97f912491d5616588d51d761d54bfc893e8eab3cc446a4583913226f446a85832d6e536479889048b07226449a88d50eaa160c0da890b1d765f54495475591aa22643aa890b1d7624ac798c53b2fa91d5649a80b90392019c01180170eaa132c08a8e4e8eab23542708f31233a1f143aa81329e6322644de96ba9a331abc7524935913226f446a80b900c6138489a89351a323cc40958f8b03920e0c3885135859614024e6c3392fb526562e093b8913322644ca86cd0a0126564ca88c6934b152419a9302932b238c46a97f10595257635a917d0e01226673780c50afa23540338063134a273489a89a5132a4f4c42b87f90d56235473780c50afa02e403180611d6a257429d977b03863a9425e8157095622624cac995226b269473780c50afa26f489a86d9134144d646a806700c627362ab9134934b26f44d288d509c21b64bf989cca7bb1a841924efd8a76589249ac06700c63bf484184c920d91c2634d869902964f741988708913322649ee8934b01314f441e580781be0de2b5ec5492d7960160a5980386620c92c00c43f0c650c5e1538316afff13dca5657fb8c7a564abfcc4df2fe75fcc78e49bd918e23544de86a909be1b4cbf9c8572fdb1fe4a124fff895a13324ded7f31ffe1b1c49289a1137a433e0318023002e045428081211c653ffe46a97f3139a5fb4062857d0a7626844de806700ca018cbfc8fff1e62433cbfd97fd90f21fe4a5257fb8d52465c37e82c90bee249436489c8aff31404bf9c8d52fe60b2abfbc54926055fd61fe90b492bb23544ae85570aaa263abf7c17b2fdd5fce35f88c72fe3155c47457ef92ce155c4ba57ed939a155c4d057eb8046539c37b8335029d5fa62a184c2afcf1b9c1538716859f0ab419d82ceafcb194cbf1c29b0ce15f8642b97df8ff245a2beec06700ca3b12bedc06700ca018c36495db0d3e0c029d7c32f275d5ce69dc82272d0526f64ca84d51379558e30497548e37073438d9562ab23099cac84f0783323c1a85ec54f21795a9e2a49738aa3f0cbca8f55dd8a9257728f3c05b23cd4df60c9937ca3df17dc8f790a8a2e745cc11fc6e9047a08fcb535173907a1f343e1917722e60de2becc29905260322bebc5370f995ee62a397b8afab5504a5257d380aa459c08857d18d7e1c341439598af9f011c03b57cd894e5eeabe5d7150f515f2602a83c8af8f03c490957c5837e5eea9e0d3c10da14f0e32f93c2af87197c06457c18cc21c4abdfc57326755ef613d9464af770d6406457b98ae216b2b5fc32d2d7d5bfeb7f976eaf6f06c429f858eaf6b155442457b38116023c2964d6988e6142c6b457b185c21a8abd7c6990d360432010c3310116023405f932b00415eb629a8541173925f629a854112f916f62de85eaaf571a7c34b82fa98431aac61057738c0e1a8aba9c335037a4deaba5c4af09815d1e29d85411791576e36486129aab14f4ac94c3d8b7e07bc2f3409baf420cdc353809b0ded112605d81c881375dccbd08d552f5615242a5974b0b765d1c61e95db01361124a2f80312ea619caba5c5eb22ce5d3cba595132bb55d2ea8c974aaf57009cbd057a9856e46e2bd3c5bf0bcd5df601a81472d9530f62a497472bb6517cbbe4c23987a308aaedc09b27d5500619e95db242d405617386a29f57153ca0083749bfb3eac6fe823720295e9619888f4aeff1b9c93050318ca218d2808c1e7242d3e6e045808d065137be8089031046637ea6f2c08f2efd37266e490071bde08dc7cf4dc99b9208c411c8de49b9337241198f9aaf470cf418b57a18b765024bb0579f8a761652bcec04900f15e6e05b80bf05415e6605c80c30541) (q (ReplayFast.packedGroup 6 0xa2c0b5806300c239bc448941f2192243c1c58768912305ac2308677121225d44b384ad0dea1ad4371866f0c861a949a086fd10f22134bcc82a7065e24ba3b4d553128d11864a284610b3e166c0bd896700c6018473784db2ef511860bd8461128a05ac03380650e2a168499c92bd12e211964c090bb1fe617cc8534461928a259c48489750d6a258c248816b0186019c032806300c2005c01286a50d9a4c0ca3c8769128e1184ad083372f4a08b41b3892f20620cf44b88d571fde5c94850446192ea251c371806700ca151444893c711e619042328093107a212c3938e1d1c1e375c43c87e9067e0e6c37e846108ea47c2448c975128e030c0308367125e0cf46ab8e050e4e428431e883a8ed325d406186a5234a0cb48aa8335121e24bc1b588f311220d140498e0482d724240b586d909a605ec4ba8967095a1b8c38a896326721504a2c961112d905ae2a7890902d605ec4ba89670abe25a20b5c6c30d32251448486a50a8e4c0c29497eb02f625d44878963128e0cfc0b5895b12ae16b20b5c6a50a8e5fac4a380230b56068c0b595a106ea053c2a287c3278e1da4b35973a92b71b5c2d38e6f2995255e05c8f32928b242416597ef11a92426a7494870ca661c4b23866f0a9e166c16548fd883e179246cc6af2965234625684d9097907ee87c918321e9056e0fd815b0112022c7cd81831c45056eb70815a8b331aac8de41fb816e07ec0e48599116b6294723459983f6166446c88d1116a2216153949e83f716640d1815b016e0234c4d8885038207ec1459491115623f44bc8331128a24244ab86192062256a484c3792d521f1442c890892f3221405b81c10a9652d2455c089011a4c820fdc0b7110a0704c4d8019005622acc5981fa9157221496d86770b4e22ac922815a915702340448257117e22ac2778dee910b221400c8029037a043cc4d9411003200ac0fd808d11562664c568e4b1cb522160de9411071a0064014810f0112221446288ab0126363a484c9090a6e43f44bc4909a1fa264a47ec90911fa28f2494c63d2b81166649480b70382022c04781c30a8e14b43508e470d321a4c295802924ae222c2cc837f07120bea494c15b0d9a02fc047802d005200640458549298614b42a792570d321a8493081bd0b3e16744c2802106ce490c49493db09e23c4a494c02924ae023c0448929131a53ac4d452618a9200a405b81c9066a5b0a7cdc0290032045272ec0c1011e022cbca4e4b846e08cc72e4e47865a3e6a0adc08d2062056c060802d07e538e634d869f0c1920ee01c8629307e20ec398493b8a7e4a72476cf7102563bda473c0390519232e15396fe917710244dc415b82b6239a1b8c1a91c89056ea5d82c7316a1a9405f80b7011e02240148019011622ec465941f05ba0b5c1b88e47116a0cc4c5398b1110a043c0e088ed054222ac0d4893b0dc660e471c815b22e5391ec5a88cb017e0c44a43836686e30ce47cd88b5054e22ec05f8089011a1bdc723825b309e079c1459535057e526c3cc88850f8606a41b84e478dee14c437388ab313623744cc863f24c125f66a38676919762d4a5d808b011a59e445a86c30052006408a88bb016e02240458e47110a060c0e488cb0db21674bea94c312f9391e05b808d0116055c0d481c11c72391c1898e4aae4b17c42f9972502563c02a5dd4bb060a62d68d2888b017e4694046808b252e0d54aad98a58d3e6292c59c337294d35b62f98d6cb163023404582b322ad3d763cc963a9beb3d746fa58af817e222c1b1556f8d3655bac56c089011a362c6c382311b1962ae6c385d71b2562a62be85470a59629e046808b06ba59e2c52c08f011a18e2c51d1f507b96286060857ca52f02340459296a4cf02340459266a52f0cb4193486f90de4a5ca8555158d8a1964a8a589f84f20322b5ac3372d6962762dd8031044e0aec9dc931122ae12240a6844eb13702340479310b133089c197951f04b603948f15725867a5c94bb75897850e18d2c4ac0e90e81624e2469334b1231a94281588f8a4615dac46c63d1a4d622e358878f2c755a56b4a8ab8b113052c88456b5afb25ad2c43d67307c1618631f9860b10b06f42d55883844e50b2c40c26304091f3e3ea87ceb0ff107c669587d83ae4c02961c04b258561eebde866eb0f3129433b58778cba19c2bd9d7b30aed472e06f91cab0eb1adc3718345237961ce2e08634b0e3194cc29c66f30a619c2c37d2652ae619c277fcfe51dfe0b2482c586d8b82198c31a5627867643d41b9821b2c4d61ae04f825cb0d3150c8a2586786761b9c88c586581fe00d2bb2c2fd2eca495ac31c355071d61860f58d26b0bf4ff4ad2585d8cc655d2bdec48f2f79616e247848726fd616636286630c1d615e17191d889cf00cc0158025003a0cc4273585583aa3afab4fc6ab0c7e5a7ac29d6472652462a765c5551d9561462a3854b02a1613e37a8258b09b013c9624315868a0ab418a4d4b844e0c9c191869f0212352c31c50318b8240c2c25c04d25896126328937eb08f023414097c6b08b1bcc3788186b087413c2f98fd6b08309bc10451f18be609bc8f8558788f2561ac1fc0cd00dd60f623f83f0ae13155487f91852e121bf21ddc3bb25f160ee2a1883cb07336346c48d831b0a36546cb805d2526063c06d847123aa51f2c1bc01f00ed47be018930a9a93) (ReplayFast.packedGroup 6 0x56c31093db0bae363406f929d0be6362414294470912365c63f93cf219d511e074806101914fce06c806ea53b4a741ee53db9b1e188413d8c4f2ad94dce6cb924d8c5e362a310d35f1b3644bc6c9839b269e36840d385ef287236343ee92a5107262ac31086cd249a363a9afc0e907a61244269935f086601ea9afc04b22654d4606f8498a69f100c1ff83f719e24c866cd912f1b254bae1718d8ea5bf17bc6c998ab07f650e494ed6630c454986c0f924385ba363a919d1411b29486e1cf839d1b2a364c211807ca3af01743a281fd0ef6004c22346478df2199c3238da0a37f0214aac4741a86a360a2acc0ed0ab20fd43a0455984e211e42fb85590bee11e48fa920b07ba004c85451b781be09c42019586a307036c0ca90fc85e70bcc6c58f79a9e647da179c48b00c2313c13f9445064203a4a878d85032236040aa937526ee14641798f7928fd43f62f88263214e0034a7a50a784c6017473649a98be242844d44ffd9b3217b413190a102b601a41458c4f251611ac237846d1b2a36846ce806706fe361407a91391b2204ac6c08ffd22814286000800d26a10dfe2f6848b00ce18246c48d9f04c6056c32e929f019236640748cf108360e2c6cb837f22810e2e043846925150dfe6cf8d9901d233c420d86091b1217b4627838b1b223ff46c0837f0592364cc2091d727013ff61f2815b0bfe17b40338ffd058e61048f0872900de00dc92b81072eb10e2e074848b189e1c2c95892ab087a147c1bf935d05d70bac094437f8c1217fc3028c4f07165404317935b050e1c2c1bf836906ce0acc351851f236d3ff692394fb020a4d72628cd8105de491a41bcd9f034f3ff4ac885ef0802099c23581a707ba1f7440d9372834f099c2f7840108d6621c13385ef08d6069c2acc83f0c91069e007826701be3ff414785ef080211ac02f8c51106e188c313863f26e61efc3f087450fda5c6424c853d034e156426f94469ffb099c3c687e126e53fce2fb839b08f20f8a18bd3f3062d3de619b809f03193da62c48f689d8718fc31e8afe9a4b04b47154b6b9ef234940978ec296bf43e45af4b2996520d145b54e25825e04c47124fefa8ae3a727cdcf9b1d56115c6cc4f9b88b611446cb4f959f363e541328f989f3709841358f9c9e6703649758c7e9c3b036c94143cd8ca219ba04ac3cd05360254c0d897893731234ab1860900660fca04ac095053626e262cc46b0b160ffc24c4981803e0fb2395c48d2b1d025604a83cd05364db44bc40959302387401d829b045e3164066983f0e56480404a8157022625e270ece1d079a0a6c938897898b31a941878c589cbb392c24b4e5b88a231fc725c7ef0fc6110a711c057079d045e02a81169c3b0a6c35295f298ff1144b594c69a28218ca4d4c27125150f36352829b061e31a44d4801b053a0f3406a80cd18fe4b7c62c43cd804600a49448c6901f631c44d486a72ae2322c01d829d053608bc1e68cb9825631fa1e6c0310036119c3538113269e07240ab8c590b02127c04a8cb90e721fd424c83f5081e0f346594c69853625e635289789353006c14e829b1351311e24683f2935344c44dc498da466125a4c0c29d07ea26344d48c69130233946658cd7081201f46234981935231a44c08cd3199210142048ccd26ce310a4c0c3f51301355ea42948104b531a663489a9131a0fd435383c7199531a6634829502b6216a634c9a907ea1a9c51cc3c719a526a6352829b061e26a420a8cbc93530a6c4d489b98d4a0c3c62049a987ea1c524c6c3f5131a103420789998e2a31324c6c3f50d4e0f1c1fa8cd308361c5462149818d4e0f1a4bcc30f18d125b6136864a92c71944bf8495b83b207d24abc33d067e2c724a3c947036a06ac4eb494794fa06a44f0416b8af6397406440c582d6031436c890926bd0e262cd80f107120722479c109029d1bf607697ce818b05ac06289090d2e52e486e84652731165e51c8a7e88cb5e4c32b867082d71a940b586f70cde195448484650a8e15fa232c66f0caa24242be416b818a19bc32a924b0cee05ac36c94b928ca242437a85b10af905ae0b5866f0ca2190c33b828b0a9e134c232933909fe165c981895b0dc6255c37e887910fe1f244798963234a25e44a38b9516ee0de419881a91415251e371828b128e25b24bcc2a72a9525b653a923b14c5251e35293c70662251c4b4c54313b123ce5ea88f30a822f124b1c54f0dfa21e43fc84ad24360484a528541165d256e4848a9492af1ad4b734947acee20f44a2c63d15d923ce5e288918c7a20f2232c89108c905ae062816b112244ec33b816b053a23ca0b5c66f0ca24c4c0b5884f09ba24bc85a83fd1aed24be20183f71ac505ae0b580c50cde195433b884f1ad626e4448928911e723cc02b93b5078d23ce1e391bf2769224600c802d31360f32427c7150ced05ae33b871502d51da6075807c8e2b03ac03d416b82b613d40b58d65081a3564232c66f0caa19dc062928908ca5d841e344658c561186a0483c682d719bc32a89090d4a26e420d816b0dee165c2bd854922ce0f1c9da805702223a821c5c517305d05ae4dc83c7276a015cb6986771ffa4ed2062c17b08c219bc328816b128a03140338065121225c41c593030e2a151c99c857f08c90e2e230866f0ca225c433b838b0b6a25b442793b4871724244ba84610cee))))) (q (q (q (ReplayFast.packedGroup 6 0x9c46d0802f189e45bc14c836327a20adc3838107305d5ae66c482631b1a09bc6c8825f2d72633c1b383811b1d633e1388da10912365c2468d95073e123c6ce82691b1609bc6c880b301ee0c441908d830a16542c3b2877b088d5ae613886671b414a461388da109064a4296fd2df04d23622383c7072d71530e38686970c6551660cf819b2985392e92b8d80873b11bc2488d971f36633c1ce8e4aa24f0654893420b8be209c4102877d0fea1efca2c4025805e51e423792e70bda016cc6a80251b1207746c5808504da39b2012d8d5005600941058085010e362c6cb8275090a6366b0880c931af33c4129c0ef317d082e138805b08de4b9c0e587d9243e482c40d820b0592363c6c8827904a563560158025033e06440ce8d9d1b0a3644245958e81f309c426585f701f1634e20d8d9ea97736440ce8d81033252eac68c5f707b94a766ca929d0bde367a94ecd95073611ac1fa910587ba47d43f89104886b364c6ca839b08d6017c04783f525ce121cc688da1086a361494e806101d65844943928d04f236246c58d910bee064cc51826aa53b124421b4435892215ac07784350b3a4a740e458d1890e124413d9611086d405615b81072029633e97384911b2e3e6c2348494b19b123413d96632c215f0e143806101d60e04b3197c306d1484e13d9212b19704946c758c981da01eac63c25f04ce58446c658c5a3aa53fac5dc7151b194b9e06c80dd317547ce1fa842f1b3e4b9c6c951f1859217cc20484cb23e2004c8f949a984e226a2c61c5c10c5e183ac60c62f1b2d62fe0958d84b17b036c06b98bb9b0a15ac67858b184ce0a42c49d2431b215fc623c846f08ea36546cc8d972ac710948a0552f89960f82a96c00f1b160f8c2f69484a8d7607c0428d8aa62b0b1c10852d980ce056c064944504be0a0c13c8d8b1b1236340e892d9040a1df43df9314a8b309c4233848b08fe12143268d9d1b32365c20d80d90716157424c53db81b21cfa9afc49d250d49860ee8d8b006600ac012826d1b42498489c8d9d09963654990c609188d498613097f11b1946ee0ad91bb1b224b7c9308d8aa377099413991baa5bf098413691bb9b1a36840798483250d081e20485f3040d44ce2438d9c80e703ac13b821322621b246c0856b1b0a621c6cf80370092012cc558d8f05ba36448998d931b3e3664206856b1b0a037402d80eb00f662cc2148d9508d60e6c03987d723ea1f4413583c11b1654b47cd51338ad636149b398b08c4b03bc99a462188d20e74221456b8ad636543128d9f0c42366c9af8d99085a364c1cd8d8f255244ccc55801d003604946c084c923765d5496f8da0a3775a8c554456b8ad6189497591ba90330a14c49456b9b3e189403080e90ad636740ad848b01920a14943807b084e19d22b5cd81264215ac2f686252a5e36446d086fb033a03a43108d9b098e4f6c40c946b1b32447e2139837223d4f6e40d86252642368423d952f1b221bec139864aa6431894a2c95628ad73684312952f1b2236040ce86211b36131c23d86252a5e364437d827301d21934420881728d615ac6cc8581084e4c221efc2c925261df43ef84c907bd18966c48d9f01d24c846d086251b1a4a9403d91311b0e0fd402593da8c4b18946ca8d9f01d201ec95483f5084662de6c393dbb156605a990cd891b3e03a49908d8d0c4a3654c5b807b2552108cc5585eb288d18966cf86211b364d7c6cc842d1b260e6c20285f304c64aa46c398ab039a1892310cd9f01d24d9c03d92a91b3210a46c386211b294c866cf815b04f619b46cc93db1b2a1234b0846218c424d7c990552f9b1e0a0c16e952f226562e61fa841507da0e8c6c950cf873a433ac5bc48d01d201840469582a5b3056c2f985f11b2a4b646d058b58bda62b46cc827d1b1609dc6c682851b42016c12f947d1036193406386f90df636742be859f0b3662ce6c298b1825a366ac56c27d1b16021413b8d8d050a368402d825f01be11bc73658a7833a016c16490030fb247ac90580110415400e005800d2005629612f827704f236246c881d1059203e6105874d01f1621e0c8819330e336041778d90b07308c4147582f82563602bf8c0ef1b0a03acbf7c12b19e15fae6cb98191b295f3e1c092d0af3304aca3c5795899651e2b9dc7d52486441c8798d950bda0f842048d9eae4b48246c7512788da449ab7fcd9905aa03b42128d8519e25b9e0988d9aada711bc6cc56c38e1618bcc54857ea3cb363c8f28d86ad6703b4b54c0eb0ced59e688d8d98acc7056c6cf561180c203ac064493f927e148c9bd833102a957ce20184071b32166c6cd55a183260994413426b810a09ac3ec5591815e02c4235846908da11bc6ca8d971b3a368404798192f7a0dfc6c6529184c609a46c692911b155566241870b2aa7166c2be5501815e02c416a80ef08d611a4236846f1b1a36546cb8d9d1b420dfcc0c54f58756446aa1fd295287d53ce6c794eb85c63602039c3dd287217b42f98da11b1201ccbaa54c39b0252eeac58d82a9730fdc6c9804b07ea01e2a59c5f31b3d527e07482d519e24d3c01d93f2a8f3491c6c0545983aa361c0f08072a88f362c6c38d8d04ae08c452241e183c207746c581e7017a03ac6c682570462511c2118d9f0bd262ac52254478066453a9e7d14f017a01da94ec38d1b1d18861cd934f08d6) (ReplayFast.packedGroup 6 0x4ac2128d851b325644973878325e349fc6c492eb8c1219d293fd0a123d143ee2b5842931651e0e0d78d8100b61114018878304ee09e413a8d891b22362c0ce808525e21f649738d99229e1094213930a8e9b1d34a7f4783835e3604011802931b11e060148023019206bc6c0802f189e067c0c881971b3a36146c190fb0212182c109464f835e360401487811b1a1e0c6c482770c9e4a1cb0898d6a24309dc3dbc02f2629193e3c08d8d0f06362413b81af1b020674042805b088a00bc233848b091a02d490f8d9d1b421ee440d92770df60b1c32785ed04311e0e0d78d81033a021402d844505921e0c233848b091a02d46ce8da10f7249da3c0c1af1b020674042805b088a00c493f8d830f02365c9758d8905924c5c97887b70fb20d2c1a7938508d211cc1b686f91b0a36646ce932f0292448298bc46709161234a3e8d9d262e3682975d27f1b06042c08481af1b02067402d802f189e182c97580c708ce122c246821928fa36746d082c7262f1eec93b52eb989e49fc6c181090216182c9754781a4fe360c08581090062313c24293170f02362298bc4850f0706bc6c084450062074416492f10f06087a978d20b25e253fa93fc1af1b02067419c821b01ee04ec93f81450a1257cc98b935aabe7122c2428d9d0a16365a98bc445035e36040ce805b262e51f440d80312be6368497585ed0c915bfe8f596b9858e085298bc03108ce4c5caf9c60907e54c5e6d08475224a365a93fc1af1b020674042805b088a1d8405a86231b124c5c93f54f599e24cfe9c08d9ea62f0a146d0846f1b325fc40d7803122364c2ea2a8cf0a4ff119c0188023005203241f986091b4211bcb7f914e8c471d7c90581d10592080a0d7c1af0c4636841428d8924fe0a046c5933f252549fe0d786231b420a146c481031b060a1c6c882811b160c4c0e88445262d188e0d786231b1a09d413b8d8b1b1249fc3ba930b0bda47da985d27f0eea06bc3118d8d04ee362413a8d8b03a24c2c8548d94a61706bc06392eb80620fca93fc1031b0606bc3118d8d04f2364413a8d8b062609dc6c481d1088a4baa3c0c60b07e5188e3118d891b1e0b8c0944623b17a57cc0d781031b06020c22286231b3a11ec3c08cf1319e15ac6c2805d317a487c3c991bf1b1609fc8818d90937b26a46cf4623b17a1114018801b005e5d6c237847908ea5ae46cc8d951b2e17b498589bd29ea0fd46c98cf11b3e4e04c5b872f0f2620e4147927f0c455d6e02e98bd2be606bc0818d830106111490f879323aa5d6c6c8878119e215ac8818d848f0357cc0818d83010611140d780c700625fac6ca85f70f015fae1f9914f0bda0fd4945575b818e02ec13f8d8b03a242a4b928d94abe706bc06380bb0206360c2228023005202b4058819b031e06646ce8d851b2244e42b5958f050636846788d8d1b125c946ca9587236e0fd4af9975b1b315c9696c8d9ea5bf365c8ebc5ed30311e0699f91e8835f06bcb928d908e0b119c246848f091236546ce982d1b2d06be96f8d8900ba040c6c18083088a06640d788170e0a119c246848f09121d146ca8d9d1b2e1decc164705835e205c0818d8303324b7c6c48083020e04142228c4f0f0217b49ae8d952fd6362c382862f1b3a365c23b850b23ad5fae22281d1062647dc98bc77525d747ec10f47058c5a18bc33186a331521c123c0c029004603240d788170206360c96f8d8900624bac3c097eb1b2d1e0601881af262e311c6ca88170206360c041844503324b7c6c4805d020a041c014802301924bac3a2877b073e017462784470a121c14351862d0f011c16382857ea62f06bc40b81031b06020c222819925be362402e80310052008c06492eb0e8a1dec6ce98d51b2e142c223839f262d63566c197eb80ba18bc3c0c7811b154bae9758d9d08ee4c5e6238d94a5d7311c6ca846b1b32129c329857c902f008c01480cb25ce03242418d98835f040c6c1819925be362422280f7004600a46d092eb01964b9c0648d9908fe12046ca8d9d0bee1bec0d78841302106be9738d990902367423e8d970a1602bc3b08817028215a40ab8581035e454c6c252eb9b424bac0818d83010611140cc92df1b120174b5c921f10364c5c6ce97eb319f17c46cf57eb8df61114c085317ad7200c498b8d9502524b7c6c485f70206360c041844503320b1c8f456b988f211d4bf552eba5d61b2409452eb820e041462785c10d454b7e97596b88c17180c30586a2888b097c017844525be0842bf7cd9905aa5b9e07696c3afde361296fd6e71b425b0c6ca8445016603dc0148c4f058e0adcc6785ed0cc619943838d9f020e12d46c0857f1b3a24d48a687511b2e1f7c317952f1b16100496f8d98b19f111412f9773805e084ab73c44504be00bc10882732dce3642b61c4452d86624c222803104e64c846d056e7a4861112b61c44504be5ae60178210aa17542c6cb5457880652e467853d1a29a3602948c2130e0f1804bb944459b1209a46c5826f1b221c1c19096b904e236842228d9d22df1c2cb6184b50afd11166c482691b1609c46d0862f1b2e09bc6c887070642360c18882631b1a00a412f96b92c2233c4011958f1b0a4a446cc80b301ee142ca8587650ef6111c222839f28ae36549c596e68e0f36241318d8d0052097cb5c961119e209bc6c880232b1e361406482691b16)) (q (ReplayFast.packedGroup 6 0x52cc086d39330260f8a07cc10d01f236840d78d81004600a413d881731b203e46d081af1b02065c04186471b2a016c22284670912123c24187451b2e36746cc87df06f5043607c8da1035e36040cb80830c8e365402d84451b1a62f43a087450fbe0434244848f0906365c6ce8d9906f70e7c265945707b504366c698bd035e36040cb84450106016c3a08745103a04346c486691b1e0b246c882c70c4603e46d0813b0062006c011802906f636743c087050c8e36540d78d810996065c01886f90ada1424285844f1b2d1e063238d95035e360409d80f91b4236343118669058e04346c482c91b22363c1bd8d9d099662f40cb84450106016c3a08745103a1cf43ae80f70f021be42b6850b31811e061b5862f0622542a1bdc029004600c400d870b25a20dac1bd96c522de0ca23a0c1af1b0204346c48669059236441638d8d0c4603e46d0813b0c8e3654018801b004600a423b84711b3a365c385862f0e0b0dacb62955a8cd3363431186471b2a06bc6c0802300521e046c686691b2262f407c8da1035e36040cb80830c8e365422280f723d6132c2648d9d1b36556433b46698c4662f407c8da1021a36240d78d81032e020c3238d9500b6111401180290cd21cf490f88730e821f8c3dd84cb0992362c6ce8d9b0e0a03243178d97073e111c28492ab0aee1be42ce834d06de3612334c6471b2a06bc6c0802300521e02311d8bd01f236840868d89035e36040cb86471b2a111407b80c7050e0a046c88d8b05920c4c3118741028a11dc2848d9d0cd215fa07cc10d1b1206bc6c081970c8e365422285f708f221bc07c8d8d317a446c164922f1b2103e643780c70c8e36540868d890bee06bc6c0819701ee09d413c8d8b1b220744c528313059203e42648871223636746cd877525ce1d746cc8ecd028921be3238d95021a36242fb81af1b0203dc011802921f642a406592e7317a3c1c0648d991b1a0b24240847d1b22363c6ce8d9707024bcc43750a98c8e365423c810d1b1217dc0d78d81032e020c02d8445243e1d148ea87df223642a4009812107c5446e3238d9508f206bc6c08197088a020c0868d890bee47a287dc6471b2a11e40868d890bee06bc6c081970106111416391e91e0f191c6ca81af1b0203dc011802901964b9c0648d99090211f46ce914d1b2d0436017810d1e0e62f4a558d8c9e0f0434783802f21f609f414182771b1636446c696b90e8143ee08697729e0f191c6ca81af1b02008c014846708f211ac6d08d99050a5f1c3dbd6e701910436017810d0506490c108410d821a367a3a0c6471b2a06bc6c08083032e03dc22291eb0992366c2658d9d00b6487c3dd873d0eba04fc18992bf02ae4df41b692b31b0904366c8813b0c8e36540d78d81004600a408682850e821e06233846b2fde03223a0c1af0c8e04ec0868285102e18042f68d81032e020c6ca805b088a03dc018801b004600a40178c4f243e1d1405a87bb0fbe452c3db89351b3a123c06497ef08020f741cf8d970e821be42bf84b52eb208423a0cf0724990436bd78e390c1a1a74086464f88fe3662323c781035e360408e864f1b1200c401481af1b021e041648d91088a43ec2f6911b26b633c491782c71b1e1d046c6838110b63664973836900b646fc6c594351b06020c945921f07ea206c323914e8e834d6c678911b21f617b42228031317a1d04246914f07ea42849454741888a62f488d90fb0bda46fc6c581af1b021e041648d91058e3684853938501060db43a05385b17a429c148800d2a761e42917c27904fe36346c598bd237d193e88d8781058e06bc6c0805b005e48bcc0f82111b1a362c14198bd1b220674327947d06761e4cc11535ba1f617b43c082c7035e3604017856b1b0a06449c28d91059236249ad8211084e62b46cc5385a6b606bc6c0856b1b0a064488d90fb004600a41f384272d6636646cf80c925ce0a1c13c82831b42363487e8d88a6b700c400d93cea67f02f48a7511ba67e446c6c8533fa67e33c405890fb0bda1e0416381af1b0200c401782c91b120844c569678a2374cfc67884670062008c01496b301920a1c6d0911b2da54cfe2338781058e06bc6c08023005200bca2a812b2fe236146d0944b1b120b246c882872a02032298bcd91288a362a985c1af1b02008c014930aa1f700c487d83f2a6174ca40798d91250e0b246c450fb8f020b1c0d78d81006200bc0638467091611fc24682191b3a36646d08d89033e4b9c1f78d8107ea43ec4de8cf08f0306bc6c0805b088a03dc018878108ce122c242847f1b3a365c6cc819f010e4b9c3a291eb0fea131c6cd930b07de0fd42108c7f1b254c2e3c0848b1b3a06bc6c08467033e11fc6cc92e701ee11142428d97010e47ac02d87450fea487c40d848d1b4202f400d85ed07ce01dc6788d9f083612642ab864c8f0300c43c0914ea5e315ac0968d849a1f4cfc6c947838eaa0014101478187ea06bc6c08031189e1e0c6c892f1015a02c40cf8191032e36746c28d830212042c3c08d8907e6343c9ae82d52e4a3682687c4450062313c1f985ed26ba08246d0877d0fea1efc24c864d0b02343a3c0c2830f014bc63c18d9107ea06bc6c084450062008c01490fb07e633c42f69455025610946c28d992b1e4b9cac892f08f070fd40d78d81088a00c4011819d07e617b487d8cf128aa) (q (ReplayFast.packedGroup 6 0xa0c6c68da11b2262f423a939131620d0c4b640f9832a51c2056c0f3242501ce01886471b2a03e46c1807308ce11dc23881491b3901ce0d78d81004600a41788d9d015a04346d0848f01925fbc03981231b0901ce056810d1b42188c1788d9d07b6042c0398d890c8e36540d78d8100b6111401180290ad65ef49a78cf11b1a4c140a687dd0fbe4754398811d0f0505363238d95269e04346d082f11b3a042c24780f91b0600c475d81498e0a365a091c0ad021a368431182f11b3a0f6c0398d890c8e36540d78d8100b6111400d819102561f64678812d23ea19a2086c1af1b02006c0868d8d02463614095916119e1048e05682f11b3a008c07c8d83021a36349568d99021601cc6c484450c8e36542fb934f2ce651ca086c6471b2a01cc6c485f705e2367405683db021606bc6c08445004600a408681911b0a15ac94f8cf1236e3662056c10b00e636243238d95035e36042228149015a05346d085f7314e364413c827f1b1a362c41b91f71b321df43ef94751fe6365c88e8d92815b031c08580731b120bc46ce86471b2a06bc6c080f7015a4b9cc5e8d991b1a4c2c13d8275024636846c5874f0bee63120a6c10b00e636240d78d81088a03dc14382811b22362c0ce82c92531052608580731b120bc46ce80f91b0606bc6c0844501ee148c6cb8087029205346d082871b220674940414d81f2360c1788d9d0a46365c284810b00e636243238d950bee4a3a0a4c0c702160bc46ce81af1b0203dc05692e7317a36646c6930b02461d243f1814c821701cc6c482f11b3a191c6ca81af1b0213246cd810b25ce62f41ed8d991b1a031c2cd930b04f609d42bb8da11b1617dca7f92350299042e3238d95035e36042648d9b00e636241788d9d01f2360c0118029021606440ce8d851b2215ac2ce874d19e236840a4929f1b3246dc6c69465070a54620a4c59d0176031c958857706b205240e3410b80e636243238d9504323644085827904fe0a1c6c68d8b1b4202140e885f72a55042e085862304123682085c0731b12042c16382191b22191c6ca94b300e6362407c8d83035e360402d8445005e46fc0fe8d8b039a0c84a1994351b0e517c117836d239a3632085c6471b2a01cc0858d888433191c6ca81af1b0201cc6c482c90217042c6d086232966111403991e91b11042e08580731b12191c6ca84450bee47a4104c6471b2a01cc6c485f70c860bc46ce80f91b06008c0148085010e23846c58d97090e148c06492ab0c625782085c0731b120bc46ce80f91b06191c6ca80c7021602140438d8b1b2e0a042918da10afe18c42fb95e111c1042e0398d89035e360402d84450fb2482c0858da105024a4c6c5410b8c8e365422285f7041101ce039810b04ee3634c5e81af1b020a0c6c8819d3169042e1788d9d00e609f46c58085088a09dc6c698bd035e360402d82831b2206743a2877b029a487c3dd80c701ee00bc0858d8506de5bfc0ce857f0df204841a6414d81f2360c3238d950a12148c43b8d96821701cc13e8d8b010a111413b8d8d317a06bc6c0805b050636440ce87450ef6031c1788d9d01f2360c3238d95021613246cd859d0e8215dc6cb850910ed042e03982771b1a62f40d78d81050636440ce827d1b16021422280f7005e5bfa039c2f11b3a03e46c1810b021206bc6c0844501ee008c014802f189e0f6c38e80731b421c1c311848f0432032416391eb032206746c28d910e164aac2be814d037e0d9a039c71d07c6191c6ca81af1b0203dc017807319e2100cbb985ed07c21f6c8a58211058e53e4c49471d87c60bc46ce80f91b06191c6ca81af1b02111401784c91b36047c3a88da100e633c40958d850b3a1d046cb874b0e391d4607c8d83021604240178c4f252101ce3238d95035e00bc1088d9f00e6069c6c6474d891e1c2c9584741890e623a382c523089d0f8e1788d9d035e360401180291b324a7c24087b687b7008c01480cb25ce03242408d9885e300bc1ed8d890e0a0a0c98a83db1b121c1414181af1b02067c3238d95099603e46c1810b0212111407b802f189e24d43a887df0e8247ac0428087001e362c6cb83e30bda086431882f10d451d06017874c8e0b0f6c6c4802f1b221c143a098bd1b1a09dc3a6cf070e9717b410947419b221d043238d9501ee06bc6c08705126a1d443ef874b07b636240cf84cb01f2360c084805b088a00bc8f5826b001e362c1f1827d0bda188c10c8da105f61b1c37d89a68e83191c6ca80f7035e360438289350ea21f7c3a583db1b12067c265805b088a1d048f5826b2a591d0607c8d830216313cc5e8d8d04ee60d42f68f068e0b0f6c6c491211b1a62f416381af1b02067c0178215316a08421edc1af1b020f6c164874d1b210f6e1ed8d8d0c8e36543828da10bee1d040d78d81033e132c22280f71e0e400c8f5474d87b636343238d950e0a36842fb87410a9e0b1c6c7838106d2591c18647418c8e36540d78d8101ee09d413c8d8b1b220b243a689348e0b0f6c6c681af1b02067c3238d95099603e46c1844501ee09ec40b862323d61c1416382c91b0a36441c280ef06c6051c0e0470587b6363413d8817035e36040cf86471b2a132c22280f723d604ac6c782c7059233c4be18d908cd3366c8f980788c47021404393728adb17dc08643dbb17a06bc6c0819f0c8e3654265844506f7) (ReplayFast.packedGroup 6 0x63c6788073189e000c01e803b1b26361c8e281d5287e0b1c17693d083c3063c678807328de081c6c882c72f320da41c28d84831f01846cf815b031e368417a839d03c2363413d865b019107861ce82f50bda07846ca818f1b42367c0ad806100e609ac6cc8483085a03246c9828505020a1c1fd8d891b1636449b38d9b07be392a135c39d05ea17b40f08d95031e36846cf815b00c211ac200826b050a032424486691b2e1fc41cf98a2873b188c1ce8d891b3e03ac6c680ed1b3207846ca840108d6032c17a85ed00be15ac6c2806100e6064421393510fe21fcc3f691f50f260f7438283e12206003c1cf8d931b22209c6cb804b24c23792213c2f5031e36840768d9901d6363406580bd0bda07846ca8d9f0ad636142c085891b3a109c1328435a5a63642213c191080211ac02f84270faa209c00783dc884f1e340da8290873b07846ca8d9f01da3664200846b01d6363406582f50bda15ac6c28263084d0bd60f08d951b3e15ac6c282f51b1217cc1ce80cb01d603b46c68d9904c611ac20084278292469cc0a439d83c236546cf82f51b1217cc0c78da102b615ac6c2806104d63634056827b0e3a36640648d9708d61004247839f220a3672135cd8903c2063c6d08d9f02b6018413580c90906191c6cc426b9b3e07846ca85f3031e36842b58d8505020a1c6c58d9104d647da1ccc04b22610bd60c78da10ad636141429265290a5d54a3d98871b1600746c39131010a07846ca805f019603ac0768d8d1b320984118846b23fd0bce1d183ab1b26365c2068c7e84db012492741e1ad66063c6d098cd1b1a12346cf815b0ad6361403080c904be0a1414082871b12362c6c881d103c217b4102826ba4161e4488141e18ad636140c78da1050e36440c982811b160214c668d8d050a362402e825f317a09ac6cc91030f1a209c2348d970756311a0c7cd9f02b60184039818f0bda17c42f78d891b2a09ac6cc92e708de07846c3804903aa51ec01a80bb07320e8c1d582f31b26365c1fa8e5a83c3367c0c785ef1b2a17c46c485ed04da02ec0f0821284db367c0c785ed0bde36541358d9908de4b9c2f88d89290a362c136815b0ad6361417983f5084610a46c98d9b0b1612641ce87f3090a1e4c94398391b190bce03b9437130109ae076911e831f063c1798d99085a4d9c6cd826b05ea35246c342f585e636640c78d9504d615646c4426b84d62384213818f1b2a11e46cf82f31b3210b46c983fb07360f743ef80ed00be056c2b58d85290a362c13682f5310e1d14c5e935f1b190bd6a428d8b2ae625346c682571b0e08c4523426b831e365423c8d9f05e636642168d9307f60e6c1ee91f500be190c0ad856b1b0a01840398611086a01240ea80350b86183417a86c91b024714c0f91c7032236346c58d91317a09aa21ac643031e184421382f31b3210b407680612d4610d424e8f8a886b367c1798d99085a62ac21380ed02b64d7ca23442785e663246cc42f3831e36546cf81a71b1a1c541798d9b031e36546cf81a71b1a1004973856b1b0a10bc6c98705253a47d46ce87f1086a109a179c2f311c2063c6ca8d9f08024b9c23c805f02b615ac6c28c590fe21fd48fa83dd07c20e7c26284c91b2e36746c08707090e631c3a242f3831e36546cf81a71b1a03ac20092e708f2190c0ad856b1b0a184494382f3088e364c2178d9b18b21fc48fa83dd07c20e7c26291331b2d111e0c78d950c8618441798d9f02b6069c6c680eb250e1004973856b1b0a1c1494e91f51b3a1fc4243842798fe365a179cd9f034e62ea0c7c643031e11fc337418f9b3e056c0c78d8905e63634075928685e75904076842700f5063e6cf815b318e15ac6c2818f1b3a06541798d91088e3634c5e874b2205111e0c78d9d05e6364437d8d9f02b6631c03080eb251a362c8fb877d0f7e6042179c47b1b3e056c2b58d852306363413c9610831f367c0ad98c70ad6361422380b10326063c6c882f31b05111e6cf815b318e111c6c698bd0e961d246c090fd2fe24bc46cd474b80ba367c0ad806100e61e443c6920b27220814a908d970396361c1d580490069111e6cf815b318e0184075928d2c22362c13c8d91088e0b243114447a3ee1de43dc87750fc603ac039874b0e9e1f94223834e8e9f47dc3ba91fb03a20cf410f474b80e61ddc1a584479b060c448dc85090a46365c23a921b088d1d262b58d8500e6440c6c891d31b1d1c76244827b2c211c1e6c28195031e36746c18487127e623a382c46b07ee4b92334c56b1b0a11ac2478d9d297216249a846479b2a362413192e708ce20dc6d0848f1b3a515ca2c94b33029188e0a48d8083bb3634c5e821303aa07746c392831b1511160cf81a130e10f6e2228d9d08da4b9ca408d8700760f6c2428d971b3e106c0378f330e62364c3fa83a3093216146cd842107dd0f6e1ed94ec888b122c1f984451b361064973839907460eac6c98d9708d2396a222d58131a6364cc0c803d1e66365a1f1d28707b755cc1a6c0ef1b0a363c171982e85e301cc2648c508433098c039872d24161e0c9a494548413124413198bd0bda0e2c6cb8ffd1b3d071e6c8836d24bd06be21584a8829b33c4091814980e6495a091c0d51b0a62f46c692e71b32363c1c6920728a904362049438821701947c58d8b0e5e1e4c39487e100b2056c0649287050a)))) (q (q (ReplayFast.packedGroup 6 0x6bc6c980031b2a0fd42108218835f00f420793f2821706640018d9500ce00940098d8904c6063c67898bd00b211fc0858d9f02b603241408d8b010a06bc3ec91bf0e5a17b49c091231b2506be08580031b2a019c23f8d9f02b6032414394ba8217071c0018d9503c236840018d9508fe019c0e3810b03ba51146c580131b12066401282631ef1042e0d78d97010e000c6ca847f0332019c01280131b12098cc5e8207237e042c98b4207800636540e381e18bda60f2085c199004a004c6c48263317a01cc08591e883bb364423f81a1032636746c293130b3e1ea42be41c79b42000c6ca847f033200940098d8904c6063c67898bd07ea109410c89bd1b3e1e4441f85f125b262c432683431b2106be0018d953032004c0018d9500ce47b4012828b1b4206bc144818f19e201cc0e3959b28aa491c36498c2838f000c91941af8006365423f97250333063c678814928aa000c6ca80672fe236840cc8d9d08da11cc6cc8d97084a47b432e941283335fc46d081491b0202c40018d95004a62f40c795811b2606646cc84252d860dfca304199831e33c405880031b2a00940098d8908d2103c6cb82093031000e03981990162000a08ec2c700e60474a3c41a780e6047c725419980263624a59818f19e2009413198bd05ea367a001d2570332366401280131b12098c0c78cf1317a36046c781a70bda06bc6d08d9f0906102417a915b08ee365c6ce96c30b3e071c21a82c930821de48f0914b0e5253e40018754838f06646cc859f099244dc3a08d9b0a2e0e240c592b4835f069c2f6818f19e200940098d891b0206646cc8263317a561c23c856d080e05ec8df84cb1b36362c6ce859b090215f4a2287a8834f360401280131b12098cc5e81a71b4217dc23c856d11c204848f441a79b0206646cc802500263624131818f19e2367c24185f311c2456c8ac8d971b3a5b0c2cf862f1b1647dc8f08729270251540d78d92833300940098d8904c6063c67898bd080611aca599528829b01643ec873f260a482c00281210405042e1648e4a8027053414280252c7e0534012810b04be0a146d0827d1b160a0c6c880c7317a063c6788073034e004c3c691030522363c6c2836d240e0494a2a4013810a62f40c78cf100b21dfc3e587e1104e568432581a10332361437c83471b3a360c2cf857b043e54fc28480132b1a365a0d3c25f050a368413e8d8b050636440c78cf1317a11e423a847b1b2a365c6ce841f1b3e364c9c087290e5e1e4c88182911b0a0db42cf932f02ae1d6c3a08d828217053413e8d8b004a62f408592831b0d042e0a682851b42367c0c78cf104fa019403981d502164c046c984152062504c54885ef1b29042e0ea8025031e33c40a6827d050a097c06380bf00ca01cc6cb810b2702364c02b8035075218ea0a6c065029a36648f68d97038e069c6ca41c7829a3664032847f038d069e0a68d9900ca069c6ce8481038f598c06441a7829a36640328d9f004a063c678815b0192120c6d085ef04ce51648ad414d80ca00941458d9f02b603240ee8d9f004a1244145814d25d636520a6c025034e19946d040259b1a00946cf412388064fca086d7991b0900960c78cf100e6056c01285ed021a36241f19481073a361c01d81231b2a17bc2048da100de122424787291b2e36743ea8ebb1b1e132ca759794824709dc0c78cf107b6193a086c02502b617c42f98da11b2a09ec96b4025804a237c012806700ca018cab7810d0d920bf40318d810186063c6788c4f04d504366c78025021a019c032861101865f3c1c094e506d104360c78cf100ca36240338d9500c6048c0398d912fb609bca2a82f508d65e646c78d991b0a0e34903402583c236840ad818f19e2082c0128d890c2209c4103928d0192362c0a68279010a47dc6c8920b021a05246c09455033a0b24bf8927e821b063c6788415083a364c6cd95812fe251bc6ce4025841607846d0815b031e33c4039928708ce00946ca8e3907be366423e84812376365c6ce810d238a361c1c59247024504360c78cf1073e04343ed87b9010e102413b8c4f058e111438c80d50246361417781c72a690f7e0c78cf10812056c0398c4f25ce0e2c6c391c503aa1b24a1f8d930e0a00f43ef873127e50096233827702b601cc42d848b07d20f9c6cc8d9d07be00dc8a4820d00490f7e0c78cf104ee056c42d8d9908364b9c9f9872f0e6220e43fa862709321b342c085850a0a366a105c15b031e33c41058d8907c609dca408d87073a0e2c6ca885b07b636621cec18f19e201ccc65812283bf077c109438b831e33c4204803b08ce01cc9c3806f1b2e1ca424387d51b3a0f84a9794f32f29082e0f08da1031e33c41388207251a362c0a691f723c21ca41058d9508f20bd2105c18f19e262e40c78cf100de00f40a48d9328aa0e8c21083ec840f09c40ad818f19e2031c233820705ea365442d848b090a36646ce8d9708360e2c105819b034207446c18d911b160c84a2f81cd1b0d0bd62049528840f063c0a641e182b6063c67880ad04f6366406492e708ce1234244848f1b2a365c6ce927b010e1f748fa91d5040e4e1c01d8d872902362433381e0840f056c0568d99031e33c42448d97091a365493d87df0e621f748ea91f5010e123c6ce846708364b9c13d866b03c23624303820727e509aeab698be840f) (ReplayFast.packedGroup 6 0x22c8ba86a70d4a03f4ba7981b01ea129428384d70992333231dc58b22e21772311c5dd050e1c2c2c5859f066a188c0c646278afe052c1b54623802e03f408a460789ca259a2eec2870e16162c2cf848f06ce052c2bf45c3825604b4679459f831260c46bc458b8a92152cab4456d8e160a1c2479139288a022c9959831123e1524908456b882a175c41d42b58d3e0adc15a96ea8ab30e441c797bd0e1d1326ab2844515390ebe1d7914e888f02ec0e04445aaca0ee4547443581c602a2213c5432b3d101e83586d287d316ec1f1d7830bcd0f7e329957484db091c13643db88fa113a1d4c473289d061e0c4804d030d062e029804f03150e763e686810bb50e2e113989d004e582a1c4c1332dfa463a1bfc3af07dd0dee320863d160d0d362449512868f304461c434382965534a34983085f70c84a8742f9a79217a217ac227065e096a179c82b0f32537c2ee42f1af124ed2177d109285a0d44081948506010b96328899485ab0a6c33b42c98cae4c8a147c3bf25f10a26340910c850b5a1435786ad131e303c4c997ca84fb06a497b426b8a864f52129c031003e043a125c4f109b613ac60c421985665ea2108ce871c5604bc67f420b866a4f92104c29b071d081e19a832d029d0816361958b05f50536032814c8407344c5b541e18a86550426141dd8c821faa0e8c6410126151469d41c78c8624aa0d3c4b12e35066611594d12671065e16884c71091064626c8148831f029c0c14149895a0efc2a084ba823b10b49528676821b089c31c40a381ce028a085c6e52de101ce34f869705f1009623681a1104d004e08990c8801b03f4872400b866a0e4a003c0dd268500162658eb0800705246c0818f19e262fc002800301de36341328d9104c2362c1338da104c6362405981491b02063c67880071b2a002c394973b05e2132c6cd874d1b39002e00180ef1b1a001c6ca800504ca36441318d89293e4792003c00504ca36441308d8b04ce36841318d892486441a002c1491b02000c0c78cf104a600140e38491000602e40c7959101e900160028d89001605246c0818f19e204ac6c78d8505ba4b82002c1491b0200146c381cd000e1ca48f082031b1e002c00180cb031e33c402c812b023a361441383830019001e0028d87031e33c401d81491b02000c05e94550256361416a81af024600946c940058292360400180b9031e33c4039812b1b0a0b540858729035e364c002877d241647543ef8007010a021c6c5987d1b2d001e0c78cf1000605246c0812b1b0a0b540d78d9328aa032c02c87d92a12069c6ce95811b2a100c0038122800b000c0a48d81031e33c40958d8505aa042c39481af1b26015c00287ed01de3634a2a80cb040a080c2f6811d0242004c6cf8d9521fa0bcc210951b1b4100160c78cf1035e364c00180b9016e01cc0e58005006a048c1d18d948217002c0c78cf1029236046c7812b1b0a0e0c00180cb00b201cc62791e1001a209c08e81972526360c6c59467049605b437b400d810a020c0068d8b1b0634141014025a7163652005c1491b02000c0c78cf103ba000c065818f19e201640a48d811b22067401287d92416209c394800b017a042c6c9810d1b120b248f48783038e17b4035812325f63652086c00b031e33c4086803b1b0e075400180bb0421043600581491b0236440ce818f19e2016400180cb004a209c39480732f3236140f082d48217000c0c78cf100e606bc16a810c804b002c0a48d811b2200946c482c9115d0096a35800b829236046c88003031e33c40128d89032207446c98199010e365c00180831b06002c00082c70292360405e818f19e2124408580f528aa078439487472716365449a8d9d0b3a1d020f0c18f19e2000c06598d300dd07460a48d810006063c67881d103bb094c6c641d18322021c6cb80851b1605246c08003031e33c40cc828b0006032c05e818f19e2313c248840f01ea363c16c82e503a21cbc39887930fea4d44148828f0b020db411781c5221e5af431883b10d4507460c794f4832305246c0819d0006032c0c78cf100b2209c39481c7021606446878d8c838f05246c097ef0005066616a98be832305246c0819d031e33c400180cb017202dc0398c4f1b1e0b64172814d1b0e00ecc69873e829b0754a1f410b8006063c1a68cf0804b0b1c0a48d811b22067400180cb017a063c67894550256361416a80ef1b1a00946c9938b1b2a100c0a68001001a4d143aa4025807a06bc207873f0e5200348f082028027000c065837a8007000c6ca810b0026122ca2c8d9c8027042c0018d9500ce004c6c48025031e33c40a48d81033a067c0c88d911b3a3614a228d8b023a51548a8859d2535042e0858d990332000c6ca802500263624131818f19e262f40e38d93007a103c39f90a1010e4b7a0e3c1d11b1602340cc80031b2a019c01280131b12098c0c78cf1317a01641d181c70fb2021c6cb848501920a046d081dd0bda42841fa914083bb004c6c498cf11c1071e0018d95038e453c0e381990006365401280131b1262f424684851b42365c04383ef0bda429a0e8c10b1b3206640018d95004a004c6c48263031e33c4c5e8059010a07448df947d0fb217b43c2881b0e5a06bc6c983a3038e546c1f68da1018e472c10f864b06da0cf497a8d90838f063c6788025002636240858d990e5a)) (q (ReplayFast.packedGroup 6 0x4eca06cc5c9044a18d2022c32f004b089c12c400fa7120262000ce851d120fd400780f90002108c7458e7f004a037c0228e7502b601a4a3685d7302e3a3413d848d0c490116744800f01f23a1400084291d0e38ac2638e8b004a034c00180df1cea108c73f93271cbe175c2f58aa8804b00042148e870b0a11b41fa84950fe61e4c3f887d324161fb42118e7f1d16017406c8e7504c61e54148822f06da094471f802501020114001402580ba11b41288e3f03fe209c01281af033e39f47388e2b064250cc13f943502060d9c0f182fc84a3020c94240d982b6019c236805d01b2094471f819b104e09bc1388e7d0e563a32128c0d901d2019c23681af1ce209b49468e5f090a433c74141af80ba09a49498827058e067c9bb8e2a81b3021404080831ce2000c71f8249008b0114a82400188da0fd467f80d9000210842628e7e8003000473a80ef19fe036423683f51d0e161424a864d0fe2397c39681af19e639fc001825126d1000667f80d908da01741fa826307c21fc43f6872d24161d540d78783000239fc16388270842066c71f937704210f8623683f5092d03e6742846d07ea3a0407c8cff01b20f8473a8263304e3a2a262d275035d0f8606c846d07ea125c02e87f10fde1fb48fa87e307c2132c71592570052040c71f80830336209c12f82710c4a3a342448d691d050f861fa8d2507c103e67408e8508da0fd407c87d723ea1f443f884c51d0e161424a80d323b6000a262c06907ea10bc73f8e8b0736010cb8c946c81f311b4262400f9d123a1423683f51c92568c06e84950fe21fbc39687e3001e09a41388e711d1a03e44d48e80898b131473f87051a4b17cc74544c587ea10bc7438e8b098a4b2a4d4c62f1d060e7c221464d8076547207cc2711d1a09bc73e82631cea09a4738825f1c920fd4033848d01f233fca2280e519e6000a07cc08d085203ac74393351a49003e74295a31d1211b41fa8e4901ba12543f687f310361fc48fa819500ba03e44138e83010a02040078e7100063d9c74698d11d02019c2428e8b135217c467f864d01c25114ad64f67810a18bc73840f988d2037407c92d498072f341de8c02986b035c7b39380982b305461a50e5a1f24404af750a9a4ae0c02853c9e70c322792850c6e3280d41ae030804730c9400e02583ce9ce7000c73982331cf53ff62a18541142d3fce24786729f175d74bd84f798d3a18ca7a5c1832a4605523ecc08504c21f62799d6190581378604280811bc13c1e1aa800a9b2b365461e94d09d9b089c4954ec7872e0b840054b119d8e30143208b109d8f18fc31e8afc9d6318fc72dc63d1479392e19b8a17066e0cbc4fe8a230a825f5271ec0bd03810eee30d85b5077538e63598555232d36c6329964691471ac48d64897914618f444b4d99867a3662482c8210f8606d48ce89050b1d36862dd86a29b3f12242274d9d825a0dd26cdc28706cd36661ba9231244936566ca85e49b2f086c8184d95a79207c42f54d93987a5baa6c8d5411229363e0d488ca9b1b24fc4f14d8bab521daa6c4c17b2a91361e16b83649b0b1acca004d83a93a0b0a6c0c5bb0bce5024a0a4d798362232a6a5ca0b17ca24fc5ef459182ca11742c844cd8962157c2664b4f8d621aac5a74d49969a1af45b14d3b982230ba3c8c63d0f21216e07892ba906f068442d42ef836a20da15bc2b705dd344e35a9660925f10044974d0f865e352a4c7c98f0f5134162a181628c431144310437f8d220dfa680c5c130b1061614d818499e700e4c1f4c2180ca3e2a016c6f918410086016802092db1b344b646fd88621bf2678c0811b6131fe371962098b30fdc8f3457b890e15ea628c3312ef9313e37295c49847150cb0f4b6b8a8638f24dec0691a01264e31f95bc931f3b04b8a4021803200824b6c6ab184525661999774929b13c4b9f493f8a86589249ac5492c5523b630f960091bf18cc31c848d2b0521de0fa81f903ae613a439c0e31e9521c620f930890df038c76343cb80b6067490f43a580a20e941e5485b84e6497a39ac0d10e691d0e0d086fb0e85212624e865b07ce58da41fc95920d10dfe34b869f06fd0a0e14182168bb716d430c84d90bb520ee29e83bf09d2617a41bd76f246219a2290c6a10d325adc2909162902f084ca4097a68fd70a7cc3c47e1a44e3c723efc29b0b3e5dd22edc5db22d11f7621e92fb0875164e9d592690922164a3edc1b509d6246a3eac54b066a50a410547b78a9645fa3c8c5412cdd1e362a598848f03186c2da863d228e0eea2edd5e30bb51df62a191b484130ccc104466791da35322bac0c90aea199ca61477b81921de62ba933a8eb7198c9bf42fd8d8e495c17e475186625fda3a7c5010942140a3a6d87b0ced1d2e04291dc8e934e34935474782420e2239dc46f0e7514367b18edd025634f2229c4b108a61164286918722d115662ac87108e3b0cb4c3147198dce0ab442645878dc620f443695950f86161c1ba470788d6125a340c63f03d60bca335c5b30cf652c431a413780b6016409b466989ee4f4a32ed1ab27a5193e29d97068c8f137c78e463b89aa0522311c33d0e0117768ba800a8b3f07d492d81f88b174ae431c456d891e0a1c385858b0b3e022c2ee8335031a03f4311856d22ea18ec9cc981b01e918ee24782870e16162c2cf85dd066a0634311856d0c76) (q (ReplayFast.packedGroup 6 0x352c4b484d7117a265431e8bcf179224fc504499580ce1f34a4587fb0cfa4e944ca45758002031c05e8574928b18fc4a2463b979a2f8431d8bd695df2cbc599863b16612bb618e845e939b2f948da8bd4939700044c285710d1e4f1246ac3bf0bb5116622f8549078e298c18e974709ae13f422c88bd199a1bdc19b88d50c7e019ca0148d580ce2bd45768af12ff62bba45ec4d72e8e019c44083bf2e1e2f1415389652b2511663298be517962e545ef8bd511aa190457983370dee3c743478ccd10be1c3422c88bc863b194c2b88583063a473c34c86c7121650d4c0748ad835222b24e4d3710a55267e2b885030b510a3e03387cd276220b433d86b1051e2cba4cacbcf17c618ec5ec49878a820efc41d867b0cfa52dc97c49738f2256924b8c7a51ca125962ec85d32b91231e278826a8eb70004bdf93992bd10ec613f81e5076260a222fc90908bd080e99b82031215117e22f8bc716e61d6c0338bcf179612bc5e688c7165e2594466c653124a233433748c78d5a16d415688c68c2f1704c24985b224a185c227496f8c322a4230bc0330c2d117e033845f17b62f7431e85410f9a1fec0c88bd088bf2a3c1df86530c7a14dc033866f0922238c21f845e91c70004329866f124a521ca61863326521a5c9d448d58ca625bc492866f05162334c338b34919b0004363951126521c323add515224a1d6a1d8c69907621f8499d48c78e2e2154b0d48c186660e5a45bd0bb215e142c7a748b1865e3c9244cc2272d060432033c6e3152a242403385bb0ca650249f5406780ce135c27e83c7199e5a84440d72117c90e16000872b2dbe00d2033c38500ce0c762a385710d3a1a5c293862b0b05019e1c280670a8e15c432987131216160c18e95b6904716ec48546a980024ae21f0c0010ae226141f085828b57198c4ca45838ae21c320a4c28f2bc605222bac44b0ae90e163728a8a8407171cbfc41c78436071a0a9d6b70d320d54389832d2af6151c3178526817315c42d540ad89b22dd2033c6e70dd61a14b258b7480cb1b9488a40638642054a030c3852a69008e0008045044e02b431b40018002231a00bc3352e990006033800100c2019418180630046005c26d81152a7a38ca033c0611dfe5d5a032c0611132019a030ce6f0002160c03094cb037a1aa2030c58300c2000403280630702080c35480b90d2a4952354c88111c5080e00080610b06238c34786a92682151c91488cc80c32304248800100c6018401180171046238c4588211040622dc08748b18002008c00b84d3022a2204a6588e90346235429d93cc90475d5c46088e3061625c444088231dfa2352411c001066a134c2d38ec7118e208c68c88b092e343ec2c14881910225ae2a196e09183238cbab896b09a623042a095d492cf18f44ba490f83ce1972474c33523f122f62a79278916f06f42c148238002019403182b306a20c020bdc53f2da902e600080b9002e5d4ca9980a680cf05ec4b380010172019c03180610046005c08a8583299608440de92b521f9181e2a386f685970cc486840c38a12113a000c17b117a160c00080c309f6238a061c0c302f622dc033806105963b04a748971139210ec87d849111aa261c0da84f70a7a16544118859133d0b2e06182cb11d2030c0bd89cb21f625cc4b8860700ca019c308864302f622dc872907f139a243a4e5c0c302f602e4033806500c6018446a81c9139625cc6c4897109ee18446a08f8d1d9234b47c186431e2641fc23b91f093972354061806700c210ec24897dd116e27244c384f7036a19a429e95b2859705ec95e8971139643ec16540c3a20a53a447480c3220a53a436c86c306d205ec45b806700ca018c16590fb121e259c19f81211dbe3c042f98f08a20b00044715101854a592a165c8d50596155c4634001a48a00024d0c33704a9267e78e899e92eb1b94beb48a3854a228a41dc63d107525ae033806108750006bab897500ce018c0308023002e045410890c912d6481c2ce8001134243f67158e8109963a22000c06300c2005c0118115042243242ce84d300ca57547348541000143ee03380612e65433e281906092eb507c4ba4eff89f6160a4bac899018653041b488b72982019c032817b121e25d419f8eff0db61b04c21897091331b84a6088989dff01940318efea19706e4a774f6784560ca2792d3e927dd3c6e5498ac30c362b1a497c92f1aee5fd48654f158c6618e4140947e925f55544978d6a9d07586416086850d16570273ac643232938fe376959e83ab16fc0ea85e69b6f0a9c3cc9217109a079c2d985e69b070d749d44b0189d213645804d6981160322692c6f10b512d3e386836a8f9f0e8c211933e8783360cbf4404188b601041fb839b0e0a1f3c1e0400f801e1c124d4c081010e36da3f0c51f090e0ec23e8c32f06451e563578b4e8f07021404080871bc511c62388f1508e63c6a238c47708e23c920a1c75d02851d56351872b896a12cc01a464d809207e42dc9820898b012489880bb28f604740ea84c50c026082262c64d303a012489880bb098a51ea326c049226202eca3d811d03aa180cc1045e989b213a455344c583aa45740fc446f88de126224bc04903f10f8638885ab10b616a217ed26b022e17a2137c10d09124ee2136c04f03f107fe253867283c71b8c3738b8e835f13dc3f040f98c7a) (ReplayFast.packedGroup 6 0x231c33b4249893a0922174d7df10f1083676086c90d9a3b7c106849d0cb60f9c308860d0a021802106cedf041a056c4c7857c84931294064420f86c20322106cedf1d821b243668501041a127432d83e70c221804306420d984253947648edf0d9a14041258ec10d9217b41878cbb0da621843e490310ca2258c33a9087041e083435082b305da0ba4a3f8efb20aa092402d82731bf6020482a908320f611b433a90872ed20a2c3a18a8501ba0de2106ccbb0d9208344dc84332c1a4a541e7420d8d9232ec300820d02b618341f28e8701fe41acba7843c8c03180c300843b2c1a458433a435b86b60322610cec1094a1b248188c2112c53b7e3288ede9dff10dcba790c89d931aac7644efdac9629e276fd62d1d813b263578aac93f70e8cb5849f993f2157c4fd4ec79df204ac6a9426d84aa09b412c4ec18d9a253428183c70d9a0c3c26490609d4b0dcc737c28b0ced3826ab384a70ced37de35585330aaa5b526f9c5412dc1184632d83e70c21306e27284f7183511fe23f83ae9bcb12b43578f1d10ae1fe425f85d72bfd365615983512bb244221f0c54707c1126e2a3849b0b61364e2a185351449362690b942f2475143e2af84b109b214d42878f1c9b0715bc22585269ad3562c1804d4b86ba0b2a6a0c5c1173134b626f8aa89a331b8c8de4d11ab262aa25f2c55709be3c4a5f0c557035d287e43d8a1e96ef0cbcb9c4b73abde5904b964b37854a481259ac535095e5c4490c40ad815a2f945f080ad166e2cd42a08bce966b019cad54b318f32463a46cc4e9151902b605688d90d622cba056c8d916ee02b431e8b72815b02b43588067274a15045b94b2f89e23a9246ccb3511b218f459748d99662019c46c8b2e999f607cb3f4c51837a002a3eac1bd123e1f543c646658cca545c242937e97c715c48e74be18c7a2f3a599c6c71b05202e405851294170ce498643b1867205c2101d3a90e1a0ec41014747835613843a347a98f52282c22a84511be5282e82e845b1bed1ea66fc907308ae417a38ec357315e2cca34dd1b930610d662b983591415101e0f58a3a856f34447b7428f851e101c1aa82b70c2f1afc9d442b7851e101c30b869b06aa1ea494b82b70e3a5afc8a985da856f0d5418586c7056650b415b94852151185e14784070c2e0d543d4869b17c20c2a30bc355252e1c7414f861697c3054c3639109056e05425efd2690b4a0b5234dc35517be4ea447191cf0d361d048b14bdf86aa4a5c19681bd07260a5c28185748c2f176c579971c84d712b413545758f1a185c2ba41538ae2054a2bac54b0ae92f6e07280a8880f24242034001800235a23aac0010ea91cae000872a97b300046ca4bd780023e2a46fc00111bd2f560008d9290b7000442d47d580021f523bdc0010ef5156600085588e9b00043a6458b8002162a0ccc00103310be600082f8856b000415a45dd80021772164c00105912f4600091ec979700049804bc980024b1a5e3c001313d2f1600096b497330004bac4b9780024f220b5c00102d52e56000985297270004c194b918002611a5bac0012fb12cce00097ba95eb0004be24af380024f0a578c00118a12bbe0008de486a700041a94aed80025d72505c001277d282600096c494030004b6549cd800253424cfc00125192656000946492930004a2249458002516a494c0012b1d231e00092888d8b00049c74659800244e231dc0012651185e00092a08bb700048ba45b3800244ea064c0010191126e000849a806b000401a44ab8ca6089c31d445f8ca64ee4113869f0d2e4cdc8ab87410e19101e20384d7051e5d1c22f85db095a16cc255832f179e251446345db978a18f41df89948b675d1c26b828f00ce12b42558bcf1792564c78e894510ae215432982270b561fe49dc96ab179a2bbc2d9965a89575d1c26b80672c25117e20397471399101e255828f172a101c35297a514022e4c2a1806708be5932255c4ab051e101c2ed8a8708be1afc1df8d830a861afc033945109a6500a255c28f080e12ac4ec45db851e101c2558a0b03522f545e58543294a592c40082a3054a1dc459a966b02be0d74a928af28957152cb284407851e101c5ca8b99095628042a18b9108be0efc5c985db172e1b1432c94e50f525c7c2c1835d0c2d12ae4a48b9909565eb45c8845f077e2e4c2ed898f172d231e033883d0f9a215c8bb87fb2c9118ee101870c88bf2514329831d044e4ee410186970e19101e203828f0a960cc4a5a84ab08be18ec4638bdd095e019c5e788811251231e22f96e0895700042b887092789101e31d84070c7a2f3c504877d1789101e4b4806710d21f343b787ff10b2101c4408a0d035213040af84ab095e04ecc078bdc880f25a403384f1080e4e941df867d118e282231dcbe50c765b82468d59d294918ee2a08bca8aeb0004b9a445f8a6a15045e3428f92120a3a22cc7ff11a10a3e576896908b20f1c22f8653290e0f7c2ba899f09ae13f457897e5128a18ec1478bcf11022bd450680931c1118eeab5968d01510a3e033828f0f9a18643fd898f0c752bc60338be517962f7c5ea97e515e619046aa499f8002521c2b88547239e5f344cf4aed88be11644e5c001066a152432994870dee1a3c348877927521c3431997bb0a460a7c0dc9845219660c4c258672917b0cd42a489cb0ded1166531845915da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad426642898cf20a2244cc32f113126a604189a8832f1ad40cb4c5980be4c12102c30304091c6e02e871a90871b8c42143778a7e0dda229c53708a50d0e2a4834283bb15140ee473b84ce1cea5e3c089178d034e0698c589df71024c13481784ee205a0ccc08d03310a2637482889dbf1ac4b434007832a001a5c9c5452cd509c61389586943b626c5c9494589d228721afc35f12893b260de854b2ea603f4c184b4989d22d2231dc63b0e193056afc8c14969313645a44ea594da18645374e878a7659c26fdca7f0c322a0261bc4e9186d2e9e5d3833b17013606185838e9acb02ec05e81b906d617724fcc9f90a7e151459e4d598a86150450c4a038a8615045014bdf8a8615045094b75867e21ea4fcc9ef0a7a27ca0acc54302b1273615283bf1e6525b62a29680919b233412a49698a86599245dc3b91805212607182588cc3039c12c44dd917613746ac840d1ac916fe19f8a9488b31a0c25d43cfa43211643cf4023879e008a10cd58b04320c022decb75037e0ccc1c94361809e014c0c642ed86c21984a8841bb8a9645c20d3c72b0a4d05662a089da822300cc018801f1399008e0888023037612841768111034e008c0dd86a702b62f6400d92db053a1b3425082d5061e54cc08991e32c5a00c4424858709a625b49258817187a190c2478e3d0b5a1bd42a385bd1e2641fc19c85bf05ee179c081913503ce056432e89f89093069c08880230376128442482ec8b7b48a455b41bb834e044401184a124964b6c2de82a1230203ac46c85bb276a5d849c6981903764d5c92b8efe91b312841e645bd8222008c282d62d09421fac32a924b02b603221e0d34b0b5905ee20484011a0d008e36681a7013604442de817b0a0a25a435580230cee23640f3824f17be0ed49fb854707812f7e99c81a6804704442de86cd034e026c0bd850517be30f4353815b094e4ed40f892ef2672459cbe98aef004636046a384f11bf50f0627883c09bf70c3c7434bdf834e1a9c199885b09e22f4c5ef417b834e53542dc817b074619448ae45bd834e16f40d385bb02f525a64b4861d1bcb150c4f245bd8066007c0f985bc9b4313a4b6d41bb82b61f7421d80bd037527360ad89cd172f2e5c2f2411191b204440d39339076a36822c3c5872e7936864b685e90c061b4c42b87f90f32079caf884ba97cb1234b9e48d9a76a069a332c2132eaa5a4a2dfc5bf042601ca1e0c6650d1612bc25683c1143519968d984ba8223069c08894d50d9233f446c85b902b60ad435386cd0cca0c3c9db97650a02053407f81070421199642487eb0cc9236621184c52a711f7e27484d91755161e623866e87cb1904a01417b8bca4c7c2f3411182221b340d3809b0a0a0f942c386ab0da605ec42f8a75104a276454487df1519161e46c84f30b0d05ee355861d0b0e2f9455589e50aae05ea466d2ef04b10f961f281a711be1b3404d86a7074e135c46681131bca5dec17382db1b4137961c6915324c619da466c8cd22ce069c366809b07ca495c6f248cd834e1b3404d83e51bca17ac42d88cc9bcb237c089821097cb18742c38493153d2f4e19c8381244241fa0ecc69f03b1237ebce978f0bd523369c6925683b307642f3485baa8a056c404d7e305aa216c10447df8aae5eda334c2773069161e30e8aba8a0b5e5c54a41118d9a069c04d94d519fa2f4c28280570d920f241d3916707460444a9c93b705b23a1a1e7c15b11990bbe240866e841b18f4c0441bbb032237a0d3c2ef166608343ef8587184223b40d384a1079e152c0dd8ac111da12842d885ad09a6153c5548f13095a17bc40443cf94fe308447689e3035213c41e74587841a308447681a709421f7c2c38669037706ec0ad896f859219ba334c54b094216c42698de512dd161e30c8a810d9a429c0d483cf09ca25ba1e7c6ab249206be14592da834f0bbc599820d079e2ae461082ef056606bc29d8331155221ec32381a706720b2c55841af841a30841e78ab90fbe29fc4f1853f03622ae477d81af15510f3e1068c210dc63b7c76442ef841a1f7c1778643079e161c47684a117ca1aac5368a7f067a1bfc334887e97cb18645378a81067a13c483f46698f923a921e7c2ef041a0f3c2c3c65318410f3e1e78ab905de190c5f28aa8879f1aac37187df05de190c106861914de2a0419e86ff21fe37ec76f886685df0834476962d0cde08340ad88ed05de0f3c61083390fbe19a430c97131bf63b7c2c38a808cd32ae443d8aa885df083424887df2a22308427882ef15722a74334853d10be20942ca81b514fd0bbe30c971314de0bbc5404efb9df6183455c4efbae26155c4b741f78066007c0fb4edf8c3218f454f47df841a23b43ef962d0caa08343ef88ed0942056c2ed86769d83120c2528000814f006c0534c2198422b123efc20d0fbe190c3298ec09d931864b89896f1aaa2a7a760cec12e2630845f2896e9d832b145548be51571305660a8c268fbf1f7c3374dfb8c325c4c29e8a9e98431864564496f8c322aaa3efc20d11da12740ad87de91db23b44b788ed151d07960f28636937312a493180f30729258e99e98308ccb056c2ed98770191083610686c902b6199432887df8bb619c23a1c69d0a4d184619a95228c1b155c55446038a76150454d460186661f7a1f3c6512fc50f963668504879f0d8412442ed82b6) (ReplayFast.packedGroup 6 0x3a9454f8a5d0c7a61d23eacecb2c8637da2f1c18505360ccc628833904fe551c792854f093e55e21a1c29b25b5082e10583430bc6008cc308a4a8d9f0a24841922c8bc7082c01193b50bc50d0e9da820b0686301c01185058a8213c489d43438416008c9da850484174ed41058ccf0d9e297c1a188d9155a1e8455f88610c8d1b3e36787d51d62180c2f495948d9f1f5488a84f10d9e14ecaca47d591b2333a367d6952c0e2d5a2f1d1150dc6489442b85052d3e28f42a0883c8a0b2a742a08e5a88b3365c12242f3877e178a105d3b504160bcc61084f10dc64f4c42b8603222a20f2179c20b16c24ed422c897322162fcc17984e92d290bcea138c37244a0bcc42b4501866a360222cc20b16c24ed436788570f3241fc3018e5b0687292cb1e8ac484230ef45fd420b84222d849da86cd06860c2c280820b0a0a23b2105c20b06721f5426993b50d9e215c22c88d50a9e1284abc48d58ff2551c48a8c2d0d022c2a280c6cd276a084418585010a0a4ed40ac84f1222a23a446a8ac491d34454a6b43438d9a151c1858e87066a247c0de820b11d209e4a1583432a9a052cafa955b030e2822743c6cd276a0c2c842850502263a2a581c08b011e14aa559cbdb2ad619da280c8ed08b313248324211876a4ed4743821108b230842788ab288b317a422c4211a76a0ed47438b03066a1b3436592af0a92491c185824b2e9e140465d92cd02960af4801821096072d842788a11160644ccaca8c2095672acc9e94e87a76a1b3418583c70a0a45325f9ce8717e52ace42b87f9215e18648528ab2948f07ac5234bf3ab4e2b124b9c6d109d2215cb4a8ea70f3258ecb34445997e62d8436788570ff225cc9fe8459245525ce36788570ff242945fa863f12e545369da92af2e9e3a2a899c6cf2266215a5bec33716f9452e19896aa834f2bbc0d34f0b86720a2c7854d69856635a41924bfd8c8660025f6cbed09be2ff28a4c5bb0c720d3449551338ff244ca89bd1370bd540ce25697e68d3750b488494852065029e053869a92c706f42a5833512c50bf607f82fca067575c17b4ff38afa43747f94ec9a0665b3a34dc1bd0a963b2434d455986ae1b1c2ac4b1996462c64af28b44a28f1524bb8513ba9ba574c367513981d6097289bd89900a20bd289ac54508c544ce22c883ca2471514b185121a90a5ba288fc4ad13b9446e31e863f159d445675891149cb71aac3719225245a215c88a96771cb52b2627091b091ab2b2455188d515593e2e1458f8aa22b29143208a9ca10b140c4a69084a19719442e0867108ca58bc1e64b039c6e45f48658eb11605443604f95eca20f07fc0645105a3b64a9412c4713890612043894a4993ce2a840498a48a15f429455844ab844e42bc255507fa0fe296a87eca7f14ee261c53e483b94d620ec53250fbab8e2ffa877c21b087e4c42872c0bb052a09fc466507f94b2294c83f8a5ca1a309249d550cb8c7e19045f550bb83aa08524b9c97315f1128e91c84a3226112a607984a8a10b23b484250b7877e2ffa331c66330e65bcc1118362a16b4634a6250b1acea1302845c69721160d9a440cf83110142be34b890aa153141c26b977a96f318d431b85c7089d048e5bc8b7a807700ec0914d03a52a340a3c0c5450f013b0e16486349c6f3b0c71b508d8c7e27aa845c28704fe18d2841c67b2c1141fe30c89868407194c1014b5d8d9a187c5ae4725855a0cec392506b8352057a5aed62d01592ca631e86ee92af2d744ab8b289d4f18f431f8afa9c6f301c3208b129a1b3a9c6864c2f8dc61b946174bf586f62fd22e1c63d0c7e2b7a135c4db04d50da61b48322856f170c69c8239056d13d627a8d0c9af760f433748bba82638dc0198d7a8b633e0c30e88ba8947128c2d84fefa9f64d727f5cfeb068a0cfc5b24feb96320cf45914fbd8e5614a27c6c3ad26b93dbe0a58549096611342964f33818e0da25dec5f10bde3faa5c6cb8d1e66422c2069092971b42547b7909c96bb2e345de833b16b935ee2e38d7a9f1748848de49ff93fe2e040498adc9f070ee41de8c048aff15fc2d74ef7825a3bda020c5d700813dbe1fb908e9e6710041fd908c9d372fc459c833f173538de1f6951b2826031c0f24d7baec618ca6b8d23f185934ee1ed9125086530465b086d2868f30441a38d3b0aa230925fdc3b917f5357e1fe8fbc9abb142c6b844f59c6e396220cc4f524da105e20c8d5f083a104420b8d5c9ac73e6c7f78e9a8833357c20c8413081635da20ccd63083242d26b9cf2b289a345a2e1cdab0b8636fa6afcd5f1ae610342078d7a9ae735cc20a90e6999f1944c248ccf2061202640495449a6f34dc1ca4d6d9fc204bc76e4d45a7b61cfc0668df89a7f35b469f85ef1a89357e85b90b10836357a2d2c5a525452026a0888089adb17c46b64d378176070a69acd351a6e0fdc699492f8072000a26ec4dd125d20fe41f8f3321de354a7a7c5430a6a289a799d4bd07ee353a3acc75902712df62a493f687c31b1c1f04b7996f215445be4b1f8a822cfa58ecb1d163e261c58c439d8da2215c42c882b073902e62a380b884b70234044825a9e4b22ac463986b01913c6e0f396268a47148c8ef4f1380f653dca7197029e030ef425f4447888e1b1238ec3550e39261e27489869dff0ccc86548ed91da3c6a237c0df08dd35263578d48899b)) (q (ReplayFast.packedGroup 6 0x50948cc8ac88ab30ccc2ac49ef877a29d24b9c1271e9525b6371960e840b0acc1a882052211258e1e384dc85d30ba4689494585664eba48fc3bf181523567dc8fbb080634d2469c5cb077e300a462c2b306ba4eba44bc64326fd21be2a189dc90db08941c24847859243422bacccf11d914063289818870b1524aee8384852714040ad81ff0e8623a4bf18847059102e605c82930ae90d6601995b8817306f448f878d18a202e47838358814f258c05391b88a03172c280875bafca1c32280c5cb03fe0cd43a194a905361b34105850106721d6c42396f510da190c4358a7290db0cd414d93ab01b212744a4826c908f359411397428eb755c419a94a90536152c0de953306c21a4c34893830c025fb401980d9044a027c32b858b1122113a3a1c5cb0e1b07d410546799bb217dc7084599a12a17dc7f8456fb0da607c68042438c7e07ac12144df861608221f3cecb17fa534a0ffc5cb034a079c1f3856f03fe137c0ad86190b3258ec3cb9607054a1ac433c898f2ffe2e7c600833f032e2fa233cc1a503ce2fb4b03459993f22d042cc898f1689137e0d281e73116137a2b7c3e70ade18640d28679153d15be331856e8cf31944bf181f48cc71ac459b81a48adf07fc1f384df967a24fc4f741ff87ce06940ff84df03ce294cb1d87970f3243fc3e181f514a6187c30c86cd11aa15bc32882e516b915be5d18bcd181212845b944df83fe0f9c0d2861f0c3207d4bf183430ca22f320ffc3e703fe06940f3988b034a079c693911b09be2d04818866305ca086c58c44df834a079c26f41ff834a15bc81898490ca207d414d93ab044607fc5e8456f87ce06940f3988b034a079c5a084df908e586a1f3c1a503ce0f9c2b784df0a8a27e44a2960689bf137c0d2863d03ce19fc693815b131e306c33f90a11691137e0d281e70e1a18f490a896d0cfe349c26f86792c761e643e18c37124a0a2c1bc81b12e2519e633c8b5889bf28ac26f8a208e1b18f490a896d0dc642845ac8d55169515be0d281e707ce18f4693861f242a31fa1f3c86d0c3e18f446988e90ade21b430f86190a8a18f40d281e703ea2f8485083e68ae72bbc086456f90da187c0ad863d034a079c90a8d0a834b06945ef43e1887e086c31c4197a1fe1e8c0cb43cf85662fea1ced51f073a0254303439d8ade626434f801f10dd083e3638af30e1a54442b9820e85db0efc26041a585da28441ce81a50046368489d42ed873a069401182ed30c22fcc3a183cf1ab2150c01189f7141e0f842698d228e870acc2b743cf8a8648dc4fb42ed873a069401193b5118a0bb4159856f079e2f4a2b7c2f531324fbc9d7951f12e6006c0a8985104de15bc2258742879f2ccc71b42ed80462f4c31f875b079e2cbc3638653290e0bb21e7cad7079e2bda3adc897143227ac363875a918b0e740d2802304164ed4ad3922510c21f2446282b314ee44545fdd3af2cb2547a2ecc2c50bb24fc25bac28b0e4123165fd839d82b218f40d28023077e0e723adc65305db0bb43ad870c8cc716ac331485b84365d420d2c20b034a29dc52988c510b6186430f8a9f150e263c46c8a9715462dd454d485b834a216a687d62714c9069631e886d02b6186430f8d0b1a1e06944c7893f15750696105863d10da056c30c861f1a16343c9da88d302b22f8435882a5034a5ffc55f4d0b93ca263c6854d0fa76a082c31e886d0c3e234c30c8c7f82b21b3446a8d0f17c1234e0ad8dfb14ea236453c898f14fa35543718a84834b31fc0d888d311ae0692687cd810dc6343a6c0cc2111b22a52687c6b1107a1f0c19f8f8b2e59342e4f289d913d2236437189e11aaa27725f0ca5f14a2297446c86e314b2355452a486d82b219ee31e8bd28cf3137c5a54599967a2c8c4f781b117c22ce20d2c6e318fe0cfc88c81a5035a1664436826708f639b21cec39d0cf619e4a4949cd8a8a18f44e642018402480a5f9c5410a8627aa5e9cd0b0cf21a148d64bc78a6a46ba2dec0b70b79202e29c880a949b0374893423f8dda08fa1e7c543079d15d648f857480c309e4030438596060e124b9c0e5178d19a633483008417082c474c8e3124a194c14b829f17a219ba46ac15b0ca6263cb1688ec9147089c687957a90b7228c5294221854a0a9c526420ba76a082c11083e710b608845e993b504160f9c4b98a11276a23a430c80232fc6190c32888d497a74ed4105822107ce2fcc42dc0230d9a216c14d850109e22f4a5f9d3b512e6363455c49738442082c9da86cd06865f8c282c65111d90886110850512e629ce5518987157d25ce10589732e8a1a44199829b030a5fb41118f2492e708844b98d5914e60f3c5564b2f9ab218f45c083cf17e1141611093b50a0a301a448c91f0a96360c064483ba44221aa2f1c5411121088610582210bc62cbc4b9883a965f25cc9da8b0b8d562cbc536486f821a09bc227422190de082c9da86cd030a25646c0830b044220ec585422184422fca6c0d5450412454c071894897e70d4493491530d8920ee91288570f321aac90c883a90df082c0c2895910de2fcc5fdc6ab165e29925f9cbdf0c7a0564ad34bdfa76a2c2e5ef96e090df0a6c366822116160c2c1a8910924d221bc0df86c500364de4ada8151278e15bc34985269617551410486c50672127cb5d886a87cf0f9c6104973841623a614d951e91ab) (q (ReplayFast.packedGroup 6 0x18ac02184890bca544c33b85e7079a5024c0c808f0d4e181c952843b09f652041278057249606343f085db03e60736353802f22865614365418d8d4e181c12785470b5a0f048c04101a8be19c206ec0cf0b76023c2328248819f4ce42dd846081331b5c864407988ee11a2038c9570a76567a025ca8314e20cf45654043a39e194c3378a1d0ce1010693483331091003e020828b040e012c04c800f008603b4898927d009201e2021c0431d26426c09681271e05010e2488042809710b4021ce6f00830104038804b226203ac02140718132003c038915f254a01e67308e8f1d2e008c2eb85eb158501c602080438086049c73b4041a3b64d9c8e8807107ea10a402092a5098a40e46f69035207a40dc7e880dd08d617cc3ec870503565e143eb404180823e748af8e6080e31c54a718e7680834d9c020903922be3a4a020c09900f2008c0388041001e0c3a038c07100f301e481e4071a3a2010400791db034617ac06786f50726457c08080711d1d040600791db1bfe175c56140cf819e01c46f68c5b2681033e81a8cbf26810266020800f061501c62eb845b1809010e81d812d1dd901068ed8df1019e010473e936720a6476c6f891d1209a116ca71804707ea10a48989059209e02ec235839b0e0e1fc48fa87d307ba010c2f6984328f63e82007c00f00e2010602081271cf901c6007810101da414c8ed807101d65e346f88fa123a2413404c845b0e6e1f4c0c694e308524164827839b008506360078e7c8203003c89880471cf901c600791db254a0124262979d22620fd407694c10dc25b8c82990291be23f5c82b808100e1010677b9054801f0104007810123a24af2080d2bd2f3a131436084290c261714326407180ba098c526400f839a0634020800f00e247440ad86a503be011cafa981b020235020efc22d1cc107360c68303008201c48e896a3039a5c8c53f81b515710736020807123a25a8c9b393d9171a2a3a0c6c071031a398400791d11d1e175c02096a314b60a94554954b12e1063603880410d82538c93e8429017606342e08612831b1b04352950d0202606a038d2bd0081003e02085ed23b6381c7db8079207a08e40388ff1031a003c84a842927b1063684f8c1f025a0b8c784400fa3b6381c9b391d1213a003c8474079a2be3a5a038c1cd0ee66202020c07126ce213c03891d126ce1b5c02086a5034613ec2148079031a17ac95280490016077c182407980f25aa48984079866a0cdc02480470bd601e4730418d80e213ec0c681f523a201048ed81a301a6152410c915f1cc23a5cb4a81b50b2e08b41818a5b2df22ac210cc071040f4d9c33b41dfa3b6034c2a4949b226202ec0ef82191ad2060c4b995f515da0c020c6c04123b6068c19b818d254a012443b80d2831b068c02080710dae0cdc103936723a2055c8ed818d1f623ebc6e28fad01ba025c22d87390fea1c1a103d1db26f65914a71418d80e2474402091db0346063418282570016457c0c18e970c2204ec103822d1552296c4038ab0845b175c747420795763e4455c418d8606010419b80710dae476c0d180d30a6209746ab86fd1ad23d2c18082a3031a592c553418d836a3bf2038ce5700e1034e0c6818901fa606a03cd695036a165a038c04123b6068c038915f00160c12038c1a318a24ddc0c140418082476c0d180d30dae4d9c8e884fb29c601ec03c8bcd0176007400d8b8d0426495c0388301056623cc72089d880e301ec03c801b24ae02f4a7183050b7a01c2069c041034653a436c86c318fe04a4628804724fa128c05e80ed0a8e15fa020c947060633dc6808947060633dc6918b97003a0854024804b0346476c9b38e971cc2034c19983930e2a10a47358e9300063a3c74885f30081034e67b89471a462e5c0248e61009617ac68540718092012c00f801d23b602ec05e80eb00e20e4c1f6832d040e237c1168e412a6e034a5cbc3030346476c89880b701d6491c1c98c510666081c8e88e411a4e2e5c0fa4d2785f254dc7304d238606068c8ed802f003644c403c80bb01d603b41c98333065a07cc1168d0123a204a421485eb01a6342ea9b81ab2d29034e7d88f991f5e37147688fad1f2a38a40694d018252314267bd27d22be483a63fc07929c6006c9238c519c5a04b474a4c1fa13e04b474b91d91e111bf637e8c15a2be19da604cc09182a307a5f9c49d12dd24965f983fb082a34aa485c653290e238c31dc925275a03cc23e899f12161a5c31d93a8986f4fbc34f810c90b71a2442d866a90ff21fc3114c2d8a765ff46894c1383d64cca3ecc45b22521c121f3c85710aa203487f83e681a303443ec446981ae098c77d445188d2114489e470787ee1c1a18fc31f2885302660a8d7098075dec7128cf719f12ff680c926e97e73df42048d2884af607cab9825697db540c22749ef93de29fa5f0ca5902422a9a5efd1db227201ea5e9c14f21ba14ba5e8c0bb26612f361f883ef017a60da36ec6c30db90d5e36383571d912dce011886a96bb3a1473f83f71d012d66362825c96975214bb38322909321244664b418aaa466c48a4b37849225ba28fc51f0aed1b2636491c0966751747614b2f876a4ce258cc6af0d5a305a56ec6e30dca304a539c6e30dca30b20efc2132dca077a515d17902c91a6e34d86c91b2928860f5970494331b8c3738adc93f3) (ReplayFast.packedGroup 6 0x39a22c3cf3d2b163b722bfc14b116115e619b825d04aa028443644c5a4321e5c8c287ab272e43bc9d344a385664fba23cc13b2a4d11ae8a4933887d30fa441144698dce1bbc3da977f03ce4464986828b04362682230c21b03ce5d22012c29b06660b54bf1848306a6039c012443d84920b5221dc53f231e06ac515443384c2293220cc6410f990e8e35381ba86a338fca7042ed8b7e2942052c6bb0d662d8a000c3a306a216bc2d4854b05da06940528001312a151c2c0924b1c1210cc21d843d019212340898418887b00a40ad926b1d6d10ee244862b089e17941ac443385da1b34000894c87470d442d785a90a960bb40d280a50002625436685470b025f4c02b834d07920e8c4a6841980063ad47578d091d5a42f4497841788aa54721a8c5af0b5200042a582ed034a62541a8805708310d4600085af0b52152c17681a5312a105a176c3510866079c00085a90a8e14c421e85cb11020bb421d8bf685db000421e85cb110210cc0f385a90a6218f4a0782ed0d0e20cc2f0443d8866079c00085a90a8e14c421e85a9000211a421981e70a9614c42d781a308c22f3c5068113058a1e7c3b781650122116c7cd8e8524ba01c2230c5a90a8e0004234846b0866118440084ef122911ae5fb83b917b911a621985a90a8e14c42308801216111860f38d66887b2204615843b895e56ea219c5af0b52152c00093b506a222042a381a313ce2ad459a84af299e29c404882f514910d462d786770db244b436192a680034b6c2d485470a9600041a88433224a10ec08981a52ace10f496e9131003e21946b18aa088771234219435186a202f45f24351a5b616a42d7854b10e600040d28d2504f6559cb9e83a310ca54d4064899f2ada0d0c0ad8dfd120100062d485470dea16bc69292db2ace0d4402b834d254a10ec1d18e2304f61234000806114020f7ea2f931086a34b6c952843c84a7155ca118d1284874e6c8b4422b890203220cec3f5179a470c1f7983d0062491c6b941938a1215e20b6d3392ac101cec41842d03ea082c0c9942d04524424196835100e618bc15983df08c205b4c41842d03ea08ac102836d07da090c0ce81131ccd090e64686f70a3a113c1298e60833b0c44163824303391186723953f0bb6441a121c27308f649dc37d9778833b09cc18882c719221bdc28e95d71db606741a587bd0f7e090c23c91251f81090e13982b30c92475c234419382da50b40398631310610b48848351040a02f4bf6844b0d36575c0a8838d003644c4230416da85a01cc3178631310610b40fa83df045208ac10d82b31c8e44241a8832d040a0db4163988908ba119cbf68485090e11f4145820b2af230bc1f6969102da11ac0c98fcb1f8e090c7b0446b9eb23ed47d882438b122c341218c3283270c44139846910821ee41a5883703263d7a234c2730c96192437d85ed1f822d2c2fb8f9282db51dc0b68c8b29cd11762ee822d83720322039c32d285a08ac159984916960d4422e8697045a01ca22ec633065a0acc723835108ba0b22230c1f50226082c1f68e271c8a04ac67d445d853e0e4c0788676885b620cbb0835100e10fb6b458ac287cb4eec68243dd8dde43dc91643c1abce48621cdc25728810cae0139136860f0a9419f970085ef06d449142e9a33a553c38042c38a7613acae8890484af1fe43cc983b0a861762116c32d033108663298b94840f009c45141db83ce4ed20e6c6a7066a550cbc54199856644846b4418d867225120c2c32d044e0a6c0c2804504da55c41ac804f03b645942c5826f2a610536011969e82331704c2491412b7d037619c8b7504d902661978227265901c604780dd2bbe01c422780bd12dd01c606e86772bbe0634021808f0d4e01c4a9f85250a3a053404c94d50b72015c5cc91c50ca25e44818967f2c3a066204cc14d264a079c038851d0a4a063402180dd0d4e520404c82d522f6539c9a0895b0e9219bc50893750c8618ac17b85e50d460ed4365912d09a608645088257000502660a6948100e21474292818d008654fcaef80dd011e1a9c10395dd029608b44ad97870b764ce4bc996f70d46015c57791812c221bdc08c9257039a1b2c04c87dc839b1a9c35186c3039909a656d864116fd08b60f881ef0069081e0a680710a3a1a9c9b5814d00e2081c9c6814e840f0534038851d0a4a0634021953f011e1a9cb0e926b12b6112c2dd97932c221a8c8c092572192077e18286c3061d053606e85e70c5619ba08bc6970d3e19a4bd540718b76179c2dd85e52bbe063406e8043011e1a9c08b80570dea19bc0ef84890c5e14a410394090d321a8425a83cd029a6064038925719e901c692581e7076a08b4b0885db0876134c038422d8d421a640a6932524960fd467896110bb6491cb958ebd060e353482b90091fae37c48298269007211b46a24117822e50243f586a701ba577c1e69543031a28442f283b504590a861a2873284af27fc3738aa307ca292a116c1e70b0e134cacf4219800608b410c8e8508ba095c4f9809315a5095e3719704845b0a94161879f0ffe130a10ccb3905d22cf208bc2190912023c46380dd0432577c1e694810d4e1bdc28d954304f61794150918101d64e3402b808f0d4e00d48a19257022e08b43619584845b0c14864421981ba19ba103ca090655077e243818d008615f20c6c0dd0cde)))) (q (q (ReplayFast.packedGroup 6 0x546ab88150820304049da4499afc60a6ca08848330f20b22241d7e305aa120ca088bd124c649a4329802506d512561818558840f0ccc1aa820687c30b9421141dd97b2006c61e86d90d4a4ed42dd93390eaa10ac8a482470ced07460e883e103b90ece2dd976d0766113c06380bd166511f6411821b1416010a23ac63d1d05116e0f8832a888f079c0d2431d8c0623420edc1db2c7506fe2008e4e800b3a840028e3082a719e4710414fab3a12fa02dc05b0639029e0b4844680b726142b8805b014e2bd40df97c10191029ebdc84a700b61c745f1405b80b615c4a6c81530a8e031c05e814f2f7211f43898483014e27220a7c57102a6151c0de844b1391016e2b881530a8e116c45e814f0a4e112c2a3857102a6116c45e814f0a4e261419986f70d1e1c4402d85830ef62bd431782990cc25ee2237cf851efe0ff4698414f896a053a22dc547301e1a4c8aa4455841a215a08cc65102311146b2281df0dc1110e221847308f64312221d0c108ea435a16dc2db248d10be2a094a509860ee454444298772109a1e1cf8706de425a1bec59b0ced0d36b17866e8003000433740cf8a8a1062009c013313619c433b84a70591004e2dd989b0d4e5e4c21480cf2c5a4ed42f284a107860f140388655069a4c944948547093616b41be842f0fc24b442b68bd72632004a067c0cf08511106bc093b4886704f42624429a76a16ec31c82472ec10406080892a88475e44a574417946a07ac52d440bae162b121ffc3ed19150f9e2a1913a86bf2f0c61c81b1146502560a58549278e5ab43848695012a1de449a980506be4b44886867287530cd469b439fa98e5292053cb4f014e1a644484321817a03042d94261a9ee034a0dbc1b7300e5e7a0f8c5bb021a07bc0f8989d089a00d20b7c4af07cd043e5bc8f3316ed013602680fd02de043a128d787133d0876bce8bde83971b04b95419f88564ce20cdc33d16e503460389760819715242bf40a58a960692031d7e10c8d016e2b88583050e1c4201dc6ad0149001e0038f631cd23254987811280131d4c09c4007800e102c69e927d1cd1001e0048d3d000e16a46b64007800e002607585bd0ced001e00385bd016e02f405d82511ec62654a4492b0800f16f47ef80bd01763f8c23680070b123d8c07486c51a7a374400483ff0b7a3f7c065927519e5002600380091fb602ec05e85bd1fbe3f8c2c48f630d8a37442c28fe108b61772004c0bb017a16f47ef8fe30b123d8c3628dd101de00247ee803b01a219d201dc0091fba02ec05e85bd1fbe16247b186c51ba202040748d3d00b203bc7e7846d07fe00ec1198fcd0c5e3f9c133873b233e157497e87f2807702ec05e85bd1fbe16247b186c51ba203a469e846d07fe032c4c68852801316f47ef85891ec602ec05e86c51ba211b41cf85bd1fbe11541ff80cb1cb9001e7f180071fb600ec6e880631ec603a402d80091fb9016e0748d3d01de3f3c02d85bd1fbe11b41ff80cb01a212543f792010b8a214a068c0ef1f9e03a469e808100be16f47ef846d07fe032c22d862f1fb23f3413080d123f61e1439e95090336161a068c23304c2017c10e943b03963e3c5e5832101a2066c0cf8f3d02063b72190c72d19e5018e040805f0b7a3f7c1ff8a4d00b616f47ef846d07fe102c69e80eb1f9e09941308fd71f9a018c3f887ef23ea1f8c3178fdd073e115475d83a90882132c79e85091dba0c840aa406387fe16f40318fde881701a4128c1a30b71016e7f3805b082d025e284951280b7020402f85bd1fbe11b41ff80cb04ce11bc3f6882704a2067c2c3403b800e3f6c7f1805b1fba038469e85bd1fbe3f8c04b803b1fb1025e22887ef0fc6188201dcfdd010e038c7b180e51f9e017c2de8fdf07fe00ec2198fcc8077014407085bd1fbe025c01d824d2ec2558201dcd3d00763e3a04bc7310fea025a02dc5bd1fbe11b41ff80cb00b6126204bc3ff0b7a3f7c23680638196126202dc0e301c2017c2de8fdf08da032c3f6840b01ca025a003cfe3000e016c7ee80631a7a03ac04bc0971f9d018e02d8fdd012e3f3c07780631cd1025e13382610b7e3f9a031c069012d016e2de8fdf08da016c3f887ef0e5a1f8c9008063082f3f3c07780eb0b71025e093850c80c70ffc2de8fdf04ca09847eb8fcd082e37440318fd919e61f3c69e4063aabe025c284850b02ae018c79e441781c2038c2dc405b87fe16f47ef80cb092a11546e880e526a23f3a003c5bd1fbe3f8c23680071ba2038407280e31f9e016c69e80590b7a3f7c23680cb0fda102e12884170a19016e1ff85bd26a23f7a003c5bd1fbe3f8c23683ff019602f404080071dba016c0cf88270e8a1fb440e849508b611547ec8fdd224a14242b384c727163f82003c5bd1fbe3f8c23680cb000e3d8c0748d3d00b2102c1288417ab163cf2205c03907fe032c9b740099a7a00e42de8fdf08da0ffc20b4007810216f47ef8fe308da068c20587cb000e00242118fdd08aa110a211c0591a7a16f48a09819085216bc0948fe50dbe008c4dd440b87fe16f47ef80cb017a1fb424a845b08aa3f647ee938b22823f8421181311a790ffe2de8fdf017a0fd42ec8fe108160ffc7ec93071fb517662de8fdf017a17647f2840d0bbb4e2c7ec45d98b7a3f7c7ed84011fc9171611985bf8c5e3f322dec0ed01e216e628685a9824e) (ReplayFast.packedGroup 6 0x5f543fb87a300a6274c4ea8121054a39441968e33067200da029c1f12342002c0ac94a510021e843b88113231e0b1452981e700a602e4001809312b228d205cc09123b605940d18c0280a74684094403f89b607c2005c1f109b6002a01bd37705b60c92005c1f1006e1504a5291a1001600fc15287fb04421a140138419146900fe2a0964a806f4af40f891a114a62a7c15286bd024212b4aa5819d0ea61e944028133026a0b4c26784d129d203542a7827115461e346168a9a80174684094800b02ce00dc08a8e32806f00dc95e8a9f02ce002c01f81f12342007c719819d303653f49718042806f02e40b391a10252002c01b8053088a0f1c7884053803e468409492bd0db21a5c3f5817d00a6606c284417d9806476c1cc8dab0c223c4422b8d3b1e4502e60b391a1025200dc05c974f078e300c3f583988173059c00591a1025200dc7888115099202e46014167a34204a495e800b003600c49578f1109924b8c05cc7eb226100fe0058037234202e4934800b234202e45298a5b0d4a00fca998a58817307d420b81291db1002e01b949b03e246840908a5b14a6002c0fa8167017602f45e2803f14b2152c3c680b90c4e3bfa0b3c00b2ae2046c01b92e924e2300a005c1f1006e4684005817d1fd2059a0bec54b2e521edc3c681f10242046c19a91a1017603cc07380ed07260adc0c48a350172189a005d1a103e204845298a5b023600dc5f0803f001605f40758299082e34e20bec03703e204848d08a5b14a62f8401f926902cf048408d84171a7249f42ae403f8a7a18f48d081f106724af452e86b90db21afcb2a8a5e806f44b419a81f123421a941b68383071a04a40dc81bd09c6159c01f8121006e25640c0940c806f08bc0ab86a502fe059c01b800302fa50320b3ce7b2076059cc2a8ebf1e8e3f540eb8777200d00de01b825f04c60994abb8fec806f0a3401b859e807f08bc0ab8f051dea099401f8ed92552345c0bf88e71b5500fe1328157007e05fc6d545678252068c0ab81f50ace3b647828ef504ca00fc6d581790ab9159e88a812117c2294c29e896d14be2bcc8c5455d83ea38cc73283898242105a0f8d12d2342295435281f115524af485d855d13ba044c1c48013154d0e268c7879f0eae13ac0d58e55071204e41c189bc8abb06ec8bd8aa72df22a920f8ca97077e15048d08a55054a1a9495e8aab0d7616d4a748aad0dc607c4552917b139a27722acd4a31d9d143690c918f15991426afa92e30bce53f2271d6c91115131e71192e2898b476c974825c87b3097402488768753190c31a419d82420f64271819d1e324764751438f871e0a0c10b957307510e3e1419573071d12ee105801303e9126e90c8a6a86a30ef41a844838dde4b3c3d094de814f029c0b48e3c88fb008c36841dba2ee076a237cb2f0975116e009842da34a120a203c18d06e909ae0f3826a85db595c17643dd8c064ed40f388d0879f2494237438b8e8e29721aec53f10021ffc3fc877110d220842c84315b136116a176c63f18250ba63209122822304441ac42db820a0b6a16cc6e71b6d0a3e1fa85b0834f2c0c0d3426b866e3c9211ec4f121f5086616c9120840f13c460e41c78a7e08e411d9698815b14fcb4d40678d6a12b419e86230e4e210c43c85cd2fbd010e0218a6315125f542a08a86808702b419880430a96019c9fb828e80cf2a1c544820714a21af409082a500ce2a542a084ad294a136caa5839f0fee1d4c3d288050ac61c5c09981351ca20b4c26880d5069217d4a944043840e29445448a8d00865b4454a4043951a071c1038a511512010cacc854f2001071e544820714a2048415283391ca225743d38a950f8a0d540e342079512010c1028a7504320ce41ae8a95040e0ba454642198086081453a82b3015a0b2cc018a8b02762a2410394171519081e05683312e9a010a0f8c4af0d1a5d2a0e3d19d14e902b654489d90a8607c453a81a9038e2a5403394c504d620043e487712ede0de4a66837520d605945318a51067204ec11e80ac83e32764021854315124404bea8a51040a298a0e3c043117e0862056d5271475010e02181e7276a2a3c2038a871526010c0f393b5151e18f41478a95034a071c53a80ad09362154430885921fe1f240f88a631c6a48ec4ba854f051615e454541f19526010c0f393b5051e2a540e380ad093621843e483cf14e902b6549804303ce4ed41478a950d56071c53a82ed015a0b94a8f88ed16e907be19e885a80872a4c54388bf00ce010cc458a51311a2a3c9da81ef07ba190451d81f114c6485c9298797152a1eac23e41f1856607c41c541ef95262a1c021988d151e14f40098a8c80872a4c0118a512c76581c3cb87990f461f0c2ba8a930046071c53a81ef0672010c17641ef9526294435881c714ea3674b6e41c79526082c0f384c5151e07bc53192170f2e43fc3d5820700462944358847d152a0d1418a81c70dfd081e90b87a110c2494cc4586d1152a2944356985d152107be0f78a95098a2a3c3538a930416079c5438067085a081c52894e7147614c4320940683df13145478a930416079c5438067267216ec1da8057098e27640e88a3b03de62742b944c7898a2a3c37c809a898b2a4c10581e70b960a4c1478023152a494c0398a628937008c912402585360cbc1138025057209b2012c025275d)) (q (ReplayFast.packedGroup 6 0x934411409582ba0cdc04a84aa82bb057419b8083010e5fdc14b831b004e05f44bf894b12f614442aa881310fa5624251891082fb0cb431e89b712aa4fbc159817c865b0cb4301808701020efc23187e907a10d4e3f493fa865b020c4db89ad0aaa042a18dd57d0c06020c04389b513164e5c8c288670c7a009c4e34297866e5fdc0418087052e250c4da82cfa72e20543da93e6852f0cdcbfb957d0c060a5c0d5881f059e25ec433863d135a30a4126c24d27690b3e04180870a2220543da82cf27ce24b2167c5550fb50a5e0418087010a254c4d58a6b23124fe2129c55f132d06ae04180850f5606ac4a889b527f224e20d5c7ab230a020c04380850a22144c18d894282fb020c49090d5135905760bb940c80a73fa402940ad9bae387c2fb8e0e800313ec90e84a10e9a0002054c3bb11c1014eba6833127ea23c40098081010a264c9fa893c802f014c472801700a62394056800b09f6134c0ae8333015205f20aec0830102221c0ae88f681531a94303808301024f5c217889d015220020bec083010222544bb815da16a3412056c00b09a602b4040808527ea264c0ae88010f42463c00b888d040a22220aec00b09a613ec21788950746260a056c543015a1dac8bb87fb2b2d02b604180811a0902a63b88d0480a7235c02980a9015a26c2054c0a9015b021c0419397101e1fec48c40a9932214eca5297d5100224e43d08205231e245a029c0ad00a602a410286a50c0645ec0be815d114e226cb68888882bb020c04081ab02ba1dac3fd94250876244a0bec08301022474abf889e81531a948bd800b09a605f43f581130c06020400180a92fc60b54321849111d6235c12988c882a72384040808502a60cb46e78dd30c5e17bc6ed417d8d4a45ec21691a502fa52fc36d82cf11c222ec34b8465042e0a5c22588e1010602040428153065a36bc6e793950c5e26e4337417da34a1a948bd800b0106020404286d7199e61bc47088bb15660a5c0a9832d1b5e373c292817c82a7238414b8081010a37a43178152865b02042f885f31c2618bc6f04297810e020470b8dd482fb51fc14b8bd102f90b3e21a8bdb06a602a2072c53f0a7a2252029c2cf114a0cb40a58549066a01fc041808701020214a7389350d2a31e463d8c53090e014c31780e501ce19ca196c32d138a021c040894127ce1ec43f489890c065062196c2cf228e2292167c0ad139e1b8c0418081059e2dac47f864113110b3e05689cf0dc6080604180811a0a2dac3b387ab27ce25044c4863d062a2712056c0830102235c056820112824f9c3d9876f139634144524201865a0d5429089a3040222940a596a70e120c9c317870e8403020c04096031a0902b635f8083010e080411789a5059e02b408983572d6e58d428c85171c850d5e042890706060d5c8878e70815b2694441808301590b3e441808108750806352807f22f60804443849511120b3c446918f23264f9a167c6bf2d6e153c800889a815b581405642018a7e020c04081630ed61fec8bb800b09a6565a0fdc5492819048e0da93fe80c70a4c09187df0c0607ec59283952d82215c167806303222b7a031c80d03fe0a4c0c88b23095a018c1008b650e3217442e6977e8403032c1008b9c859f07ec091829303222e7a100d39f040243c20fdc29302462c940ff839515c22eac5cd863d0a7a0b3c5d480cb16ce1b9c0fd42cf8dca048c1498bab173614f431e8b2503f713dc9d241b789ca04843924123824606dc2788a970c063c7442b87f922d2174c2eb867e836f18640ad8191036e18f430183bf03f6299c377943d0f6a2d2427490f51b2e305a0fdc6e30dce2e1c4c78b82836f07fc1ca8191036e28fc37280cb15ba16ac60741b783220efc31e8603036e50f427482e5182d0646357819109b246ca0dbc603072a2c043918a3e8247180c33d8123036e13c436a88570ff2180c2e58b39163a45a4a4782a712c906de27886d510ae21543d1885f104a21843e48123036e07fc19b87ad0f3258ec0f38d0e836f0e5457d8acf15ae1ac40fd81b710a20b3a091c123072a117c51e412389e21b5443087c910aa43fc42b87f90c0607fc1ca83850246032c1b08c01168a2fc45fc82a522d2259462743618c0613c436a885710c21f241ca885521fe0e1409195a703fe032c19b86d510c21f2442b83612b92622c1518b390a1e2cea1b0c6e30f2a0a4c0f385cf2a3e2fec14582a30e4221342568e9a824707fc19b87950f5a1e6414984451fd621acaa393c106e6190c2a781a301b60a2c06c83610246494c94195e4888b2d145c08f1b2c750e1657f8afb159e5a5c57b4201827610fc61b416f866e032c5ce855502de1a7c5e341b78f5a0cec16790f5036e08041b94361866e15242bc836107090e665048328872b242c301863f072a306cb8b43958dc6180c31f814d2d1e2d24aca4353a3920e52192ca17174a06c45ff41f9806607e215bc1b115710a6614d88492a8909c692d825c806700cc2e4822504e1010614d8040851b235469a840f1abd09c631a8d9f0c71092654189e715962af4371893a83e32ad459a8a70833b45141538a70830302ec05b829f049252220bec2810ce5059e089815b1d1505965a68d49184902e6005830a80a70d4c192403fa9f60b6c35140378226476c91c80d28017468489681f1001600fc0898159294a) (q (ReplayFast.packedGroup 6 0x223c453889d0a22014440a88890f921ed408582b3277a4eba017c0170002020c0438081005e26d44b081b1101612c44d3402f8002020c043957d002e00bc9d18767230a14443b787c70a7e06ac0d8966d080e245a017c53f0002005c041808712a2144440a88130f6a21a49f3892d044e252c31e846b12a900060418081005e00046c58d0480030004086801712c200bc03f89c327461dac3fd9425134d01fe9fa800112860cbc03f800c821b4fd400686a500b60464535891d065e04349e34119805e4fd400b8119125a4e8c3b587fb284a24da08cc02f001a1a9400b832f278e043448693a30ed61feca128912821b5ab428c9616805f005c001888f0002229c02d889f001a1afc1614001802e000c000888f01060204017811881cb021c040863d077e597c3f49134805f000400b894b0006223c371808301020c544aa863d16d5000600086e3001a020c042802f0a7e4e8c3b3877121fe1eac9fc80e516520554086893c82ab0004017831502a9043637186a5278e0b9447086b3021a1a7c15993b90c861bbcaf7863d12410436113810c81cb1a944998227278e0b9447086b301ca1a7c086d3ef275e147419c94b10c6d03969dc810d0c86146caf7967d122100be0ae8003112a0c54450863d000203940438081077e118c3f3802f113505760018001111a042c44d87b510fd0556041808527461d9c3b887ab10524fe45648936800300343528003002e020c0408001111e254c2a393c7023324b41f293e681531dbc68240018dc600340018001065e0c5403f897f136e18f444f8545010e02041a9884a80ff151c98140018dc6003400180a9111a29ac2a3807f0026000449e8931023224cc3c088e08153020c042833d27f21ebc416800d000601fc456889f0026151c00088a10232224c05488948217000c00b8083010a22349fc888e805f13548c8400d802e257c00188a5010600bc4df93a30ece4614085800d1361042e00188a5002e257c01789bf2746042c4e289890ece1eac9f389410eda1fa43c48003114a021c0408085062a16ec47f8641048a572c174410b8006229400b895f005e26fc9d189890eda1fa404380810c7a0efc89a402f805e26c402d89cf0dc6004c4e28003114a020c0408b6b040218fc47f402f802e257c00188a50106020429c802f018f205404ac77100a706a40b0402f8106021c9cb400da482268a001c8e5002e014c48488d7005e22e40aa8003119e55f404180870a6600340288903131619048894051867e020c043851124465ed2006c083124e247447789110aaa1904085400380a202040018095001a0cc40634153a0a23dd41b7902c801b014404180871c86054c352809505661b0ca818155001a18c425b967c82a7014404a82b30d86055401786a5028e020c043815317da390a0a9c147003602f4a8c818e81f31b0c0cc4051805e025402886c306621a9407c89a902e64c0a07cd36d01fe16ec0ae4051812a003415986c302aa1a94a8186312cfa03fc25b400d812a0acc3618155005e0cc435283290646014416e80f9001a1e0c5f691252a2e054a07cc09506620acc1948081018e000a028c2b306620ca48a586c30d4a021c0408085201a3774a81857b02d2404c0ba8f9702ee01441ed85eb01f223ea0bbc0850102377496280f911ad05d604280811bba013c96280f91386094c4d5415d81020214454899311b505563a88095917202540418085116623ac9fc833d0f5a1f0c8ce88d681f33da480740c782ee4c0a056c2752c5d02566d886bf2752025401780ad018e1c2c04280831e8618d404180850b82172447098191e7e17dcbb38f3a818f5b3435f86a50c5e462c28f9828815b025435f802f0d4a02b4317964723160becc1440ad812a031c3a086bf0d4a020404295992c8e5f441b195571bba0b5ca784095805e1a9404a80ad0c2e00bc0418087010a3d0413f865303c9031e35280ad82ea5daa04ac6bf0d4a021c04080851bc626a404a95992316543c3168f14812b1afc0408087010a378c4d486a5305209fc17d865326b100be04a802f1352020419b930302e6000a017c02f02ba07ec04a86a5010203e406396cd091212141b3817d06360554a2195570c621a8c36186c1049a23848798297015903e6017815d03f60254352821319e205f407c86bf2b320c7c5f640f9810202146cd8ddf010a020467881551b46379c8928de1099603e20bec095005e057419b964702fa48f412c417d810202540428deb005e591c6f3815d03f605f46ef4213805e05740fd8095010218bcb2382130d861b041b288e1303243cc18d80ad02aa0b3a18dc02f2c8e05740fd8095010602046dc8dbb02fa36d2109c62f04250b3e14b824c842705740fd86a5089e2fb401891b904250a5e07c808102fa384c2658dac849b02047028e011b4a132c4cb89a70aaa2642109c02f2c8e05740fd8095010602046dc8dbb02fa36d46c38db282fb1bec07c89c30aa226d2017c1fb02ba0254b7d913f0d4a26a48dc94432a1e00bc35185770102021c063848f091617040be88e082bb057404a8081000505f670c82131ba905760fd809505ea00cc0138ebe81f3253c4d3833d126d02560fd809502ba180c041808502fa25ec07c893882fb020c04386e5272e20543da881327ce5a74499415d812a020c043815d127a0b3c4d6415d82ba) (ReplayFast.packedGroup 6 0x182cbf98128803b11cc23b846d08f6119c1b6801d0106339c797908121d2433404a82db010a182c2e097f30219021634c869d29f60b8c3074083803a020c23d808506da08bc08580fb3096386c9388fc9047208dc82580ad204d042e042847b1d7102161b6847708f602bc1179207010a0fd4212842b20e242ac01e806f0e52478406391d3078641140798ea930ae3fe48ec82c72526094481040c788ee11ec07d8ea8810b11cc23b847b0a9e021483c844319c2021e8f79364810b11dc23d822f2282021c709975f309a0212043c47b08ee45041b68ea901f649c41178fc3047208dc82280ad204102168558fc321b217aca414083803a11ec79a847708f63c7c23995631e5100762398477045e153c0428087003a020c77a8f230c5e3bac11982311b56613476c408381063bbcab18ef08107119c117808308e202a60548da92ebe3c342128f270167105402140a9884a08bc11c82331dae3b9c1f5816d0ca22602041c0b3010302043178ee4810308bc11982311b4e613476a401d810e02142398477003a020c06380a9010240aa054c62f0151031e1b6920702a6419c65b8425012260f41758f8c815302a46fa80b387560242054c08f06da481c11780e7258a4c7400f8091018e3dca048c4252d61020e11790750c5e37bcc268fa8803b021c042847308ce02a400e90470106408c0468281266a03c47c4836f213249647564083845e01fe11982311c2a61347e2401d88ee11cc05880af016608bc04780832092042c073975f258a613498e903f003a18bc7cf8fb3082a401c9b181cf0e52024403f8fd48217020c3178dc924e639ea048c77f23c2087c19d9292810711dc23980b10a9e02441d5836d08ce449408580831c060dbc6df80f10382577492b408385be020a085c22f268e4b12048c62f012237249398e72816342fc82180b11c1a08cc317901e816308bc962804f0c5e3efc118901e8153021c042836d08e611dc90380a901624824315904121220dbc7c040b1884a17fc1bf40a986da481c23980a901621094c1e914105b61814642847e81630db490384771eda481c90484771ef611cc7c0822f2b16043479b82c705c618bc7b28f6b046602c46de81572ad502a61b68473021602a408682e32bb5031e1b780c7212102a61b69209084a020430296b106de02a48a08cc126a9042e085842528c1042e904847308ee042c820836f2121042e1b6920908ee031cac5810b021b02a436b830c821711dc7a29037058e0b8c7e9862f200a06a4058c0b106261f94949856102861dd2063c36f045e031c70092c5009e18bc7d78231202d031e119862f202d021e042847308ee11b423380870ca2042c83480c72179042ec0c809520e5039616f82eb1fdd031e66b862b0252405492b40a9861200fa043cef31e563c8478b8f2d303217b43048ee1014e4784394938127163c3a042c47308ee11b405784670cda02140438f211e2e0eac9c59321228260647878ee107ea17b401e806f0e524784053d1f70c5e3ba2043c66d08e611dc236808720d214048394095b0320fcc66f803126aa491a043c66d08e611b4093812924ae3aac636862b20290216336846d1e56439c1b6866d08da41ec23b90c70a9e11cc86d808f04f6119c31285af0756021416f80232c2a2194565855b15790216336846d08e6436c2338477218e0eac83d808390ca0c32040c42522825ac48168cab00624d9203fc2e32895014e1388496809b350c6b585f71afd00be84485f320d9005e2dd846508790036198814b1ede16ec22083e30731000e2308c288003230c6f98017000200bc04180810a86058c3b587fb298a253a000c003000222a2001c02f035200bc04180810006150c0b040038ed645dc001918f115d000e00181e7276a000c0f588da8007000400b8053219600040fa80870102021447080031b86371ca428dc10c5e37342f88dca800700040fa800d0d8600bc00b8083010e02540018f39009a029c1b840038002000c38f956b00fd0256006802f0002000c00b9645258207141b8407f810202141d29413051a264c547405380a60034361802f01060a2c00986770db2235c24884d32839014e01780830102021412080a90f1500be001888280030004001802f0a8614d444e402f8106021c029876b0ece45dc8c287ab272e00bc00093e71272463c462891680a700040018083010201fc0298d05113901fe001801701060204682888e80a7000c041808100a64f5c26d889a805f00bc00188a7002e258400089b50106021c04089a709620432017c02f012a000403f89ab0a72005c4a98083018e29ac19e9453132d031e01780950002020c4d58087018e14544cb40c7805e025403f8001135614e4abe881310d252344db863d12fd0256009807f000255f404a89ad000203944bd409580fe0004abe80c7021e042c4ce85390106020404a8b28821f14e400b8083010e020428a88110fd2043ca0c8954821f020c04384b1010204360d4880a818f005c4a58539010602040638083010e14544bb410b802e253a03fc10d102601fc085410d8002000c086889c8217000c4448017111e00043d9887d021657bc1138643021d01fe0008003113a0434409807e821b020c0438515113501fe0018017111e1ecc3cf87c702160acc5fd805183ce0b12017c0010006005c0418087005e))))) (q (q (q (ReplayFast.packedGroup 6 0x2340158089292a5e6c3539491041605a2069d1db01a5049e0b9829f01de03ac352830f02c6049c4bc41738d225e4c59b416d817a2fca0b1c16318e105a635386a503ea0ffa0b1ccb9188105861f68c6482bb3624b14940082ab18fc51041538aaa12bc42141478a823a0a050c09f01422514159835b27de09bc0a386a88287150c741409b807e026a09fcd0d02f6185208cc00b0d4a0a6c199897c821f0ae47b3403f8ca60fa4766803e821307dc26341078eb6005c1f4875a81a345b436a40b9a2d6163a05ac1c518a9022e05c86c30db2041c04583e9016a004cc5096e3033e16ca05cc08b07d202d400998a12dc602e4337865901a102e60848119033e002a05ac08b0172043c05a93b52932176a05ac0b9016a043c14f80c117e502d605c810f002602d41c096ee823b180cb1c404d9a7e013205cc119021e022c05c881703aa1b24a6a8cfd078a07ca05cc1190d861b6404581d9021e0fa435393b503ce4e3492b8301289250c42dd93391a060ed449a80b88233043c04583e92e5e0342087c10f00162702038c36500e25db2087c677033e042604597a0820f022c0ec86a726720bc49a640b581a2022e2dd8c3d002e1a9c2f385e50882041405a86f5049e041c087808b0232069c39581090a4e1d5435f908b00e1046633b81190bcd043e08385e7016a093c2f286770dea04142208c3d021e046688e9414821f2c0c7de4107818a179c05a824f0cee179400b8bae816b179c22085e5187a005c0098107021e046436186d9016a04740e284ff027e00a40ad925709e904fe35382b50ea9046608280170bce5c341b280710232005c2f28105020e043c09f972b085626ca09fc4410bce004c35383a72812459c1e482bd0d7e2f4c08cc3df0ced043e08380130a9a4c0a083c0270bce004c00b96c70bca041c182912d2dde10ac33b945f1851041e009810682171ae48194105b136041207dc6431b0903de240832081cb0394bd980fa8173134c21380f713b9020e359940104360ea200bd411002e02e48d2808311d20ccc00986a70136153437b40b98172116c085410da9ee256205cc2d510124ce421580b881070ccca088b7d0106439421e880916fa0ccc04180130706043418182df043a044c854408396fa010447494110026043c5ec807105aa5f8c25a82811d82020c297410f96fa49a4009915324c60b52086c45b0615042e1858808820f594c15a86c303b904162dd989d044e4c445ea940882072ef42cc40ff8b82612432892bd2b7e558c1e640fb81ca0324579867104f21c3a07bc01307b9039e1a6867081cb197c177933a81230d3c3dd8090818f031c011847d0d5e489455640c7818e11f401186d501ca521c4c784e91631039601186d5244a306a063d487041e129c9d640b58d4e0bf2000c001079502c60008c58815f000438d40ad80021cfa054c0012a11029e00087448147000405a409580021cf2048c001243d00560008014810f00040fe408580021912041c48f0af90206277966480ff13bc1a8406f92162ada01fc6530201007616282850f1d006e01f8081003a19b423b847300de01fcab180830c5e18ac0429257045e006c0828107258a1a8c62e8ca1046632a2041c62f205608bc8058df5046261347d2407f80fe419c1f5842520ba02cc83b407f80fe410492b8029003603dc082810702063d44041808585ce04a2041ccd5045e1a8c316901b0466382c073975f01464c748518157212204fc861875f0e5a4e0203fc425012200c4c48936480df11cc037904708ce01fc0418e1504723f149398eac81070a0404680e7266901fe117807f204501be23b84730a0202c200ec67108f611dc01f80810a9e11cc0428083003a02bc233822f01e6021c83890d321b201bc0638ea93096615c7098ff91d8a00e41288a81248e408416392ed1256186c53f406fa1b241c41c383811a8e01c4254842b21563aa4c25806f1c263f0c105856a810f11ec23b803f0102153c2398085003a08bcab190872ac60eac23d84770106119c432808721da4ed407980952682432c6fd8a82812b44947e485470a9221c4ab581a5217215ac70d4087aac644940438549241a3ae2043c0f32682094449581f4810b438c83c844319c21094043408399da558c66e4081807e11cc23b847b01023ca479a95631e3d020601f847301023c8c11784670a9e11c4239866d01523bc2040c03f08ee020c040866d1ddd020e01f822f2ac638ccc258dab0cda3bd4119862f1dd501be9649270807f0074239847708da11ec057803f1e563c847978f17075638c4c0c806f007a3c3c21097c880df3cb463a85ed0c0a17fc30480ff1dc2029c8f0872900de1054ba78f0e807f020c23b846d218e11cc86d83ab19c611ec874907b3032039499086050bfe426c7fd8ce32b1600fc7aa82c70eee18bc812408388e611b42338083010a45041f8914f21c241cc66f86050bfe4d5401f408588ee11b423d9069219a42f4042862b19ae00fc36b830a810b0b8c16f90931fea0b1c317901d2b161ddc7a9408388ee11b4041808520d242f4904958b21263d4c09482c705c618bc7fa87772039021604183f508e611b40578421010a41cc82f83ab303200f499085ed000e01bc39491e123ee18bc807408588ce11b423986510129020e239847708da11ec2338ce72102433404a82db010a) (ReplayFast.packedGroup 6 0xfd455884ef00b30ef41e38e9e802b007400a89df035229ea00acaa509a601dc02c806b00da01242c0801d14f6277c0448a0f06225294b2595d129ba12b43fb88010d120aa415587530f8620143b8813320d6047c0a2875f0eca1d8400a881d07aa0edc1d08fff08e615a4051834106e901de00c801d022601dc36b84d307ea04e43a9879905820a8c0468cf91c7a4adc1d7813e811b0fd471d98c927b239640df8e5280ef0fd47248e3d256e01dc67f912f00ea4d845ae407787ea01a4a3193071a2900760468ab5034a079c03b80230039029eae88820811b469403b4089941e2a94bea8a6880ef022403b808d144e2d5461589cd17ed0236044810703fe29cc5a98a251b260a94aea893f30d213b46138043068600da044c08900ee2ad2044c0190026005c0d2854d29ce222c1d94079b01a27c203bc00b00ee010c2698079168e286c152808b12d20ef46064079801601dc02184d314ae022c256918f22021e7c6c987ff1e0101de00584fb009301bc02489de80bb006437b4049954a27e4557403da11a284a01bcbf506f618fc57c402b92160b1c0ff81a50056079c014963b22ee2e845028bbf31161b8c0678ae705ca37ea015c2c703fe06940f380292c761e5c5b6802b12162efa015c2ad068a19740cb8bac8053242c0158029034a079c2f68c21311500ae01486630056069401b90310ca2091c3384037834a079c16381ff005200dc5188c070cc600ac5898e37007a59ec3c3403d8126116201bc663058e00a42b7802b82b60b1c0ff8c3b11c6194c31d402980920a2c33882c703fe0cfc014802b006e00f49f1804905161b3432888ed25b630c2024d72d007b1f1442c84f121f100de0ff8a2f199e236450f8a28805700a419f86b10da221acaa3885510c21e8c3e4837304ce11ec19f94cd032a036c32487bf1036029c054805d059900a619f82c7005200dc145802b107500de1638029067e1ac4390802b8bda1b34476962d0c861874021833f0d6206bcaa8402983fe278c0d281e7056e53347ae87c280370efc9674019815a006c35386f3003201240fa938303ae441200cc01b0de21bcc01b80190de600ac12e80290d4e1a940b040298052006c01e80e900321a9c37986a5098a1c34187403d807a006c37886f32f3a09840d2403d80ee00f408984f118dd01de00d843100ed00f600d86f10de6034a015d1db003500a600d8019005200ac01e84310ced00f6352824b197500ae65e80290d4a010c0158cb5080a00f2015c0290d4a010c0158cb3082200f627e8cba8057006c35392c280531a9c35280770942010c65e83c719661944147401b803219dc00d802900321bc43478693094a12840728ff2805300a40158c4b003600641be8d1a805701dc485801b007a00ac2459552807b010c00d854f0d4e1a941e380892aba00f420783fd1f06335c2cd860301a2084201ec0430d4e0f1caae801b0d4a03342cd84fc8037058c00d811500571a9c1e38043024e023200dc0770d4a1d3c03b803d0056006c1fa8169022a00643538ce9195a330c66c80d704ca068423b843919d64abc03c80b11932132cba7812518bd02b600c8670805701dc25086a50056092c675402b815a01da014c0eb00ed006e08a8077083e006c014802b18e604bc666402b89421a9c35280ad005633aa056c0190ce21274252815b179100f625086a5049500a603b84a10d4a00a41258cc2805301dc20f84a10d4a00a41258ccc8053045400d802919d604bc63b402980ee128400c86a70d4a00a4656802b840e0efc11e4029822a00f403b802903421a3c3888693003219c425083f50de21a9c06b8265186a02b411784730ca20424c0c8c8f0a4e175c604402989421a941258ce88037006403b8671083e12842528169022a00a400d8caf19a233bc66280d704ca4e0439787930522440c1b681c9190d00a616f94972639006e03b8115094a128400c86710262107c24e868f0e22006c65f8ca51902331c06b93810386056c39781c908ba1e4c1b6825f0521006e03b811502d2129425080190ce204c408d83f5034205cc01e8029195a035c132980b003602b2014c01900ee19c425084a502d2045437886950de61a940148c891962070c5c8906f039252d4a838ca305420db440c9151193500a608a803d003201dc33884a1094a0fd40b486950d4a056c0ba8c7d1722206483780290392541c64e8c9305420bfc01592ec82eb00f40d080d704ca4e04056872f10721a9483784f10ab642dc3144173883e006434a86a530fe329c6668c8302b62e4440c81c920de541c64f8c9706da0a848a84131883e05cc0988ccc82e700640988cad19d6056c9c0931d0e5e6094661416980ee03ac03b86a50e9e32ea0b1c0770d4a1d3a08ac0770d4a03ac3a78c4a81d71a9412584a1129903366648ccb0806310a03bc0190ced00ae00c80d7019a315a014cc67003300ac01480190d4e1a94282402b803204544cc4029822a006402186a70d4a00ac4768c4d01d61da403b8cd3003e0fbc66d802907f24d9c675411580321a9c1e38114824f10742098cd2822b006402186a5129a140c046cccd082a33aa044c08913363112044c3fb0812310a015c0190d2231a4b33402980861a9c67283f714710066093808900520064046802b292a5e6c0b1838d22c2495c08a8c61187e04ac62f41638032)) (q (ReplayFast.packedGroup 6 0x242c01e8aff15922bda05cc139027e18f41ca8afa812304fc31e8139072a2bec09f8141000204e403180c710c21f2442f88250eae008c16383110b8613dc9e581712db206d409180df04ca02e409b81a10aa602420a0c13900c6008c1658ea70762170a09fc13900c6031c42b8023072a569c41e86cf0dca079c00081a51a960b2c58783b115d504e603b81ff018e215c011868103fe008c063885709e21e444f5877d15ed04d61638feb174d04c631e82f280e34ed4c4d8071001b0034bc541278dc60742092c54115fd037634e80dc823f24a45ac411d8772010a08dc4fb0015045e08b91732d3104560ab8114822f1bb411f95c30ed61dbc8bb87c7058a071c1bc40a18566032c9f780a1000204ec02291a90f861f0440690ff2bf6211208ace4b01a1042668e850b1ab503ae26e804281d307ac17640e58596000200cc019222d037600c811681b700648bd40d780325d1206ac0190405034e00c860681a30064aa140cd80321692058c0190375018600c8060815b0064a9940a980321d52052c01917ad028e00c83ae812b00640bf408d803223d2043c0192a69021600c9154806f01bc02180370d9a0f1c27683bd061a433a040c01927d901be02184f9121601bc42b87992ba2463c58f406fa7a62d7a01bc70d0526010c040806f034a079c04284f316ae00dcc454085834a079c1498c23034a079cb0389f480df0a4c0378107158901be04082930d9a0c2cafe93d310aa43fc3668043078e141c830806f0421020600c974500320ccc149810700861bdc30380a50002079c04086ab010a5b5c509408580320ccc37b80a503ce010c2768c22810328c460384ed085101be00c833505361f54aa18000806f1b3402180230c3a333c55d801311d9003e0078f7080232ff4333400180022a64021854107720044000804301020a9452b4015907e010a008c011234a005453d4001806e004400084fb225a000400884fb001601aeb93830480030044042800b09a60004035806f0dc6021c5a88b470aae30b4a1281550c861fe4a108ad110420ce42c94087810a01ac0378aa50d6e0a9430180110016134c371808d0aca158c09094a5095a552c3fb87530f4a1c5c09981351ca20b4c2db85b501aa0d24043408d8d6e180c008800b09a604841cf4085800201bc00a8ba917625b44593400180de0054000808d010a155c5d8408d802a02340084001802a0044000808da34a2ea2000c06f002a02145d884e10d6a0b1c29d8c2d284a0e7cbea87f9023e508441082730b1e16341a581b30f760002042d1a5002101ae037801500222ecc606800b09f6309c30196d12faa2d4c1028b8880bf089c3e883691e660a1c5bc40338dc656aa00ac033010a004402f81eb002a13ec03f8042802b01bc02f863f03d600542a580110dc601ac16287a10dde01fc02197272e6101ae035963c810b017c03786e30c7e07ac08e407981420bd202fc03300be01bc37180790c9e18f45f3407980be0bdc037405f955e29040088fe9002900de0458010806700440458ab0802301bc0198011045e5e2c5584011803200cc55a80790022005402f9533006e2ecc5a98c27067e023201bc03700be00540138a68806f017c01b8084811b21ec606408580f229ea02fc0332f162c1a01bc01114ae00cc00a8ab1054e30a40ed821b0f5e5d42019c019156a004400a80632a66290400c803300222ad42e58079002a018ca9980370d5661840f5965d0c3e057402188d9176900ce00c8ab500f2004400a80630a965e9458d8b692c9e58f4269806a80232ad406388610f92215487f885d106a215c3d68023058e1aac03c801502ae00cc046808515c623e456c8d992476066c71a819504ce036c23d805f012a1d2c3ae801103a60504bd14085956a031c019808d2f160534042408d803200540198ab5018e215c37197a50c065e2c01b883c810b215c3cc807917662e2490b82a7009100ce00c808d156a008c0638079002a0214a99803317662da45d8898702dd00ce042808d156a031c42b86e3014600cc2f18b7a806700cc00a8337156a008c355822701ba2512051c019002a0cdca998ab50046309c5c4803309d2089c4a28f0b04d902160468ab5018e21843e4885521fe217441a88570f5a1e6401182c70d5600540ab80851b3248ec0cd8e3501b60654145826708f6017c10d90111341021600c8015156a008c03c8bb32a662ec44c38b9c80bf0cf4ba883190d120ac415781410ec61d8440d80850146192402f85fc811b2ad40638857002a4ed40f380270ff21e6490b95f10026180c55a8a6b267213a4a0d4079956a01e4044c293018e215c10581e723f901e603c93b5002e5dda03cc019002a01e4ba2870d156901e655a870d00f22e244d7802480f3309c55a8107156e082c274890e80ef0064bd2406b867e1e5c3cc90ff0f863eacac4404990c21f2442b87ad2ede48ec70e9750802b01dc024806b12d6005203bc01503fe007606388570f32111c1624015802a010c0248077003a114203bc04900ee004c615407797ee3d3c037801d176e289c0d488cb17164e845aa86e3165218f43b8827d00ee057c19c8479161101de7a7966b17ed01b600c93c6802b005455a84f900da3b7c03c802307cd01b600a8049144e0a1427c86d310ae1fe4a56868b097e0ef4035c013144900560458113002a) (q (ReplayFast.packedGroup 6 0x6c4080407f867e295203cc6c326ce1b6202fc10b028101661e78042809f044c73f401b809e006c195801d08be0164029c63d00a5016602c86e30249016602780410672066c06582272062063400d832b003a16d41978255052a096c0278339008201e41b4817b0c060a8c1598059016a0594888401b809e117c00d405d8926010a00dc227009e0ce4082804103ce0174818818d065e0074a5485b5003618f409f813901a21acc03f80cb0002054c2aa82a30142017a03fc13f03320e6c09b405d8dc61a140bb80d50f36032c0c8401ba062063400e85b503ce180c00d8189259d006e818818d003a16d40f386030082017400d813e80bb40c40c686b30b6a079c3018867259e58243778d1921fe05fc3218e392772000434f80cb06ee429a02cc00102ea12bc0b28842809f242c197807721ca013a02bc65b0cdd013e020832f01a601dc00980992ae20e72020c3330082035ca08829b05aa5f8cb11849f094e0a0406440238666005c011810c808301040218017003a141c26b804f02260162027c0410086005c00e829b022a05f403f81e72a3e065a020c041009e088ca088846809f0104199829b002e096412a804f119a04540fc40418302015c14d833304b20274ba182990082095402e9411002e0614136835903f255c48e485c9014a146c2c5405781760604113805706d6137a02bc01705360ccc02e941101c21294339862d044a068c04f895901ea06e4431801705360ccc02e9411094a0894339862d0346027c4ac860100ae18bc6b18052813f0ccc04f80e3013a23041c982e105ae02a42a640e181c20f620d1c2270666005c00e80d3032e06861df8052833f1acc71c82d910f106760d88116827b04f418b401d803a2b0a08ac01d0229059600e8164833700741244199803a0c920cbc01d03e1065600e819c832300741af418f803a09a20c6c01d158d062e00e83ec809700740254189803a247a0bfc01d216d05f600e888082f70074b3a4177803a30ba0bac01d068d05ce00e81e282e300747fe416f803a2c420b4c01d2d11058e00e8b8482c3007460c415f803a2dc20a8c01d1775053600e8b42828b007457e4141803a2fba09fc01d174904e600e8bfe826f007450b4131803a28b2093c01d13d9049600e8aca820f00745864101803a2ba206fc01d1629036e00e8b5a81ab00745e140d1803a302a067c01d171d031e00e8c248173007461c40b5803a2d8a055c01d16fd024e00e8ada8113007456a4071803a281a037c01d13f9018e00e8a7080b700745194053803a2a82028c01d1609012600e8a82807f007451140378c36010a015d5dd000100a6c0f82150506139a011d4f72256014a00ec023006e00ac00e81cd00910076015803f150a00dc5258023276a079c2dd989b005200742c0800d0bca02ac4f483b5154606c40e88093016900fe01f8022806f008c08280288057008c014802b062a008c015948d005100ae00e84e927a6215c3fc802b122a0002015c01d09d24f4c42c853b00464ed44b586e3005200ac4e8841913b500ae2a4814b00dd008e00e8037153a14f44858ac50dc6008c88a8d10804700dc01188dd004a00a2011c03712162b14355805113c6007454e853d005229fc01581b114b6008cad393c1031a4452028c03700a2242c562405180a200a4198801d006e2a7429e93d310be209402d80010a92052c30688750b1e018c19c81a314fe0c9c0c492510415018e02d800100a24f4c42a90ff005200dc43a958906720b2c52d405b80a24f4c42b87f91229014600e80371a5900a6014803712162c2c56240499216007449f89e8805300742c085e9276a079c00e85810c0600a436a88570f321fe415f868b08dd00a69da81e71216008c11081010ca22d84697401d809200740144049805200dc031805100e229fc01b80c710ae1e64056807714da485c153804900b62b12038c05100c6035c386406f8662062c97f4063806e2ae4028c029018e215c3cc8051276900a603180290932004c01b834300dd018e0148063097600a408380371572290c52c89e1157e1b8c0ed80cf1535018e01481cd0e1900a60148063002629f2031c063005200fc00993b5020a2afc52c81e71cea0402031c0290b76018c01f8013276a179455f8a4313c2079c54d83b5024d018e014803f00e100a601b8a7f1572296c014807714da06dc5544037806e022403180ad03fd022605c8089006e02b401180c710ae20ac0f38131051200dc3cc85cb04ae485c15f89f705460cbc9f780d302a102e630196e0811300dc0d280ad0172242c01b81a51156031c42c800112ce034455180c710b2259c5328089018e215c3cc80230b96485c153804921f9034601b8079034902e601b81a5066e0342048c0db000100de3a18036807b149c0004037921602e41ca8137007a286401b8a6b041a2b5a01bc0b9072a00f450c8091006e031c06a8136817300dc0638023026e00f402d8681143202e451b80d58f32172c15392170092037a02dc05b0d8e035206fce37024a20f205cc0b915bd00de09b8799007a172c01b806311b2037c28641378b96215c063803700c6236448584f1018e304206fc7990d0207acb1e80230c32485c59040b9832229e2048c03d00c60e5457280c71432115456f403d8272180c2e5813900c60e5409f8091017218f4063885f104a) (ReplayFast.packedGroup 6 0x132482f4015800600b400a8041037a5bba020c00301160f1caa281f509923e8a00ac003011600b41e394bf12160cd40f38041081601241c8839729361c5413c829f012200540228555011a5a5200ad31304560052024c003005a002c0de84fe808b0f1c26490628083551404a8958805b000c19a811b234a180c404804100062024a5f808b005a2aac51f8aa9077e03a2016c0031012022c016841711a10106485804117e200b45a2404180061b8c0458041005a2fa45f5815515ed01063718b3d167e0554567403f81860412019d1a5000500be8a0914f005e00c4c15402f806600fc0208045016600bc68f4045a15a142c7a6404182960454084403f807e052c08a8d60807f35d405990b28067061445b8153009500b600186bd02420a9400584d32a961d4c3d28133273a0b42004d5d10011007653c84d514f90066a5f800280274af4001400d8116000e4858013008a00340b9860300060652009c0190082242c00180130316007401981250dc605f200ec01d0162006200ec013003201040c5890b02e6000c0be401b855602ba00cc003003600643018e828033004c024801b1216000c00c879d0f2e1e8441790ff0f56007401f86e3008a4c6c01980aa803b004c00e86e726361bbc0b880ad013e05140f581ef0bc1006690c8013008a00b401980190126004cb19801c808b05c400d80031d0500fe06781430066016a00dc3b52672068400e4003800605bc009801b0c82041c48580df0dd200fc093804500a256bca12855701120d740398098808b000c00d864102de004c08380931e62014201fc0df0b7600340e683e30bce024c08090311256079c07d818c8037000c0b785bb121603440a2801b001a07342f3818f027e079c029401b800605bc0098139028a028400d8073028256bc0a6401b800605bc0098139008a063a001c90b0082006c001803f015618f400e801300ce018a01fc065045e242c374806f007e4ed400e863d01a20cf412b805f11960f043e181e9035a480c91d403f80de019448586e903ce00fc00e863d01a2017e19e82a7057e095cba4879710f2086c818866b00be063201fc1e700ca055c485804100361bb40099339076a0a9c15f879f0ffe05d401f406f808204fc31e801d002605447988a7880cb0104001806500ce01c2032c90b0dda01bc9da801d0c7a034409b80ad027205042ab806480df242c0f3806f026e016c31e801d0b760f84ba48083031901be0018067804a0062001c0410036000c055863d003a4ce41da890b019e02ac31e801d002629ac2aa86ed0e66058c22996ec8007242c00180d10c7a007499c83b51669000e44280670c7a00742198013000604c2033c13f02720cf4056813d026d018e031806e80cb0a9c03340638036058c067815f14d606c44914053ae9208d46c4403f82c2058c01f80c71af229e2022cf310281009e0138d4f02ca416a013c17702a6354200dc01b004e2ddc32a92670592231c02282270fa20aec197832711320274c1580e11411012e7ab90eb0a16437a01acd071d660464750402f9ade142c6ba402d921600b401a863d003a16ec031800d0a96009404d84230bce1794065818d012e4c44bb6822528be199433b88fd061e001c0c9802e806b04fc0688053001a02ac19e8025095e152c09c819f031a33f40f3815d0d6a0502016c02500c6242c006804b024a14c4393802d0dca14c443390ff0e4e19f401a40639216018a001c1510c7a190400e810700064ed2031c54b02d2009201ac53100ca00d43814053803a014c01980630a6200cc485977f0316012c2348048801b009c4858021001a00ca01dcf5b1a6604ac7694033803a009c2e5816f00661b9429a803b028a0efc0c58482807718fc01986e50a6a07acb1c4035887e225a019c0d70065008645a80208067242c0128033011e02dc05f80c10042036c058816a806701dc012890b006a00cc07180db01ea123c7bc4035866208a419483270d3e625a019c02500660cc4087803b030e2bc45048035065200acb718948807700ec2be80da807708b406480ef01e20cc405c803b265502e6193803b8c5e19d2000d3dd000100ce06a80e101e9009e48580ad03120cc40bf813b0172009c09c855500360b9444c8b77128a063421f8643007657ac2884027804e007431e817b003602e43718b77128a190c019970910cd02e605c818981ae0cc40bfc01b044e0c9a05cc0b9004e0074372853301a218f400d93af16ee0a8c32a865704d65322082c17f20e5036e06b8025020900ce05c803301b505d625684c081db0fcc97d8031003e0be203ece8b031239fc8e18e81023205d467f8e8501da01f20c4c115021a3a14c1e8e80830b35f46ae8d20830337e481782391f4d05fe83e850b1e9105f60b8963882d305a405c8551018d05ee29985370271010e1eb804282ef0fdc02141758802010a0b6c3fd00850596201804282a7103c021414b8836010a08cc4090085045e2028042822b1034021410d87f6010a085c4ef008500062948000820b14ac00040f58a5a0002071c44b00010386226800081af052c00040d589660002012c5490001005e00b802481a704640204057893a015a065c0c102d902ee37a90e480cf135403340b592c6010a054c11318d5029629a8b40814304e409b8171027e066408b86e3013f242c0684099824e)))) (q (q (ReplayFast.packedGroup 6 0xec06c8665009200741b94053b032032c31985c707e5013e0da84eb014e246a005c0330c8601d4006808500e219bc01f85b50922134c0058037007a0524037400b8096002a024c6430cde1be437d90dd1fed00ee32186710df202a404c82772346040c37d8ff680731bb425c8559058100ce163801880030864000403185c60002017c2dd000100ae16f80008053021400c400789aa001a013c0a301d500860348049013e078200fc0492faa00f200cc01f0001003e00080191216003c11781130142003404581f50046042c37180270a8606a40108029047608e49f04029801a39947228e3b014a025c2ce85a3002a02d2013c9e32a6e559488f814e8043150c0d48379003b57443e14019801e044c031800d045e07d4301809118c63914a9b819d2d2900460198000801f003c048805b00d200f4a1288010ee22e4c037400f800208bc00f80690a86012c085800d0126027cacf4001807204a40004007a7be45a2000c019001e000430180110042009c01e9001005e134c02f86b92faa529402787f7005243fc40180071ffe17dc689801c804f00040088021005e180c26981b50b1e20843fc8027294a2952013c02f09a606d42c7881f21fe5624016401180020044010c60300610046008802c803b242c02940118aae00f41838a54801f0004089806301223922000c019005e0004089808700f900062a5802f010e242c00093671c7653dc03d91d11e26538ca6d8183011e0cc429187a9003a003a000c011000200aa008c03b005e242c2d380770021000601d802f010e242c000809d1a9a052c82c40018076242c0178087004200049a995f515e20154013801907dd000601d802f1216008c2a590c91cfa167474480650abe0002032c07f007900ee485807700c90076055809b1689001600e8005006a57d41f794e3001a02d200ec02b003a00ce050808a803b242c0118033003a3124005860300762a9cb26831d1aee17540068ab88077180c27580330075002e301805b001656c401e403b836a00ea00ecc150009002e005801c800701e400140ab801604d2008c00b002102a600580e6814b002c95b40a18016077a04fc00b13dd02760058bfc8137002c7f540998016512204bc00b1c79025606280028127002c2cb40918016251a047c00b2e6d023600597408117591400140898016280a043c4fb00050216361800281071b0400140758016293a039c00b177101c60058a7e80df002c53b406b80162e8a034c00b13ad0196005836480c7002c0e2405f80162caa02dc00b14f9015e0058a8080a7002c596405180162f02027c00b162d01260058a608083002c5b74033800601a400295f5006610dc04594fc8067000c01986c32c8a001402086030056044c26983d31216022c0118049294a1fdc40087f910061e8441084cd2d4a009418e849b00da5a52025d72700050016002802c806b03fc00140058016000c0258035005612b4045804f0c060c140ef86d909a612f440087f90f422084b52849b00a20acc1978677053a001407c832300ae267a002c00b0006022c027804b0c0600ac0ef86d909a612b425e87f910425a940288677053a20043d0849b060a3acc0ad920906b6012c07b866f091a0012028c1f52d2a398a027c003001600d4035802a809700d401580498016000c53c830503be5c9c36c8603154e134c05393ca806b3acc01a80491cf2012c74e80b30e2a341a025c00d078d00d67508035022e043475791d11d3901260248e9d01664f64683404993f658fa023c4d3007d010672b8002807f1b64001403d801629e201dc7590b2900ce00583050055000619880d7000100b648580228057000c0158d53283e00b2015c003006653047428047303657d4089913101fa02f4b71803f005500ce001803309f6538c7424039a83e000a016c00b000600ec7bb802d038a11240ab803d1bf200e404594bf042e001c020800b010d01066fc902f04c61cd411781f5030100f600581c502f23a1201dc0691d8e4764742402d800600cc27d808b005900ce001907b0dba3a148ec8ef9025a04bc6a992391eed00be8968002804700345628aa3077e18f40a3401f80160c1200bc00b0396000a00ad3072282453c00f83ad00ea00bc01e400b8006002c269890b0116005c0208a9d1546008c00a8a9b02aa28f416a80330109005600180150116005c0208a9d066a0c0c08d80d30a9606f40948f13078e13240fa8a3d03d600ea020c003002e00541818a5302b2440454b40178006150400a808b00160c0c26980170236034c26496652b3e0a9420b40178006150400a808b0606002c2698049066652a400b82212cca0efc02040498006008c2a0808b009100ce0128491014900c652c9101154d008e00186eb0d0a1a0cae6800a802b000c011801502260064019804f0236012c003816710123a2c02885f30be23a047468c47091a00c408892471cbe03b41c48e2a80a327941c58aba809f0054089801900f9012e00c838e8047000c02580150152008c08d8aa7009e202451f404f800605540458aa88097005443740238006022c01180150152000c024c00b09a64454ae740238006022c00a811306665514011829b0412529cafb80d319fe02ec8a980cd023e3a14a058153009d01160228ea102a63a62022c16502da3a72020cab914da3cc4554402d878e) (ReplayFast.packedGroup 4 0x104153801c800f0004003805b00ba002e01a806a800f0004003803500e5001e038890b2aca180c01a800100a2001c5554001801e00642f6802d001a01c40058a5b010a011c00d89e30062150c0d4832f05660004ae887530f8604cc77183748037003403880670a6a3644ae88a6d104201dc0918ab880170034038800b2bde2cc443c400f8032006c006800f1489006e01680190d66002c0068071148a006c52d802f2d5e465411d80291a31006e0068085008e006c37f88792ba200a62a08a9c80370214023800d00e20ce419e8a6d01ca14d488a802a803300a400c804700361bb4301804b006e559476788310ffe00e434584be803700a4023890b0046006c1df863d280a130a00dc0291216008c019801b011601bc54d82f7152d006e00586b30b6a00dcab2810b09861ff43fb882f106a43fc2ef85f90bf607b4021966500361bfa01cd565097e00e4b3240038006213a018c07114da363c4f1402f80e20cfc52d402bab9e1a0c34294a0803b04740859664801700642f686430ce2002c01794850062037431a400b8016025432185ed1af619c433780f30032000c042803f1fee1bec081802b00c2026427f85ed1af6013400680ad09920f1c0898e2f02560162005c6430ce20a2c33780f30032021401f84d3001617b4029804b0c06)) (q (ReplayFast.packedGroup 3 0x453740098216001400180010a6a3644ae88a6f0046208403b81231575001e0008ac0800b00141e380030226001cab285430352042c72680091d3e018c05285a30b3a025c00a8044800f001400080351bca234c23a8a14800b000401a8ac08007000c03880051216000400383bf0015001e01e80350c060004039805109aa090a002c00111b201ac0258541007a440402f4003800e01c4ab28003011a003c04480170032004c00285a100da0082007c00f0a8201ba007c077003d000e0858491078e003c00140178126567a001c0210032020c00b866f0566000c32d80268033000402b400f80de01dc01a85410002) (q (ReplayFast.packedGroup 1 0x2aec0068557009e000a002c00d006a242c0039565000a00040858009004a019c040800b054e4864b32879d0f3e1bb441787ff097e1a1c52385e08017) (ReplayFast.packedGroup 0 0x1a8001000a004401686031556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33516 : (runProg 6 (evenMask 217) (s33516,get4 s33516 0) p33516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h42 h64 h76 h79 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u12 Z456 12) 26) 42)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33516 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R Z7630 u116 116),(R u1 Z4 1)⟩,⟨Z932,Z4979,Z932,Z932⟩,⟨Z1824,(R Z5737 u102 102),Z1824,Z1824⟩,⟨Z2652,Z7002,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4050 u20 20) u84 84),(R Z7762 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6314,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),(R (R Z7130 u10 10) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5278 u107 107),Z1393,Z1393⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6739 u10 10),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3234 u64 64),Z7258,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z693,(R Z4530 u102 102),Z693,Z693⟩,⟨Z1637,(R Z5541 u102 102),Z1637,Z1637⟩,⟨Z2454,(R Z6884 u10 10),Z2454,Z2454⟩,⟨Z3519,Z7468,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,Z7672,(R u65 Z24 65)⟩,⟨Z1051,(R Z5024 u107 107),Z1051,Z1051⟩,⟨Z1846,(R Z5809 u107 107),Z1846,Z1846⟩,⟨(R Z2687 u56 56),(R Z7036 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z290,Z4099,(R Z7794 u116 116),Z290⟩,⟨(R Z1229 u84 84),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2073 120),Z6466,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2963 121),(R Z7153 u10 10),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4347,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1487,Z5426,Z1487,Z1487⟩,⟨Z2334,(R Z6777 u116 116),Z2334,Z2334⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4614 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1680,(R Z5602 u102 102),Z1680,Z1680⟩,⟨Z2491,(R Z6900 u10 10),Z2491,Z2491⟩,⟨Z3570,(R Z7522 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,Z7712,(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z7059 u10 10),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4146 u20 20) u84 84) u102 102),Z7820,(R u71 Z326 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5178 u20 20) u84 84),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u58 58),Z6578,(R (R u42 (R Z2161 u10 10) 42) u58 58),(R (R u42 (R Z2161 u10 10) 42) u58 58)⟩,⟨(R u121 Z3046 121),Z7189,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4415,Z621,Z621⟩,⟨Z1562,(R Z5459 u102 102),Z1562,Z1562⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6814,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4670,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1735,Z5646,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6946,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,Z7549,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R Z7744 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5102 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1948,(R Z6110 u10 10),Z1948,Z1948⟩,⟨(R u120 Z2860 120),(R Z7086 u10 10),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4171 u20 20) u84 84),Z7836,(R u71 Z361 71)⟩,⟨Z1374,(R Z5238 u107 107),Z1374,Z1374⟩,⟨(R u12 Z2249 12),Z6670,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7222,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z676 u30 30),Z4467,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1597,Z5502,Z1597,Z1597⟩,⟨Z2415,Z6860,Z2415,Z2415⟩,⟨Z3446,Z7410,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4914 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5688,Z1790,Z1790⟩,⟨(R Z2585 u58 58),Z6975,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3661,(R Z7593 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R Z7643 u28 28),(R u1 Z11 1)⟩,⟨(R Z942 u20 20),(R Z4991 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,(R Z5746 u102 102),Z1828,Z1828⟩,⟨Z2658,Z7012,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4063,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1177,Z1177⟩,⟨(R u71 Z2019 71),(R Z6342 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R (R Z7134 u10 10) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4316,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5290,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2295,(R Z6744 u10 10),Z2295,Z2295⟩,⟨Z3256,(R Z7263 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z702,(R Z4547 u102 102),Z702,Z702⟩,⟨Z1644,Z5560,Z1644,Z1644⟩,⟨Z2463,(R Z6888 u10 10),Z2463,Z2463⟩,⟨Z3531,Z7475,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z5036,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1853,Z5821,Z1853,Z1853⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7041 u10 10),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4123 u20 20) u84 84),(R Z7801 u116 116),(R Z297 u102 102)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2078 u102 102),Z6506,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3018,(R Z7157 u10 10),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4368,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1498 u125 125),Z5436,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2344 u125 125),Z6785,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,Z7282,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z770 12),(R Z4620 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1695 65),(R Z5617 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u128 128),Z6911,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3579,(R Z7527 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7728 u116 116),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5071 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z6011,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7072 u10 10) u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7824,(R (R u71 Z333 71) u79 79)⟩,⟨Z1358,(R (R Z5186 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2198,Z6602,Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z7198,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,Z4424,Z632,Z632⟩,⟨Z1571,(R Z5474 u107 107),Z1571,Z1571⟩,⟨(R u126 Z2384 126),Z6835,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4702,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5656 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6955,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3619,Z7563,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7749 u28 28),Z141⟩,⟨(R u7 Z1141 7),(R (R Z5107 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R (R Z6130 u10 10) u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2866 117),(R (R Z7097 u10 10) u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4186 u20 20) u84 84),Z7845,(R u71 Z365 71)⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨(R u42 Z2254 42),Z6690,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u62 Z3181 62),Z7233,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z680,Z4482,Z680,Z680⟩,⟨(R Z1604 u79 79),Z5513,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2425,Z6866,Z2425,Z2425⟩,⟨Z3452,(R Z7424 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4920 u20 20) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1803,(R (R Z5718 u102 102) u107 107),Z1803,Z1803⟩,⟨(R Z2611 u118 118),(R Z6980 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3675,Z7597,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7648 u28 28),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z5005 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1832,(R Z5794 u107 107),Z1832,Z1832⟩,⟨(R Z2662 u116 116),(R Z7020 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z4074,Z7776,Z247⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5133 u20 20) u84 84),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2030,Z6390,Z2030,Z2030⟩,⟨(R u121 Z2951 121),(R Z7138 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4327 u102 102),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2319,Z6753,Z2319,Z2319⟩,⟨(R (R Z3260 u125 125) u128 128),Z7268,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4591 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),(R Z5587 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2478 u64 64),(R Z6892 u10 10),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3547,Z7492,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨Z1077,Z5046,Z1077,Z1077⟩,⟨Z1862,Z5838,Z1862,Z1862⟩,⟨(R u117 Z2764 117),(R Z7048 u10 10),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4134 u20 20) u84 84),Z7808,(R u7 Z315 7)⟩,⟨(R u57 Z1254 57),(R (R Z5166 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),(R Z6526 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z7164 u10 10),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4375,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1536 126),(R Z5445 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2348,(R Z6791 u116 116),Z2348,Z2348⟩,⟨Z3359,Z7287,Z3359,Z3359⟩⟩,⟨⟨Z774,Z4643,Z774,Z774⟩,⟨(R u65 Z1703 65),Z5625,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u128 128),Z6920,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3594,Z7534,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5090 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1925,(R Z6031 u10 10),Z1925,Z1925⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7076 u10 10),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4160 u20 20) u84 84),(R Z7828 u116 116),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z5214,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z6618,Z2213,Z2213⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7206,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u79 79),Z4439,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1580,Z5481,Z1580,Z1580⟩,⟨Z2402,(R Z6841 u28 28),Z2402,Z2402⟩,⟨Z3430,Z7377,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4904 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5672 u107 107),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2570,(R Z6961 u28 28),Z2570,Z2570⟩,⟨Z3633,Z7579,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z180,Z3878,(R Z7753 u28 28),Z180⟩,⟨(R u7 Z1148 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z6194 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z7108 u10 10) u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4199,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1385,Z5251,Z1385,Z1385⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z6713 u10 10),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u126 Z3205 126),Z7242,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z684,Z4494,Z684,Z684⟩,⟨(R (R Z1627 u28 28) u30 30),Z5519,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2430,(R Z6872 u116 116),Z2430,Z2430⟩,⟨Z3458,(R Z7444 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z909,Z4958,Z909,Z909⟩,⟨(R Z1816 u107 107),(R (R Z5724 u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2620,(R Z6992 u28 28),Z2620,Z2620⟩,⟨Z3691,(R Z7603 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3755,Z7656,(R u65 Z20 65)⟩,⟨Z969,(R Z5011 u102 102),Z969,Z969⟩,⟨Z1836,(R Z5800 u107 107),Z1836,Z1836⟩,⟨Z2668,Z7026,Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z4086 u107 107),Z7783,Z270⟩,⟨Z1222,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1222,Z1222⟩,⟨(R Z2055 u56 56),Z6434,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),(R Z7145 u10 10),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4340,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R Z5420 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z6761,Z2325,Z2325⟩,⟨Z3322,Z7274,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R Z4596 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨Z2484,(R Z6896 u10 10),Z2484,Z2484⟩,⟨Z3564,Z7503,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7700,(R u1 Z36 1)⟩,⟨Z1088,(R (R Z5060 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z1868 u116 116),Z5852,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7053 u10 10),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4139 u20 20) u84 84),Z7814,(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R (R Z5172 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2141 42),(R Z6550 u28 28),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z3032 57),(R Z7169 u10 10),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4391,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨Z1553,(R (R Z5455 u102 102) u107 107),Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z6802,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,Z7314,Z3380,Z3380⟩⟩,⟨⟨Z798,Z4654,Z798,Z798⟩,⟨(R u42 Z1723 42),Z5633,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 Z2535 121),Z6929,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7539,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5095 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1936,(R Z6062 u28 28),Z1936,Z1936⟩,⟨(R u120 Z2856 120),(R (R Z7080 u10 10) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4164 u20 20) u84 84),(R Z7832 u116 116),(R u7 Z341 7)⟩,⟨Z1369,Z5227,Z1369,Z1369⟩,⟨(R u42 Z2245 42),Z6638,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7211,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z654,Z4450,Z654,Z654⟩,⟨Z1588,Z5489,Z1588,Z1588⟩,⟨Z2408,Z6856,Z2408,Z2408⟩,⟨Z3439,Z7402,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4909 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5678 u107 107),Z1773,Z1773⟩,⟨Z2579,(R Z6969 u116 116),Z2579,Z2579⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3882,(R Z7758 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6246,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),(R Z7123 u10 10),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4221,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5260 u102 102),Z1389,Z1389⟩,⟨(R u12 Z2262 12),(R Z6733 u10 10),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3211,(R Z7252 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z689,(R (R Z4520 u102 102) u107 107),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5533 u102 102) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6878,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3503,(R Z7449 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4970 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,(R Z5731 u102 102),Z1820,Z1820⟩,⟨Z2634,(R Z6996 u28 28),Z2634,Z2634⟩,⟨Z3708,Z7617,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7631,(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z4980 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,(R Z5738 u102 102),Z1825,Z1825⟩,⟨Z2655,Z7005,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4051 u20 20) u84 84),(R Z7763 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z6318,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2943 57),(R (R Z7131 u10 10) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4251,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R Z5279 u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6740 u10 10),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R Z3235 u64 64),Z7260,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z699,(R Z4531 u102 102),Z699,Z699⟩,⟨Z1638,(R Z5554 u107 107),Z1638,Z1638⟩,⟨Z2458,(R Z6885 u10 10),Z2458,Z2458⟩,⟨Z3521,Z7470,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,Z7674,(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z5027 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1848,(R Z5810 u107 107),Z1848,Z1848⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7037 u10 10),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z294,Z4100,Z7797,Z294⟩,⟨Z1235,(R (R (R Z5147 u20 20) u84 84) u102 102),Z1235,Z1235⟩,⟨Z2074,(R Z6486 u116 116),Z2074,Z2074⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7154 u10 10),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R Z1495 u125 125),(R Z5432 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,Z6780,Z2336,Z2336⟩,⟨Z3337,Z7279,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4615 u107 107),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5603 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6905,Z2493,Z2493⟩,⟨Z3572,(R Z7523 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7714,(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),(R (R Z5066 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),Z5998,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,(R Z7062 u10 10),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4147 u20 20) u84 84) u102 102),(R Z7821 u116 116),(R u71 Z328 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R Z5181 u20 20) u84 84),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u58 58),Z6586,(R (R u42 (R Z2162 u10 10) 42) u58 58),(R (R u42 (R Z2162 u10 10) 42) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7192 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,Z4419,Z623,Z623⟩,⟨Z1563,(R Z5462 u102 102),Z1563,Z1563⟩,⟨(R u62 (R u42 Z2367 42) 62),(R Z6816 u116 116),(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3388,Z7342,Z3388,Z3388⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4671,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1741,Z5652,Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6947,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7551,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z7745 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5103 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,(R Z6111 u10 10),Z1949,Z1949⟩,⟨(R u117 Z2862 117),(R Z7090 u10 10),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4182 u20 20) u84 84),Z7837,(R u71 Z362 71)⟩,⟨Z1375,Z5239,Z1375,Z1375⟩,⟨(R u12 Z2251 12),Z6674,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7223,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z677 u10 10) u30 30),(R Z4470 u102 102),(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨(R Z1600 u79 79),Z5508,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2418,(R Z6861 u116 116),Z2418,Z2418⟩,⟨Z3447,(R Z7413 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4915 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5691,Z1791,Z1791⟩,⟨(R Z2586 u58 58),Z6976,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3663,(R Z7594 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7645 u28 28),(R u1 Z12 1)⟩,⟨Z943,Z4996,Z943,Z943⟩,⟨Z1829,(R Z5752 u102 102),Z1829,Z1829⟩,⟨Z2659,Z7016,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,Z7769,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5130 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z6362 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R (R (R Z7135 u10 10) u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4318,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5291,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z6745 u10 10),Z2310,Z2310⟩,⟨Z3257,Z7265,Z3257,Z3257⟩⟩,⟨⟨Z703,(R Z4551 u102 102),Z703,Z703⟩,⟨Z1646,Z5564,Z1646,Z1646⟩,⟨Z2472,(R Z6889 u10 10),Z2472,Z2472⟩,⟨Z3533,Z7483,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7690 u28 28),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z5037,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1855,Z5826,Z1855,Z1855⟩,⟨(R u117 Z2757 117),(R (R Z7043 u10 10) u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4124 u20 20) u84 84),Z7802,(R Z298 u102 102)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z7158 u10 10),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4370,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1499 u125 125),Z5438,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z6786,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,Z7283,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z771 12),Z4623,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1698 65),(R Z5618 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z6913,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3589,(R (R Z7529 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7729,(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5072 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u117 Z1911 117),Z6014,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7073 u10 10),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z334,(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7825 u116 116),Z334⟩,⟨Z1361,(R (R Z5192 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2207,Z6610,Z2207,Z2207⟩,⟨(R Z3069 u107 107),Z7199,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z635,(R Z4427 u102 102),Z635,Z635⟩,⟨Z1574,(R Z5476 u107 107),Z1574,Z1574⟩,⟨(R u126 Z2390 126),(R Z6837 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7367,Z3425,Z3425⟩⟩,⟨⟨Z811,Z4706,Z811,Z811⟩,⟨(R Z1761 u102 102),(R Z5657 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2560,(R Z6957 u116 116),Z2560,Z2560⟩,⟨Z3620,Z7565,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3875,(R Z7750 u28 28),(R u12 Z156 12)⟩,⟨(R u7 Z1143 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R (R Z6131 u10 10) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,(R Z7098 u10 10),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4187 u20 20) u84 84),(R Z7846 u116 116),(R u71 Z366 71)⟩,⟨Z1379,Z5246,Z1379,Z1379⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6694 u116 116),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u62 Z3182 62),Z7234,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z681,Z4486,Z681,Z681⟩,⟨(R Z1605 u79 79),Z5514,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2426,(R Z6867 u116 116),Z2426,Z2426⟩,⟨Z3454,Z7427,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z882 26),(R Z4926 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1813 u107 107),(R (R Z5719 u102 102) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6981,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3677,Z7598,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R Z7649 u28 28),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z5006 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,(R Z5795 u107 107),Z1833,Z1833⟩,⟨(R Z2663 u116 116),Z7021,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z267,Z4075,Z7777,Z267⟩,⟨Z1210,(R (R Z5136 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2041,Z6406,Z2041,Z2041⟩,⟨(R u121 Z2952 121),(R Z7140 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4335 u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1461,Z5302,Z1461,Z1461⟩,⟨Z2320,(R Z6754 u28 28),Z2320,Z2320⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7270 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4592 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),(R Z5589 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2479 u64 64),(R Z6893 u10 10),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3550,Z7498,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R (R Z7695 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z1079,Z5056,Z1079,Z1079⟩,⟨(R Z1865 u116 116),Z5841,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7049 u10 10),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4135 u20 20) u84 84),Z7809,(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R (R Z5167 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z6538 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R (R Z7165 u10 10) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R Z4379 u102 102),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R u126 Z1541 126),Z5447,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2351 62),Z6798,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z7288 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z776 12),Z4646,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,⟨Z3595,Z7535,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7736 u28 28),(R u65 Z69 65)⟩,⟨Z1119,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1119,Z1119⟩,⟨Z1927,Z6038,Z1927,Z1927⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7077 u10 10),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4161 u20 20) u84 84),Z7829,(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5215,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R Z6622 u116 116),Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7207,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u79 79),Z4443,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1581,Z5482,Z1581,Z1581⟩,⟨Z2403,(R Z6843 u28 28),Z2403,Z2403⟩,⟨Z3433,Z7378,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4906 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5673 u107 107),Z1765,Z1765⟩,⟨Z2572,Z6964,Z2572,Z2572⟩,⟨Z3635,Z7581,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3879,(R Z7754 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7114 u10 10),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4206,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,Z5252,Z1386,Z1386⟩,⟨Z2259,Z6727,Z2259,Z2259⟩,⟨(R u126 Z3206 126),Z7243,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z685,Z4506,Z685,Z685⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5521 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6874,Z2435,Z2435⟩,⟨Z3498,(R Z7446 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4959,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5725 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,(R Z6993 u28 28),Z2623,Z2623⟩,⟨Z3694,Z7609,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7667,(R u65 Z21 65)⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨Z1837,(R Z5801 u107 107),Z1837,Z1837⟩,⟨Z2669,Z7033,Z2669,Z2669⟩⟩,⟨⟨Z271,(R Z4087 u107 107),Z7787,Z271⟩,⟨(R u120 Z1223 120),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2061,(R Z6442 u116 116),Z2061,Z2061⟩,⟨(R u121 Z2957 121),(R Z7146 u10 10),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4342,Z493,Z493⟩,⟨(R Z1472 u30 30),Z5423,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2326,(R Z6762 u116 116),Z2326,Z2326⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),(R Z4598 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5599 u102 102) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R Z6897 u10 10),Z2485,Z2485⟩,⟨Z3566,Z7508,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,Z7701,(R u1 Z38 1)⟩,⟨Z1089,(R (R Z5061 u20 20) u84 84),Z1089,Z1089⟩,⟨(R Z1869 u116 116),Z5856,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7055 u10 10),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4140 u20 20) u84 84),(R Z7815 u116 116),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6554 u28 28),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z3033 57),(R (R Z7170 u10 10) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨Z1554,(R Z5456 u102 102),Z1554,Z1554⟩,⟨(R u62 (R u42 Z2360 42) 62),(R Z6804 u116 116),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩,⟨⟨Z799,Z4665,Z799,Z799⟩,⟨Z1724,Z5636,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6931,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3611,Z7541,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R Z7741 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5096 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R u120 Z2857 120),(R Z7083 u10 10),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4167 u20 20) u84 84),Z7833,(R u7 Z342 7)⟩,⟨Z1370,Z5233,Z1370,Z1370⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6646 u116 116),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7212,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z661,Z4452,Z661,Z661⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨Z2409,Z6857,Z2409,Z2409⟩,⟨Z3441,Z7403,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5681,Z1787,Z1787⟩,⟨(R Z2581 u58 58),Z6970,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3883,(R Z7759 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z6270,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7124 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5261 u102 102),Z1390,Z1390⟩,⟨Z2285,(R Z6734 u10 10),Z2285,Z2285⟩,⟨Z3231,(R Z7253 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z690,(R Z4523 u102 102),Z690,Z690⟩,⟨Z1633,(R Z5534 u102 102),Z1633,Z1633⟩,⟨(R Z2451 u79 79),(R Z6879 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3505,Z7454,Z3505,Z3505⟩⟩,⟨⟨(R Z915 u90 90),Z4971,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,(R Z5732 u102 102),Z1821,Z1821⟩,⟨Z2635,(R Z6997 u28 28),Z2635,Z2635⟩,⟨Z3710,Z7623,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7636,(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z4985,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1826,(R Z5741 u102 102),Z1826,Z1826⟩,⟨Z2656,Z7006,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4052 u20 20) u84 84),(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5126 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6326,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2944 57),(R (R Z7132 u10 10) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4314,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5283 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6741 u10 10),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3254,Z7261,Z3254,Z3254⟩⟩,⟨⟨Z700,(R Z4532 u102 102),Z700,Z700⟩,⟨Z1640,(R Z5557 u107 107),Z1640,Z1640⟩,⟨Z2459,(R Z6886 u10 10),Z2459,Z2459⟩,⟨Z3524,(R Z7472 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z7678,(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5030,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1849,(R Z5816 u107 107),Z1849,Z1849⟩,⟨(R Z2690 u20 20),(R Z7038 u10 10),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R Z295 u102 102),Z4115,Z7798,(R Z295 u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2075 120),Z6498,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7155 u10 10),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4362,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1496 u125 125),(R Z5434 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,(R Z6783 u28 28),Z2339,Z2339⟩,⟨Z3339,Z7280,Z3339,Z3339⟩⟩,⟨⟨Z761,(R Z4618 u107 107),Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z5606 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6908,Z2495,Z2495⟩,⟨Z3574,(R Z7524 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7717,(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5067 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1895 u53 53),Z6002,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2842,(R Z7068 u10 10),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4148 u20 20) u84 84) u102 102),Z7822,(R u71 Z329 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5182 u20 20) u84 84),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6590,Z2194,Z2194⟩,⟨(R u121 Z3055 121),Z7193,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z625,Z4420,Z625,Z625⟩,⟨Z1566,(R Z5463 u102 102),Z1566,Z1566⟩,⟨(R u62 Z2368 62),Z6817,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,Z7346,Z3390,Z3390⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4687,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1754,(R (R Z5654 u102 102) u107 107),Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6950,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7553,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1950,(R Z6114 u10 10),Z1950,Z1950⟩,⟨(R u117 Z2863 117),(R Z7091 u10 10),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4183 u20 20) u84 84),Z7839,(R u71 Z363 71)⟩,⟨Z1376,Z5240,Z1376,Z1376⟩,⟨(R u12 Z2252 12),(R Z6682 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7231,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),(R Z4472 u102 102),(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨(R Z1602 u79 79),(R Z5510 u102 102),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2420,Z6864,Z2420,Z2420⟩,⟨Z3449,Z7416,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4916 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5696,Z1794,Z1794⟩,⟨(R (R Z2607 u116 116) u118 118),Z6978,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3670,(R (R Z7595 u28 28) u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R Z7646 u28 28),(R u1 Z13 1)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨Z1830,(R Z5790 u107 107),Z1830,Z1830⟩,⟨(R Z2660 u116 116),Z7018,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4067,Z7771,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5131 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),Z6366,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7136 u10 10) u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z436,Z4319,Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5296,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2316,(R (R Z6746 u10 10) u116 116),Z2316,Z2316⟩,⟨(R (R Z3258 u125 125) u128 128),Z7266,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z704,(R Z4552 u102 102),Z704,Z704⟩,⟨Z1649,Z5571,Z1649,Z1649⟩,⟨(R Z2475 u64 64),(R Z6890 u10 10),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R Z7484 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7691 u28 28),(R u65 Z30 65)⟩,⟨Z1070,Z5040,Z1070,Z1070⟩,⟨Z1857,Z5827,Z1857,Z1857⟩,⟨(R u117 Z2758 117),(R Z7044 u10 10),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4130 u20 20) u84 84),Z7803,(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6518,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3020 57),(R Z7159 u10 10),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4371,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1530 126),Z5442,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2346 u125 125),Z6789,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,(R Z7285 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z772,Z4627,Z772,Z772⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),Z6916,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3591,Z7531,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7733 u28 28),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5088 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R Z6022 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2850 u56 56),(R Z7074 u10 10),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4158 u20 20) u84 84),Z7826,(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),Z5208,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2210,Z6614,Z2210,Z2210⟩,⟨Z3071,(R Z7200 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z644,(R Z4434 u107 107),Z644,Z644⟩,⟨Z1578,(R Z5479 u107 107),Z1578,Z1578⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6839 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3427,Z7372,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5658 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2566,Z6958,Z2566,Z2566⟩,⟨Z3621,(R Z7568 u28 28),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3876,(R Z7751 u28 28),(R u12 Z159 12)⟩,⟨(R u7 Z1145 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z6150 u10 10),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2914 120),(R Z7103 u10 10),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4188 u20 20) u84 84),(R Z7851 u116 116),(R u71 Z367 71)⟩,⟨Z1381,(R Z5247 u102 102),Z1381,Z1381⟩,⟨(R u42 Z2256 42),Z6698,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u62 Z3191 62),Z7239,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z682,Z4490,Z682,Z682⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨Z2427,Z6868,Z2427,Z2427⟩,⟨Z3455,Z7437,Z3455,Z3455⟩⟩,⟨⟨(R u26 Z884 26),Z4935,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1814,(R (R Z5720 u102 102) u107 107),Z1814,Z1814⟩,⟨Z2613,Z6983,Z2613,Z2613⟩,⟨Z3689,Z7601,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R (R Z7650 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5007 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1834,(R Z5796 u107 107),Z1834,Z1834⟩,⟨(R Z2664 u116 116),Z7023,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z268,(R Z4079 u102 102),(R Z7780 u116 116),Z268⟩,⟨(R u120 Z1212 120),(R (R Z5137 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2052,(R Z6410 u28 28),Z2052,Z2052⟩,⟨(R u121 Z2953 121),(R Z7141 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4336 u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1469 u30 30),Z5312,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,Z6757,Z2321,Z2321⟩,⟨Z3318,Z7272,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z4594 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1657 u128 128),Z5592,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2480 u64 64),(R Z6894 u10 10),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3551,Z7501,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7697,(R u65 Z34 65)⟩,⟨Z1080,(R (R Z5058 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1866,Z5842,Z1866,Z1866⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7050 u10 10),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4136 u20 20) u84 84),(R Z7810 u116 116),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5170 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z6542 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),(R Z7167 u10 10),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R Z4386 u107 107),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u126 Z1542 126),Z5448,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6799,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3373,Z7289,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z777 12),Z4647,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1712,Z5627,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7536,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7737 u28 28),(R u65 Z70 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1928,Z6043,Z1928,Z1928⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7078 u10 10),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4162 u20 20) u84 84),(R Z7830 u116 116),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),Z5220,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u42 Z2243 42),Z6630,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7208,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4447,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1583,Z5486,Z1583,Z1583⟩,⟨Z2404,(R Z6844 u28 28),Z2404,Z2404⟩,⟨Z3434,Z7388,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4907 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R Z5674 u107 107),Z1767,Z1767⟩,⟨Z2573,Z6965,Z2573,Z2573⟩,⟨Z3642,Z7584,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3880,(R Z7755 u28 28),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R (R Z5115 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6214,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z7118 u10 10) u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z386,(R Z4218 u107 107),Z386,Z386⟩,⟨Z1387,Z5256,Z1387,Z1387⟩,⟨(R u12 Z2260 12),(R Z6729 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3209 126),Z7244,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z686,Z4510,Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5523 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6875,Z2441,Z2441⟩,⟨Z3500,(R Z7447 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4960,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R Z5726 u102 102),Z1818,Z1818⟩,⟨Z2629,(R Z6994 u28 28),Z2629,Z2629⟩,⟨Z3696,Z7613,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,Z7668,(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),(R Z5022 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1838,(R Z5805 u107 107),Z1838,Z1838⟩,⟨Z2674,(R Z7034 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z285,Z4091,(R Z7789 u116 116),Z285⟩,⟨(R u120 Z1224 120),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2062 120),Z6450,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2961 121),(R Z7147 u10 10),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4343,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1475,Z5424,Z1475,Z1475⟩,⟨Z2330,Z6771,Z2330,Z2330⟩,⟨Z3326,(R Z7276 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4599 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5600 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R Z6898 u10 10),Z2487,Z2487⟩,⟨Z3568,Z7513,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7703 u116 116),(R u1 Z39 1)⟩,⟨Z1092,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1092,Z1092⟩,⟨(R Z1870 u116 116),Z5868,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u62 Z2789 62),(R Z7056 u10 10),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4142 u20 20) u84 84),Z7818,(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),(R (R Z5176 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u58 58),(R (R Z6562 u28 28) u116 116),(R (R u42 (R Z2159 u10 10) 42) u58 58),(R (R u42 (R Z2159 u10 10) 42) u58 58)⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨Z1557,(R Z5457 u102 102),Z1557,Z1557⟩,⟨(R u62 Z2362 62),(R Z6808 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z800,Z4666,Z800,Z800⟩,⟨(R u42 Z1726 42),Z5637,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3612,Z7547,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R Z7742 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5097 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1940,Z6074,Z1940,Z1940⟩,⟨(R u120 Z2858 120),(R Z7084 u10 10),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4168 u20 20) u84 84),Z7834,(R u7 Z343 7)⟩,⟨Z1372,Z5234,Z1372,Z1372⟩,⟨Z2247,Z6650,Z2247,Z2247⟩,⟨(R Z3120 u128 128),(R Z7217 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z674 u10 10),Z4462,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1592,Z5493,Z1592,Z1592⟩,⟨Z2411,Z6858,Z2411,Z2411⟩,⟨Z3443,Z7407,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5685,Z1788,Z1788⟩,⟨(R Z2582 u58 58),(R Z6972 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3885,(R Z7760 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z6306,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R (R Z7128 u10 10) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4232,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5266 u102 102),Z1391,Z1391⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6735 u10 10),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R Z3232 u64 64),(R Z7254 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z691,(R Z4524 u102 102),Z691,Z691⟩,⟨Z1634,(R Z5535 u102 102),Z1634,Z1634⟩,⟨(R (R Z2452 u79 79) u107 107),(R Z6881 u116 116),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4977,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,(R Z5733 u102 102),Z1822,Z1822⟩,⟨Z2637,(R (R Z6999 u28 28) u116 116),Z2637,Z2637⟩,⟨Z3712,Z7624,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7639,(R u1 Z7 1)⟩,⟨(R Z941 u20 20),Z4989,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1827,(R Z5742 u102 102),Z1827,Z1827⟩,⟨Z2657,(R Z7007 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4055,(R Z7765 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z6338,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R (R Z7133 u10 10) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4315,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5286,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6743 u10 10),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3255,Z7262,Z3255,Z3255⟩⟩,⟨⟨Z701,(R Z4534 u102 102),Z701,Z701⟩,⟨Z1643,(R Z5558 u107 107),Z1643,Z1643⟩,⟨Z2461,(R Z6887 u10 10),Z2461,Z2461⟩,⟨Z3530,Z7473,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7684,(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5034,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1851,Z5817,Z1851,Z1851⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7039 u10 10),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4119,Z7800,(R Z296 u102 102)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u120 Z2076 120),Z6502,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7156 u10 10) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4367,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1497 u125 125),Z5435,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2342 u125 125),Z6784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,(R Z7281 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z768,(R Z4619 u107 107),Z768,Z768⟩,⟨(R u65 Z1694 65),(R Z5607 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6910,Z2498,Z2498⟩,⟨Z3575,(R Z7526 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,Z7719,(R u65 Z63 65)⟩,⟨Z1103,(R (R Z5068 u20 20) u84 84),Z1103,Z1103⟩,⟨(R Z1897 u53 53),Z6010,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z7070 u10 10),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7823,(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5185 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2196,(R Z6594 u116 116),Z2196,Z2196⟩,⟨(R u121 Z3057 121),Z7195,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z631,Z4422,Z631,Z631⟩,⟨Z1569,(R Z5473 u107 107),Z1569,Z1569⟩,⟨(R u126 Z2377 126),(R Z6827 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,Z7349,Z3422,Z3422⟩⟩,⟨⟨(R Z808 u79 79),Z4691,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5655 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6953,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3618,Z7560,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R Z7748 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z6126 u10 10),Z1977,Z1977⟩,⟨(R u117 Z2865 117),(R Z7094 u10 10),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4184 u20 20) u84 84),(R Z7844 u116 116),(R u71 Z364 71)⟩,⟨Z1377,Z5241,Z1377,Z1377⟩,⟨(R u42 Z2253 42),Z6686,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7232,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z679,(R Z4478 u107 107),Z679,Z679⟩,⟨(R Z1603 u79 79),(R Z5512 u107 107),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2423,Z6865,Z2423,Z2423⟩,⟨Z3451,Z7419,Z3451,Z3451⟩⟩,⟨⟨Z864,(R (R Z4919 u20 20) u84 84),Z864,Z864⟩,⟨Z1797,(R (R Z5717 u102 102) u107 107),Z1797,Z1797⟩,⟨(R (R Z2608 u116 116) u118 118),Z6979,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3672,(R Z7596 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R Z7647 u28 28),(R u1 Z14 1)⟩,⟨Z961,(R Z5004 u102 102),Z961,Z961⟩,⟨Z1831,(R Z5791 u107 107),Z1831,Z1831⟩,⟨(R Z2661 u116 116),Z7019,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4071,(R Z7774 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5132 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z6378,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),(R Z7137 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4322,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5297,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z6749,Z2318,Z2318⟩,⟨(R (R Z3259 u125 125) u128 128),Z7267,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4590 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),Z5586,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2477 u64 64),(R (R Z6891 u10 10) u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7692 u28 28),(R u65 Z31 65)⟩,⟨Z1076,Z5042,Z1076,Z1076⟩,⟨Z1859,Z5837,Z1859,Z1859⟩,⟨(R u117 Z2761 117),(R Z7045 u10 10),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4131 u20 20) u84 84),(R Z7806 u116 116),(R u7 Z306 7)⟩,⟨(R u57 Z1253 57),(R (R Z5165 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6522,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z3021 57),(R Z7163 u10 10),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4374,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1535 126),(R Z5443 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),Z6790,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7286,Z3357,Z3357⟩⟩,⟨⟨Z773,Z4628,Z773,Z773⟩,⟨(R u65 Z1701 65),(R Z5623 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z6919,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3593,Z7532,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7734 u28 28),(R u65 Z67 65)⟩,⟨Z1113,(R (R Z5089 u20 20) u84 84),Z1113,Z1113⟩,⟨(R Z1919 u102 102),(R Z6030 u10 10),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2851 u53 53),(R Z7075 u10 10),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4159 u20 20) u84 84),Z7827,(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z5211 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,Z6615,Z2212,Z2212⟩,⟨(R (R Z3092 u58 58) u64 64),Z7201,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4435 u107 107),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1579,(R Z5480 u107 107),Z1579,Z1579⟩,⟨Z2401,(R Z6840 u28 28),Z2401,Z2401⟩,⟨Z3428,(R Z7375 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),Z4731,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5661 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2567,Z6959,Z2567,Z2567⟩,⟨Z3632,(R Z7578 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3877,(R (R Z7752 u28 28) u116 116),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z6154 u10 10),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7104 u10 10),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4195,(R Z7852 u116 116),(R u71 Z368 71)⟩,⟨Z1384,(R Z5249 u107 107),Z1384,Z1384⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6702 u116 116),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7241,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z683,Z4492,Z683,Z683⟩,⟨Z1614,Z5516,Z1614,Z1614⟩,⟨Z2429,Z6869,Z2429,Z2429⟩,⟨Z3456,Z7440,Z3456,Z3456⟩⟩,⟨⟨Z897,(R Z4955 u102 102),Z897,Z897⟩,⟨(R Z1815 u107 107),(R (R Z5723 u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2619,Z6988,Z2619,Z2619⟩,⟨Z3690,Z7602,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z7653,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5010 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1835,(R Z5797 u107 107),Z1835,Z1835⟩,⟨Z2665,(R Z7025 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z269,(R Z4080 u102 102),Z7781,Z269⟩,⟨(R u120 Z1217 120),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2053 u56 56),Z6418,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2955 121),(R (R Z7143 u10 10) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4339,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),Z5418,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,Z6760,Z2323,Z2323⟩,⟨Z3321,Z7273,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u128 128),Z5593,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2481,(R Z6895 u10 10),Z2481,Z2481⟩,⟨Z3563,(R Z7502 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z7698,Z35⟩,⟨Z1082,(R (R Z5059 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z1867 u116 116),Z5846,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7051 u10 10) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4138 u20 20) u84 84),(R Z7813 u116 116),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5171 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6546 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z3031 57),(R (R Z7168 u10 10) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4387 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u126 Z1546 126),Z5452,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2356 62),Z6801,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩,⟨⟨Z778,Z4651,Z778,Z778⟩,⟨(R u42 Z1714 42),Z5630,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u57 Z2516 57),Z6926,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,(R Z7537 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7738 u28 28),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),(R (R Z5094 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7079 u10 10),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4163 u20 20) u84 84),Z7831,(R u7 Z340 7)⟩,⟨Z1368,(R Z5224 u102 102),Z1368,Z1368⟩,⟨(R u42 Z2244 42),Z6634,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3107,Z7209,Z3107,Z3107⟩⟩,⟨⟨Z652,Z4448,Z652,Z652⟩,⟨Z1586,Z5488,Z1586,Z1586⟩,⟨Z2407,Z6853,Z2407,Z2407⟩,⟨Z3437,(R Z7390 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4908 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R Z5675 u107 107),Z1768,Z1768⟩,⟨Z2576,Z6968,Z2576,Z2576⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R (R Z7757 u28 28) u116 116),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z6226 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7119 u10 10),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,(R Z4219 u107 107),Z387,Z387⟩,⟨Z1388,(R (R Z5259 u102 102) u107 107),Z1388,Z1388⟩,⟨(R u12 Z2261 12),(R Z6731 u10 10),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7248 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z687,(R (R Z4519 u102 102) u107 107),Z687,Z687⟩,⟨(R (R Z1630 u30 30) u64 64),Z5526,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6876 u116 116),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3501,(R Z7448 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z913 u84 84),(R Z4968 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,(R Z5730 u102 102),Z1819,Z1819⟩,⟨Z2632,(R Z6995 u28 28),Z2632,Z2632⟩,⟨Z3707,Z7615,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7669,(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),(R Z5023 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1845,(R Z5806 u107 107),Z1845,Z1845⟩,⟨Z2680,Z7035,Z2680,Z2680⟩⟩,⟨⟨Z287,Z4095,(R Z7792 u116 116),Z287⟩,⟨(R u120 Z1228 120),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2064 120),Z6462,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2962 121),(R Z7148 u10 10),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4344,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1485,Z5425,Z1485,Z1485⟩,⟨Z2332,Z6774,Z2332,Z2332⟩,⟨Z3328,Z7277,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z4602 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5601 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R (R Z6899 u10 10) u116 116),Z2489,Z2489⟩,⟨Z3569,Z7518,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7708,(R u1 Z41 1)⟩,⟨Z1095,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1095,Z1095⟩,⟨Z1871,(R Z5958 u10 10),Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R (R Z7058 u10 10) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4144 u20 20) u84 84),Z7819,(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5177 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),Z6570,(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,⟨(R u121 Z3045 121),Z7185,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z620,Z4414,Z620,Z620⟩,⟨Z1560,(R Z5458 u102 102),Z1560,Z1560⟩,⟨(R u62 Z2364 62),Z6811,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z7336,Z3385,Z3385⟩⟩,⟨⟨Z804,Z4667,Z804,Z804⟩,⟨(R u42 Z1729 42),Z5642,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2542 121),Z6942,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7548,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R Z7743 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z5101 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1945,(R Z6102 u10 10),Z1945,Z1945⟩,⟨(R u120 Z2859 120),(R (R Z7085 u10 10) u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4170 u20 20) u84 84),(R Z7835 u116 116),(R u7 Z344 7)⟩,⟨Z1373,(R Z5236 u102 102),Z1373,Z1373⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,⟨(R Z3121 u116 116),Z7218,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4463,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨Z1594,Z5498,Z1594,Z1594⟩,⟨Z2413,Z6859,Z2413,Z2413⟩,⟨Z3445,Z7408,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4913 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5687,Z1789,Z1789⟩,⟨(R Z2584 u58 58),Z6973,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3886,(R (R Z7761 u28 28) u116 116),Z194⟩,⟨(R u71 Z1169 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),(R Z6310 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R (R Z7129 u10 10) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5267 u102 102),Z1392,Z1392⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6738 u10 10) u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3233 u64 64),(R (R Z7255 u28 28) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z692,(R Z4527 u102 102),Z692,Z692⟩,⟨Z1635,(R Z5540 u102 102),Z1635,Z1635⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6883 u116 116),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3517,(R Z7466 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z917,Z4978,Z917,Z917⟩,⟨Z1823,(R Z5736 u102 102),Z1823,Z1823⟩,⟨Z2651,Z7001,Z2651,Z2651⟩,⟨Z3713,Z7627,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33516 ok33516)
