import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s39868 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3440993) (lf 7969786161343779700768) (lf 286727)) (node (lf 15503515811) (lf 1144040758518464614) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 9371972904725949218860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1044949470611832912) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980775231620) (lf 1105944) (lf 1044943977549987910) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 14227767320) (lf 11879702695) (lf 11879702695)) (node (lf 114912656949392) (lf 112162668904506) (lf 114912656949392) (lf 114912656949392)) (node (lf 1108019663920054450) (lf 104464611000356) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777031044682629126) (lf 1144008871808172043) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 7822338307344378200092) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 9371900864724097204300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388959) (lf 127558247841886) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805829783) (lf 981890277923356683) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 1026937269984591912) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859779) (lf 16443015204) (lf 1859779) (lf 1859779)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3342703) (lf 8191291205416773091360) (lf 1335443)) (node (lf 11745468587) (lf 10469212184) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1026926274868150324) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723248810) (lf 82473304375316) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 8560226107782356140102) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 17046683672) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 126456320278586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 118758396592166) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897477251082) (lf 119852807651339) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 125354795368476) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 14227783764) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 8781343810401557757964) (lf 3326211) (lf 3326211))) (node (node (lf 2214797329) (lf 1144024265575612488) (lf 2214797329) (lf 2214797329)) (node (lf 1017928978064261315) (lf 837764092583641132) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9003074085041039229092) (lf 720652914045222924) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244351) (lf 7010456384819777716246) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3391869) (lf 999900283352629284) (lf 319495)) (node (lf 59926403915789) (lf 11543085080) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049612) (lf 1035944469373550644) (lf 129756131049612) (lf 129756131049612)) (node (lf 69826438291503) (lf 12349259798) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 105562176487464) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 7527046286976412385308) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 12885606464) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956185305) (lf 118759067680816) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888236557) (lf 864793392365174842) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 105557411659816) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 14630469718) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 7453250294686092181516) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 1117009264881107028) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 9371783753541599313964) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 1103496267847827476) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 6272631660065350516762) (lf 3293511) (lf 3293511)))) (node (node (node (lf 80999653353768227677749252) (lf 9060024344) (lf 936849888971980842) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1035933474257109016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 1144039658134208564) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 127553684439066) (lf 1007699) (lf 1007699))) (node (node (lf 46732801155093) (lf 139646432772107) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259543) (lf 1144000075715215388) (lf 12819259543) (lf 12819259543)) (node (lf 48933972287513) (lf 13422477384) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105589) (lf 13959299140) (lf 2105589) (lf 2105589))) (node (node (lf 720662262378037388) (lf 12482723851) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 1026922976333217832) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585318752055656528) (lf 126459138850916) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3522845) (lf 8781541968785162420236) (lf 3522845) (lf 3522845))) (node (node (lf 29139809902597) (lf 14630871130) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852101) (lf 954857684774584364) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 1103486373316771876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7969903251635556663322) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 891813892027105312) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 17046757502) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 9372062976718496792620) (lf 13893214411) (lf 13893214411)) (node (lf 136355080093896) (lf 81373255860236) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302673) (lf 139647037456408) (lf 999913478834339920) (lf 1302673)) (node (lf 12819226795) (lf 125351037157400) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 9150539925943575281722) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 114360215797796) (lf 958517) (lf 958517))) (node (node (lf 48929945346069) (lf 105562176487476) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399583387) (lf 9371864809538799108124) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 1144026463994560588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061708849987774) (lf 7969660049559096819724) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12819095707) (lf 1035933476472012864) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 125351037157416) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930430971973) (lf 1507445) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 7969714097152671875092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3539315) (lf 8560289137286418513952) (lf 1089541)) (node (lf 12550791339) (lf 3489988632) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162629) (lf 954873077803057204) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 1026906483658555399) (lf 8191327260602071187536) (lf 3288604689)) (node (lf 97318457409680) (lf 864776894657396764) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400518164) (lf 7527172407557188288576) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023655) (lf 96768432144426) (lf 2023655) (lf 2023655))) (node (node (lf 102814874558611) (lf 126453166161972) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 94561490010152) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 119860995244116) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7674566187574735667212) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910173) (lf 1026932871938015243) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 94563771777068) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 765688910721662988) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 828759098526138390) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3506557) (lf 8560199067492894195748) (lf 1630343)) (node (lf 11068532859376786243596) (lf 116553870114840) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 119852807929908) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 122055857782806) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 116557292929064) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 8412490002516081475612) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 125357211287616) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 13289062470) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164982626875817996) (lf 954865381221548043) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200686117023) (lf 5771788328) (lf 140200686117023) (lf 140200686117023)) (node (lf 139652943790286) (lf 1144039658134208598) (lf 139652943790286) (lf 139652943790286)) (node (lf 3408153) (lf 8781415867995595816972) (lf 3408153) (lf 3408153))) (node (node (lf 12013838499) (lf 125351037157383) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 864785692227010604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608413863) (lf 1103509461987557396) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 6494019610548032061466) (lf 3244363) (lf 3244363)))) (node (node (node (lf 95117487743109) (lf 102263641554968) (lf 855785096081817648) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 954873077803057176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 17046683700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 96767761055776) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 837764092583575563) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577454231) (lf 8412553052910864777244) (lf 16577454231) (lf 16577454231)) (node (lf 8120901657) (lf 9371927884122838220872) (lf 8120901657) (lf 8120901657)) (node (lf 2007229) (lf 114362497499206) (lf 2007229) (lf 2007229))) (node (node (lf 846764701413179532) (lf 1144016568994218042) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421857) (lf 1026926274868150312) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585318751787155488) (lf 136354877866086) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3408169) (lf 8560262104693537964044) (lf 3408169) (lf 3408169))) (node (node (lf 125905692565637) (lf 15301640199) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098593321028) (lf 9150539918246993887276) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 57731273498665) (lf 1103509463061299236) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424599) (lf 8560262112390119358490) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1044936279357980704) (lf 1335429)) (node (lf 1333122667058085924) (lf 774704900767711256) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 13893198019) (lf 102260353220660) (lf 13893198019) (lf 13893198019)) (node (lf 16040960171) (lf 91268860657676) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433739) (lf 85765396856843) (lf 1044957171689521246) (lf 1433739)) (node (lf 16040583343) (lf 14630469656) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1116994970223034426) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 93469628776486) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454868) (lf 109960491499572) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855787295844221098) (lf 116558702215196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 125358016593996) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067201) (lf 6272586616372495335436) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966841503) (lf 1116998269764829248) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 14630469672) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 16443293766) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 936849887495585812) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 26941055131685) (lf 327704) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 112155958018100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941733) (lf 118757188632596) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 1144000076319801372) (lf 8560289168072744091736) (lf 11879456909)) (node (lf 1466419) (lf 1026906483658653724) (lf 1466419) (lf 1466419)) (node (lf 134154714497172) (lf 109964048269376) (lf 134154714497172) (lf 134154714497172)) (node (lf 1693419988264583256) (lf 111062083518506) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073868947) (lf 1138740) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956063) (lf 954857684640038952) (lf 69823350956063) (lf 69823350956063)) (node (lf 6376087639) (lf 9150611997831264501844) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 6272640659568023879692) (lf 3326221) (lf 3326221))) (node (node (lf 105563922088092) (lf 1144026463994478603) (lf 105563922088092) (lf 105563922088092)) (node (lf 97926090784102505085681668) (lf 1144008871808237612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365639) (lf 1103466581033435156) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 8560262110191096102934) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 3408255) (lf 8560262117887677497380) (lf 352267)) (node (lf 130303739125901) (lf 136347495333912) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 136347495612468) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 91269800181786) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 119852807553035) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 900805692213329948) (lf 12416606359) (lf 12416606359)) (node (lf 5973401625) (lf 9372062987713613070400) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 14899675230) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88521223397517) (lf 102263910219834) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866543) (lf 426024) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943691934) (lf 17046683734) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195163) (lf 8560081960708442816524) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 704523) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 900814489246040108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 936836691275677728) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 8781415875692177211418) (lf 3178833) (lf 3178833)))) (node (node (node (lf 95118293049477) (lf 105562444922904) (lf 8560289146082511536176) (lf 95118293049477)) (node (lf 7449485359) (lf 1117002666804314136) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 8412580091001303466042) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 114359947362336) (lf 2007251) (lf 2007251))) (node (node (lf 116558702747794) (lf 94563771711499) (lf 116558702747794) (lf 116558702747794)) (node (lf 1107986675349635222) (lf 7527136358968959959068) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354006204616) (lf 126457259802696) (lf 136354006204616) (lf 136354006204616)) (node (lf 69826438225983) (lf 114362765934666) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 918839882200645643) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 13422362664) (lf 106115691323553) (lf 106115691323553)) (node (lf 13060754226330580041762) (lf 134704670924888) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3260715) (lf 7305586274501646270484) (lf 3260715) (lf 3260715))) (node (node (lf 125355399856260) (lf 1117018061242564708) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668971721) (lf 11543429164) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738633) (lf 101166881923120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 7969732118148251156512) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 972865486348386336) (lf 1335431)) (node (lf 10994466657705893576714) (lf 954848888546885656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 1144016568389681204) (lf 1679437) (lf 1679437)) (node (lf 16040878251) (lf 104463000387596) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695879) (lf 864776894657298443) (lf 972891874627551300) (lf 1695879)) (node (lf 35737416605737) (lf 1117018059967332376) (lf 35737416605737) (lf 35737416605737)) (node (lf 981901281160872082) (lf 9150566947541339553850) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 11140628518) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 116557561364532) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1144000075715493916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 136353133035596) (lf 120410617757850) (lf 120410617757850)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 109960223178824) (lf 2214830105) (lf 2214830105)) (node (lf 14161600707) (lf 15435874344) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304034852) (lf 16443490398) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440955) (lf 7969903248337021779988) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 8191147092427720228900) (lf 11074183301)) (node (lf 59926403964965) (lf 900814488306286616) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1117004865827602484) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 87970996813846) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 9060122664) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 774704901304713244) (lf 3959840803) (lf 3959840803)) (node (lf 47834326425623) (lf 954868679890862144) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956299961) (lf 11811717168) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043618171440365453450) (lf 139646432870411) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 11543085096) (lf 12953575611) (lf 12953575611)) (node (lf 6376054863) (lf 136353669906516) (lf 6376054863) (lf 6376054863)) (node (lf 3260687) (lf 8781397853597086302220) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 1026937272333533268) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 8043618180232095678508) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 7305631313796454940698) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1400971) (lf 85770966892555) (lf 8560289140584953397286) (lf 1400971)) (node (lf 130304007577741) (lf 918839882200645656) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 1117012562409111604) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 108861986488346) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 327691) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416508055) (lf 981870486713958428) (lf 12416508055) (lf 12416508055)) (node (lf 5973385289) (lf 8412670170690432434248) (lf 5973385289) (lf 5973385289)) (node (lf 1007725) (lf 114361960628286) (lf 1007725) (lf 1007725))) (node (node (lf 88521223348365) (lf 1035930177937129530) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751483038) (lf 900822184887795752) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6376071201) (lf 126458467762266) (lf 6376071201) (lf 6376071201)) (node (lf 3375389) (lf 999900281742016524) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1026940568519524363) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8043699245025388494892) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1103475378200330276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 909828290133966874) (lf 3375445) (lf 3375445)))) (node (node (node (lf 6346382602072256233604) (lf 9060401176) (lf 111063023042628) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 13690830872) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 109963645616186) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 91270471270436) (lf 2023603) (lf 2023603))) (node (node (lf 47830433718291) (lf 11543085063) (lf 47830433718291) (lf 47830433718291)) (node (lf 16644571321) (lf 8486367050803601473564) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 8043735291414593568844) (lf 136354006204616) (lf 136354006204616)) (node (lf 14093884496544365527102) (lf 127557308317776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112407) (lf 105562176667712) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 13690830888) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 16442900502) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 7674539170375017906196) (lf 3440941) (lf 3440941))) (node (node (lf 56627600613411) (lf 1144039659006836836) (lf 56627600613411) (lf 56627600613411)) (node (lf 127557845983430) (lf 119858310889516) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835916005) (lf 999903578733396030) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244383) (lf 8560036935707285307424) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 8191147090228696973344) (lf 155659)) (node (lf 15503581351) (lf 16644104312) (lf 15503581351) (lf 15503581351)) (node (lf 12175202411205714526218) (lf 126455380754476) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136355080093924) (lf 1103509466550960216) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81605370723245044590002182) (lf 196619) (lf 936859785516154954) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1117009263874179096) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 8412670162993851039802) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 11006410788) (lf 991349) (lf 991349))) (node (node (lf 10671546515) (lf 102263641554996) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 8412634117704157593628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 981896874993303628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773386943) (lf 130856782774366) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819112095) (lf 1026926277217255488) (lf 12819112095) (lf 12819112095)) (node (lf 7121298999747529801888) (lf 14227767336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859747) (lf 16443031590) (lf 1859747) (lf 1859747)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3482023) (lf 8560226086891635212320) (lf 1597587)) (node (lf 102815948431523) (lf 1116978477548142616) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710789) (lf 12885426228) (lf 59928551710789) (lf 59928551710789)) (node (lf 130857723052202) (lf 84672327663636) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 85770967367708) (lf 8560262136579375169606) (lf 2214731789)) (node (lf 106114751766673) (lf 1144050653250650136) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 136351925076026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040055) (lf 122056931524646) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 125351036878859) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 9371972895929856196636) (lf 12953559197) (lf 12953559197)) (node (lf 761941) (lf 1117009263874195540) (lf 761941) (lf 761941)) (node (lf 3449251) (lf 6272613637970259607564) (lf 3449251) (lf 3449251))) (node (node (lf 4362346521) (lf 954875276826345483) (lf 4362346521) (lf 4362346521)) (node (lf 46734412128323) (lf 864785690750517292) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099005867797004452) (lf 720652914447876108) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277119) (lf 7010483406417541988374) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3416479) (lf 1044936279626416164) (lf 581639)) (node (lf 11068262641749675245580) (lf 1116987273641295896) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129756332400780) (lf 14227767348) (lf 129756332400780) (lf 129756332400780)) (node (lf 1648378493358686254) (lf 108861718052886) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10134659219) (lf 105557411561483) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7822194192156302082076) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1116998268757917760) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 127555160834096) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 900822189115768890) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 109955995041832) (lf 12953575583) (lf 12953575583)) (node (lf 105785658223678075989245982) (lf 1117012562409111638) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 7969759128750899150860) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 1144030862645379156) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 7379562415175108132908) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 1103500665894404116) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408201) (lf 7453223280784909303834) (lf 3408201) (lf 3408201)))) (node (node (node (lf 81000833945388945089052676) (lf 2684551179) (lf 999900283755282474) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 12885426200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 15435874356) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 130852219371546) (lf 1007667) (lf 1007667))) (node (node (lf 29139004465157) (lf 139647305891880) (lf 29139004465157) (lf 29139004465157)) (node (lf 12013854871) (lf 7527109337371195686940) (lf 12013854871) (lf 12013854871)) (node (lf 66526426865689) (lf 1117002666804428872) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105581) (lf 14496235588) (lf 2105581) (lf 2105581))) (node (node (lf 846764701413228692) (lf 12483387450) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441187619047604256) (lf 12482723880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986931216839938277408) (lf 9371981942711529554020) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 3244321) (lf 8191264172823892541452) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 1144034161180262490) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 8043735273822407524396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 909817292937314340) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 8191264180520473935898) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 909828290536620064) (lf 1106053)) (node (lf 57727649128487) (lf 17046683659) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410282221763) (lf 864793387331960884) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080077512) (lf 84671790792716) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433745) (lf 774704900767711243) (lf 1044949475108126800) (lf 1433745)) (node (lf 16040452267) (lf 704536) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 9371900854828492554298) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 118758262374436) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 105557411659787) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276699) (lf 8043735265026314502172) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 8412697194487219961932) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708313116862) (lf 6272568601973985820684) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966579355) (lf 1035933476740448320) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933327044768) (lf 704552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930430971941) (lf 2007224) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 8191075026037589147668) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 828755800930730020) (lf 1409392645)) (node (lf 12550758563) (lf 105557411561496) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 109956934729780) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 96766955749396) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 1026906483658555403) (lf 8560262142076933308496) (lf 5436088337)) (node (lf 864788446912544912) (lf 918820090991149084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530389) (lf 7822320312737077985344) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 12349423658) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 425991) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 837764092583575592) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820701) (lf 9150566961834990714964) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 7969714092754625363980) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893777) (lf 13690830855) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 981879282806980652) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1103478675124649996) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 7969786155846221561878) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3539325) (lf 8191291207615796346916) (lf 1138699)) (node (lf 97318390292621) (lf 5771788312) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 125351037157428) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 127553416003606) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 116553870016523) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 94568469331996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48934106603545) (lf 126456722931776) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812360888) (lf 13557497930) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164980977407000588) (lf 954865384912748602) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325103) (lf 119852807651368) (lf 12819325103) (lf 12819325103)) (node (lf 122610177917086) (lf 15435874390) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424537) (lf 828759097855049740) (lf 3424537) (lf 3424537))) (node (node (lf 15235063971) (lf 125353386082390) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 8412580083304722071596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 1103512760522489876) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7010528444612839030810) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95118293082253) (lf 102263909990424) (lf 909828291610361904) (lf 95118293082253)) (node (lf 3288719403) (lf 109956934729752) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1144050653250650164) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 12349341728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670547) (lf 918828887084204043) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096216887446) (lf 102265050841116) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426767385) (lf 8486529204579442917448) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941693) (lf 118760544075846) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 1144016568389681163) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 12885426216) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585317652275527712) (lf 139653412798566) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3424553) (lf 8781650055176219508748) (lf 3424553) (lf 3424553))) (node (node (lf 94569074278532) (lf 15301927012) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 9371900847131911159852) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755017) (lf 1044925281758674980) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 6125057710773940551712) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 7674701306558673305632) (lf 1597573)) (node (lf 1333122667527872548) (lf 85765396856856) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14698537163) (lf 981886979388424244) (lf 14698537163) (lf 14698537163)) (node (lf 15906660555) (lf 93467883945996) (lf 15906660555) (lf 15906660555))) (node (node (lf 1695883) (lf 85771235524636) (lf 1071978769453793374) (lf 1695883)) (node (lf 8781505959783715651750) (lf 1144034160575987736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1144016568389910586) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 96768163708966) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261056276323049494) (lf 112155286732811) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 855787295844221082) (lf 9150539909450900865052) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244874) (lf 9150611993433217990732) (lf 122060489244874) (lf 122060489244874)) (node (lf 17249018049) (lf 828747003226963980) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 1116998270033264704) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 15301640232) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 16443375696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 828759099465662500) (lf 4630683653)) (node (lf 26941055131661) (lf 136347495235608) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 981896874993221684) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941709) (lf 122055723565076) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 1144000075715018763) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 10469310492) (lf 3959857203) (lf 3959857203)) (node (lf 134154915848340) (lf 7822338327135587500096) (lf 134154915848340) (lf 134154915848340)) (node (lf 1693419988130267224) (lf 118758665027626) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6862900449933387776138) (lf 136348502523956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705567) (lf 94563771711528) (lf 69823216705567) (lf 69823216705567)) (node (lf 6376087631) (lf 9371972926716181774420) (lf 6376087631) (lf 6376087631)) (node (lf 3162383) (lf 7305658327697637818380) (lf 3162383) (lf 3162383))) (node (node (lf 864779649745649808) (lf 116557292945492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926681079912863791333380) (lf 7527109346167288709164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365607) (lf 693635714730115092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3441023) (lf 8560289139485441769508) (lf 614411)) (node (lf 103915728511141) (lf 139646432870424) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 139646433148980) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 93468823470106) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 125353654517800) (lf 14161240211) (lf 14161240211)) (node (lf 12819308711) (lf 918820090991247388) (lf 12819308711) (lf 12819308711)) (node (lf 66526426882121) (lf 7822338331533634011208) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040507) (lf 15570763880) (lf 1040507) (lf 1040507))) (node (node (lf 86322065875085) (lf 981886979388424203) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 136347495333928) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915530023070) (lf 1144050653250650198) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 101164465553420) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 136348502523990) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 936836691678330912) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 828759098794573850) (lf 3211601) (lf 3211601)))) (node (node (node (lf 112710479093893) (lf 109960223064088) (lf 909831590682116158) (lf 112710479093893)) (node (lf 3154468903) (lf 954875276826345496) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 105565599039546) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 118757993938976) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 981879282806915083) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974287171734) (lf 7822284264148849655836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564360392) (lf 136352864600136) (lf 14564360392) (lf 14564360392)) (node (lf 14093884496544902529118) (lf 127556905664586) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2080595991) (lf 954868683179196480) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 954875276826345512) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 16442818572) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 5903651739295679725588) (lf 3326251) (lf 3326251))) (node (node (lf 1026915284114751620) (lf 1144039658134208519) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766045382) (lf 1116987273641639980) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500738601) (lf 134704671424600) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440987) (lf 8191093047033168429088) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 999887084515262496) (lf 1204363)) (node (lf 10994520702001000833034) (lf 85767678558232) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388921925) (lf 900825483422728244) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040681643) (lf 108861046964236) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433759) (lf 918820090991050763) (lf 999917870841004100) (lf 1433759)) (node (lf 35737416572945) (lf 1144039658134208536) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 125356808634426) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 108862791794726) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738740763) (lf 9060401204) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 8412697168098940895260) (lf 12953559227) (lf 12953559227)) (node (lf 761947) (lf 139651667968076) (lf 761947) (lf 761947)) (node (lf 3195139) (lf 7674539165976971395084) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732817) (lf 1035937874518523976) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235342531) (lf 16643981352) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425509) (lf 16443572328) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506491) (lf 8191327227616722354196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 90169886736517) (lf 3187075) (lf 8560081973902582349860) (lf 90169886736517)) (node (lf 26941055082509) (lf 954857684640038936) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332400842) (lf 1144026463994478644) (lf 129756332400842) (lf 129756332400842)) (node (lf 15906480301) (lf 90170020102166) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 3489988619) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 6862963500321660567580) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 8043735284817523802176) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456473) (lf 108863462883376) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618172539877081226) (lf 139647305891892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 1116987273641295912) (lf 106115691405487) (lf 106115691405487)) (node (lf 8523604055) (lf 139652204838996) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 1026937269984591883) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 8412553061706957799468) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777123) (lf 101165002874900) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 7453205266386399789082) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1663115) (lf 102263641554955) (lf 828759099868315690) (lf 1663115)) (node (lf 103915460010125) (lf 954868679756480536) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 1144034160575987764) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 111061009776666) (lf 974931) (lf 974931))) (node (node (lf 29139004497941) (lf 1138728) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405095) (lf 1026906483658752028) (lf 16577405095) (lf 16577405095)) (node (lf 8120901717) (lf 116561655005256) (lf 8120901717) (lf 8120901717)) (node (lf 1007709) (lf 118760007204926) (lf 1007709) (lf 1007709))) (node (node (lf 103914654638229) (lf 1035930178205564986) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 954865381221548072) (lf 1581121) (lf 1581121)) (node (lf 6376005665) (lf 136354072559706) (lf 6376005665) (lf 6376005665)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773))) (node (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852103) (lf 112161729380396) (lf 48933703852103) (lf 48933703852103)) (node (lf 8781695141208057757862) (lf 1103478676735262756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 999900282681540634) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7526974222789667537028) (lf 125353386082328) (lf 114361557975108) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1144026463994478616) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 7822338323837052616762) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 93469494558756) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 11543085067) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 105563585773596) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8412670172889455689804) (lf 1794139) (lf 1794139)) (node (lf 141304358953199) (lf 122060286967896) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6375596055) (lf 105558888153099) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 1117004865827602472) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 16442933274) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 7969687075554907602964) (lf 3457325) (lf 3457325))) (node (node (lf 56628003282983) (lf 15435874315) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874766045382) (lf 9371927868729675431980) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108608659657) (lf 972891876573773904) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 828755800662294560) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548875) (lf 3514795) (lf 8560081971703559094304) (lf 548875)) (node (lf 1035923583015338118) (lf 16643981323) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 136350985551916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108541542600) (lf 1044953869060997208) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187979) (lf 1138712) (lf 999910180299456586) (lf 1187979)) (node (lf 16040468655) (lf 1144030862041055256) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8486457139288823463994) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 108862657576996) (lf 958565) (lf 958565))) (node (node (lf 86871553228934) (lf 102258474123275) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957843482) (lf 112160655638556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 1026932871938097228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061708850118878) (lf 6272559594774731063308) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966595743) (lf 1026926274868150283) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545776) (lf 1117009263874179112) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 16443064362) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 7305631310497920057364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3359091) (lf 8191327234213792120864) (lf 1597603)) (node (lf 11611234467) (lf 1144000075715018776) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1144019866924613684) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 87970862596116) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473613) (lf 85767678558219) (lf 8560289158177139441734) (lf 3288473613)) (node (lf 864788446912544912) (lf 774704900767809564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974708232082422267924) (lf 139650460008506) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 127554489745446) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008792731) (lf 125353654517812) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 136349911810076) (lf 12684992669) (lf 12684992669)) (node (lf 761933) (lf 8412697198885266473044) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795))) (node (node (lf 4362346513) (lf 981896874993221643) (lf 4362346513) (lf 4362346513)) (node (lf 55531042021443) (lf 918828887084269612) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260004) (lf 1103472078054785036) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309887) (lf 7969714098252183502870) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3441021) (lf 1044925280483311652) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1144008871808172056) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 1117009263874179124) (lf 5436465227) (lf 5436465227)) (node (lf 1648386740299874350) (lf 114359276273686) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10403094675) (lf 105562444922920) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 774704903586414620) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5973401685) (lf 119859653066816) (lf 5973401685) (lf 5973401685)) (node (lf 141303956054201) (lf 12752191550) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888187405) (lf 918836583665713163) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114341567) (lf 112155286732840) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612367) (lf 15301640278) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 8191120057635816423436) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1144030862041055243) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 7527136367765052981292) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 972858891627593748) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 6272640667264605274138) (lf 3162443) (lf 3162443)))) (node (node (node (lf 81000834017446539126980612) (lf 9060122648) (lf 7969930282029413957674) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1144019866924613656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 1117019159478976564) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 90170691190816) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 94567060111404) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819161239) (lf 7822257242551085383708) (lf 12819161239) (lf 12819161239)) (node (lf 8120901705) (lf 1144024264971305032) (lf 8120901705) (lf 8120901705)) (node (lf 2105533) (lf 14898937924) (lf 2105533) (lf 2105533))) (node (node (lf 846764701413228684) (lf 1116994971229945914) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 918839882200645672) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585318752055656480) (lf 136354743648356) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3211559) (lf 8560199054298754662412) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 1144034160575987723) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 8412670155297269645356) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 1103500666968145956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 8560199061995336056858) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 936849888300892192) (lf 1138821)) (node (lf 57727649128485) (lf 1144050653854679160) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980291) (lf 918836583665713204) (lf 13758980291) (lf 13758980291)) (node (lf 16040960227) (lf 87970325725196) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695889) (lf 85765396856839) (lf 999917876880851032) (lf 1695889)) (node (lf 12819226791) (lf 136347495612440) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1026922976333447226) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 122056797306916) (lf 2007269) (lf 2007269))) (node (node (lf 48930482233365) (lf 105562444922932) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911211163) (lf 8412670146501176623132) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 119860458373196) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 7453160222693544607756) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095703) (lf 12886007872) (lf 12819095703) (lf 12819095703)) (node (lf 9445602263833815416992) (lf 136347495612456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 16443228222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 828752501322055700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 7453250307880231714852) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 116553870016536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 13422362676) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 12349243412) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 10470088732) (lf 8560289163674697580624) (lf 5436219409)) (node (lf 105564995960976) (lf 954848888546983964) (lf 105564995960976) (lf 105564995960976)) (node (lf 134154915848402) (lf 900825484362317888) (lf 134154915848402) (lf 134154915848402)) (node (lf 13872496543863466164312) (lf 104465013653546) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120409073885339) (lf 1105972) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 864785690750451752) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241755165) (lf 8486529211176512684116) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 828752500785184780) (lf 3244301) (lf 3244301))) (node (node (lf 864779649745649808) (lf 13690830859) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 11543150636) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 792710508485935116) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 999900282413105174) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106507) (lf 3359103) (lf 8560226089090658467876) (lf 106507)) (node (lf 103915460059301) (lf 125351036878872) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 126450683002932) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 87971265249306) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 9060401192) (lf 12013723795) (lf 12013723795)) (node (lf 12819308723) (lf 837755296490618908) (lf 12819308723) (lf 12819308723)) (node (lf 5973401673) (lf 136352327729216) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 13960151120) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875768844) (lf 102263641784378) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325087) (lf 125351036878888) (lf 12819325087) (lf 12819325087)) (node (lf 139652943790238) (lf 1144040757645852758) (lf 139652943790238) (lf 139652943790238)) (node (lf 3490073) (lf 7453277316283856453644) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 125351037157387) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 105564659515436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 127008828350631) (lf 101165808132128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7305676349792728727578) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112710479126669) (lf 105562176487448) (lf 999900284157935664) (lf 112710479126669)) (node (lf 3288719399) (lf 1026930672914726936) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 7527136375461634375738) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 10737975328) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 954857688062918700) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974287270054) (lf 9371783744745506291740) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103972048106303450790821912) (lf 125357748158536) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140753864851644) (lf 122059079008326) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2214846487) (lf 1144016569262653498) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1116998268757737512) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 9372063008604333998182) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 8781695091172493295628) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642914) (lf 15301640203) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035271) (lf 981879282807259180) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500754985) (lf 1103512761596231716) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 6493992592248802672672) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 7969849211738563002400) (lf 1138823)) (node (lf 1400875) (lf 864776894657298456) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1026922976333217844) (lf 14698504387) (lf 14698504387)) (node (lf 15906463915) (lf 96766418878476) (lf 15906463915) (lf 15906463915))) (node (node (lf 1302663) (lf 837755296490422283) (lf 8191291221909447508030) (lf 1302663)) (node (lf 1450033) (lf 1035953265466703896) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8412697184591615311930) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 12349390886) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056276323049492) (lf 116557292929076) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 855787295844155546) (lf 9371900838335818137628) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489244826) (lf 9371972922318135263308) (lf 122060489244826) (lf 122060489244826)) (node (lf 141304291852480) (lf 7010456379322219577356) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 35736342749209) (lf 1144019867529101376) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 1117018059967332392) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 16443441240) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359035) (lf 7969849205141493235732) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 59926672416811) (lf 94561490010136) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082829) (lf 1026932871938015284) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 127553281785876) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 94560953106443) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 1116978477548240924) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 112163071557696) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956300009) (lf 12349472816) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043492070650799079562) (lf 136348770959412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893935505438) (lf 981879282806915112) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8523604059) (lf 126458065109076) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 7453232280287582666764) (lf 3211535) (lf 3211535))) (node (node (lf 105563922088080) (lf 116554004594699) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630279) (lf 7822257251347178405932) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 720657312494387220) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 828750302701420570) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155211) (lf 3506559) (lf 999900283486847014) (lf 1155211)) (node (lf 97318390243469) (lf 12482723864) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1026940568519524404) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 12349292570) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308695) (lf 954848888547082268) (lf 12819308695) (lf 12819308695)) (node (lf 48934106505241) (lf 112163608428616) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007707) (lf 15973417070) (lf 1007707) (lf 1007707))) (node (node (lf 103914386186389) (lf 1026922976333217803) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325167) (lf 139646432870440) (lf 17114325167) (lf 17114325167)) (node (lf 6376103969) (lf 125358956118106) (lf 6376103969) (lf 6376103969)) (node (lf 3277083) (lf 909828289194442764) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 139647037456470) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 7822338316140471222316) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 972865488697360416) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 7453277323980437848090) (lf 3244369) (lf 3244369)))) (node (node (node (lf 112711552835717) (lf 116557292929048) (lf 999903583229689918) (lf 112711552835717)) (node (lf 4228243499) (lf 112155958018072) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 9150449853951027707962) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 122056528871456) (lf 2023651) (lf 2023651))) (node (node (lf 116558702747780) (lf 1026915282369413164) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107989973884518550) (lf 864776896133988380) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16644776148) (lf 139651399532616) (lf 16644776148) (lf 16644776148)) (node (lf 14093884496544902529086) (lf 118761215164496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112411) (lf 954868679756480523) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 981896874993221672) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876195) (lf 9396248588) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 6272586620770541846548) (lf 3375405) (lf 3375405))) (node (node (lf 125355869642884) (lf 1144039658738401380) (lf 125355869642884) (lf 125355869642884)) (node (lf 118761216090310) (lf 1144008871808516140) (lf 118761216090310) (lf 118761216090310)) (node (lf 57731139051561) (lf 134705745166440) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 8560027928508030550048) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 7969885240535582031904) (lf 1335435)) (node (lf 10994520702000933650442) (lf 1026906483658555416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140427) (lf 918839882200645684) (lf 51132727140427) (lf 51132727140427)) (node (lf 15235375275) (lf 111060070252556) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695903) (lf 954848891969896476) (lf 1044953867785797700) (lf 1695903)) (node (lf 11215841098488869093392) (lf 15435874328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 9150611983537613340730) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 111061815083046) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 5771788299) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 119857237147676) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9372062994310682837068) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 7969687071156861091852) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 13422911560) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 17046683688) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 16443621486) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 8560262109091584475156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3219847) (lf 891813892295540772) (lf 1105927)) (node (lf 59926672416805) (lf 94563771711512) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362968260748) (lf 116554004594740) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 91269531746326) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 9328558120) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 7084324429206577840156) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 116561118134336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 111062486171696) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 864793392096739386) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 1144008871808172072) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376054815) (lf 9372062998708729348180) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 1035944471588290644) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 102266124582956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 1103486372243030036) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 7674566195271317061658) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 85763786211339) (lf 8560081977201117233194) (lf 1155085)) (node (lf 130303739076749) (lf 105558888153112) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 15301640244) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 114359544709146) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 136348770959400) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405079) (lf 10469408796) (lf 16577405079) (lf 16577405079)) (node (lf 5973385241) (lf 9371900862525073948744) (lf 5973385241) (lf 5973385241)) (node (lf 893021) (lf 13288128580) (lf 893021) (lf 893021))) (node (node (lf 103914654638221) (lf 12482723847) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 102260353220648) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241853521) (lf 139652607492186) (lf 6241853521) (lf 6241853521)) (node (lf 3440925) (lf 7453376395475658784780) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 14630838362) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 9150503889449974857772) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076843046387410583718) (lf 792723702625468452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 7453340374375221149722) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7527046280383705464964) (lf 126452897726488) (lf 127555697705028) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 116554004594712) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199888) (lf 8043699252721969889338) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859763) (lf 96768029491236) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 11543863340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 9371810766343270563868) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 116561923440716) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358887647) (lf 127557845188696) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375858207) (lf 105562445103168) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 116554004594728) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 16442982432) (lf 15504007363) (lf 15504007363)) (node (lf 3506477) (lf 6272613642368306118676) (lf 3506477) (lf 3506477))) (node (node (lf 10847144907794593103878) (lf 1117019160754192486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127557846040777) (lf 125355869110316) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835915977) (lf 972891876976427088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 7969759139746015428640) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548883) (lf 3539297) (lf 101165807730720) (lf 548883)) (node (lf 26940786663461) (lf 16644137080) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 139649520484396) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 1103509466953613406) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 136348502523928) (lf 1071967774337515594) (lf 1187975)) (node (lf 11745452199) (lf 119852807929880) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 116560715481146) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 111061680865316) (lf 958549) (lf 958549))) (node (node (lf 18143619768341) (lf 102263909990452) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 9150503880653881835548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 13690912844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708850118846) (lf 7305577262904345001996) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579287) (lf 1026926277485690944) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545760) (lf 1144030862041055272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139264549) (lf 16443113520) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309873) (lf 7674566191972782178324) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 8560262115688654241824) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 94560953106456) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710733) (lf 918844280247222324) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857051963562) (lf 90169885884436) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 981870486713761803) (lf 8560262138778398425162) (lf 5435957261)) (node (lf 105564995961004) (lf 85765396955164) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726246480931749908) (lf 9372062984415078187066) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089207) (lf 130853024677926) (lf 2089207) (lf 2089207))) (node (node (lf 120407194837147) (lf 126452897726516) (lf 120407194837147) (lf 120407194837147)) (node (lf 864795044787617948) (lf 9372062967922403770396) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 761885) (lf 8486484175180238897236) (lf 761885) (lf 761885)) (node (lf 3383707) (lf 7453205258689818394636) (lf 3383707) (lf 3383707))) (node (node (lf 87045020344130017658339344) (lf 981896878281670732) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 954857684640104492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611172) (lf 1103475376589717516) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3473789) (lf 8560181053094384680996) (lf 1368199)) (node (lf 11068532857727317475340) (lf 109955995041816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 1144030862041055284) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 118757322850326) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 112155286634507) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 8043555121041219354652) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106603593) (lf 8486529200181396406336) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 1507396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478164982626875818004) (lf 954865384644313146) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200686117039) (lf 116553870114856) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612319) (lf 1117018059967332438) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 8560054939110678544396) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 119855827861590) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 7822284272944942678060) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 1103503964429336596) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 7453232287984164061210) (lf 3195211) (lf 3195211)))) (node (node (node (lf 86321394720901) (lf 9328558104) (lf 8560262121186212380714) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 918844280247222296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 16643981364) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 91270202834976) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 94561490010123) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577454247) (lf 8043618171436002656284) (lf 16577454247) (lf 16577454247)) (node (lf 5973286937) (lf 119860189937736) (lf 5973286937) (lf 5973286937)) (node (lf 2007277) (lf 15570108484) (lf 2007277) (lf 2007277))) (node (node (lf 846763051944411276) (lf 1116994971498381370) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 954868679756480552) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585318752055590944) (lf 139653278580836) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3227943) (lf 8781559983183671934988) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 1035953267949748324) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 116559775957036) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 1103503965503078436) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 7969930273233320935450) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 999900283084193824) (lf 1204357)) (node (lf 10920940892388331929636) (lf 85764591550488) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698520779) (lf 954865381221548084) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 90169349013516) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302667) (lf 85770967089180) (lf 1044953873154637912) (lf 1302667)) (node (lf 16040452263) (lf 139646433148952) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 12482953274) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 127554355527716) (lf 2007253) (lf 2007253))) (node (node (lf 1261025489527685140) (lf 109960223064116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102816351084699) (lf 8486457122796149047324) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 9150566957436944203852) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067257) (lf 6125012663782550487052) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966579351) (lf 12885426187) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1026940568519524392) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 2007108) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 7969786154746709934100) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 8191120070829955956772) (lf 4630618117)) (node (lf 1417261) (lf 125351036780568) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 954875276826345524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 114359142055956) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 10469212171) (lf 8781650092559614853200) (lf 10805715085)) (node (lf 105564995944592) (lf 981870486713860124) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098997070630109332) (lf 8412616123096857378880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988264583272) (lf 108863060230186) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073901723) (lf 425995) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956079) (lf 918828887084204072) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 125358553464916) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8560027917512914272268) (lf 3293453) (lf 3293453))) (node (node (lf 88521290514576) (lf 1117004866834595916) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042021381) (lf 1116987273641361452) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 909804098797781004) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 1071957876451164182) (lf 3506497) (lf 3506497)))) (node (node (node (lf 221195) (lf 3383707) (lf 8191327236412815376420) (lf 221195)) (node (lf 95119232770189) (lf 426008) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 704564) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 90170288537626) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 5771689995) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 864776894657495068) (lf 12416606375) (lf 12416606375)) (node (lf 8120901719) (lf 139650862661696) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 14497022040) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521223397525) (lf 102260353220619) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325179) (lf 126450682724392) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530023070) (lf 16643981398) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522841) (lf 7969786150348663422988) (lf 3522841) (lf 3522841))) (node (node (lf 12013854883) (lf 1106006) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 9150449846254446313516) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941383) (lf 101165808181280) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 7453250302382673575962) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112711552868493) (lf 105557411430411) (lf 1071957878195994672) (lf 112711552868493)) (node (lf 4228259887) (lf 13422362648) (lf 4228259887) (lf 4228259887)) (node (lf 5436416017) (lf 7822284280641524072506) (lf 5436416017) (lf 5436416017)) (node (lf 2007267) (lf 108862389141536) (lf 2007267) (lf 2007267))) (node (node (lf 85771907383428) (lf 954857684640038923) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287270038) (lf 7379562406379015110684) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136903762026697) (lf 9150611991234194735176) (lf 136903762026697) (lf 136903762026697)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087))) (node (node (lf 4228128799) (lf 900825487650652224) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 1026930672914726952) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 139654620758136) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 5903633724897170210836) (lf 3195179) (lf 3195179))) (node (node (lf 1026915284114751620) (lf 15301959780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 1026915279752052780) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273269289) (lf 1103478677137915946) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 828752502127362080) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 8191210140623480274976) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 900805692213133336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 12482723892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878283) (lf 12349177868) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433735) (lf 837755301926486044) (lf 8560262132181328658494) (lf 1433735)) (node (lf 35737416622121) (lf 15301640216) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 119859250413626) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 104464745218086) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 116553870114827) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 1116978477548617756) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489179290) (lf 126457528238156) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 1144019866924613643) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1144039658134208552) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 14496522328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 7969885233938512265236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 24741897609229) (lf 864785690750451736) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 13690830900) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 84672461881366) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 94567328481320) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 1144000075715117084) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 9371864829330008408128) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299993) (lf 104465416306736) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8043618172539944263818) (lf 139647037456436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732696719070832476190) (lf 1026915279751708712) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6376087583) (lf 9371981933915436531796) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 8560036924712169029644) (lf 3244303) (lf 3244303))) (node (node (lf 105563922071696) (lf 981901273039798283) (lf 105563922071696) (lf 105563922071696)) (node (lf 56630687899719) (lf 837764094462738476) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 1103472078591655956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 7010483408616565243930) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1269899) (lf 3539327) (lf 8191246172719034187814) (lf 1269899)) (node (lf 130304007577765) (lf 900825483422728216) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 14630469684) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 10335322138) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 1105960) (lf 1220629) (lf 1220629)) (node (lf 16577454265) (lf 85767678754844) (lf 16577454265) (lf 16577454265)) (node (lf 66526426882073) (lf 954873077937373256) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007675) (lf 108864402407486) (lf 1007675) (lf 1007675))) (node (node (lf 103914386186381) (lf 1026922978950807610) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 864793387331960872) (lf 17114325151) (lf 17114325151)) (node (lf 6376071249) (lf 9371972930014716657754) (lf 6376071249) (lf 6376071249)) (node (lf 3293467) (lf 936849886958714892) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 139646433148939) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 918828887755554860) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 1044923082735419424) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342673) (lf 855785094605422618) (lf 3342673) (lf 3342673)))) (node (node (node (lf 112711552966797) (lf 116557561364504) (lf 1044939579503476798) (lf 112711552966797)) (node (lf 7449468971) (lf 1026932871938015256) (lf 7449468971) (lf 7449468971)) (node (lf 114912791199944) (lf 9371810782835944980538) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023635) (lf 127554087092256) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8412580074508629049372) (lf 16711688377) (lf 16711688377)) (node (lf 16644776136) (lf 9372062992111659581512) (lf 16644776136) (lf 16644776136)) (node (lf 14093884496544902398014) (lf 122059750096976) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596059) (lf 954868683447631936) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 1026932871938015272) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 16442884116) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 7305604288900155785236) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 1144039658134208523) (lf 1368103) (lf 1368103)) (node (lf 127557309112518) (lf 8412697176895033917484) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500509225) (lf 127555697860712) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 6494001599448057430048) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3309935) (lf 8560181050895361425440) (lf 1597579)) (node (lf 102816082665643) (lf 1035913683047514136) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162635) (lf 105558888153140) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857723248842) (lf 127552744914956) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695919) (lf 954848888546885643) (lf 1071978764487606340) (lf 1695919)) (node (lf 11215908654132681342992) (lf 16643981336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 9371972912422530613306) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 114360350015526) (lf 17114800375) (lf 17114800375))) (node (node (lf 85231410240267290920763402) (lf 9328836660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 1026937269984608340) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 35736342700049) (lf 1117002668079775816) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 1144050653250650152) (lf 15235375299) (lf 15235375299)) (node (lf 1099008067021611234) (lf 666609718919331852) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211583) (lf 5903651740395191353366) (lf 3211583) (lf 3211583)))) (node (node (node (lf 188423) (lf 3375485) (lf 936849888569327652) (lf 188423)) (node (lf 59926672416781) (lf 1026915279751708696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027697804) (lf 1026937269984591924) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438291535) (lf 96767089967126) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 102263909990440) (lf 3422724115) (lf 3422724115)) (node (lf 1466515) (lf 7379472334386467536924) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 1026926274868330560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 114361021104176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236565) (lf 864793387331960843) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117051) (lf 102258474123304) (lf 140200686117051) (lf 140200686117051)) (node (lf 8523604047) (lf 1026940568519524438) (lf 8523604047) (lf 8523604047)) (node (lf 3178773) (lf 7305676342096147333132) (lf 3178773) (lf 3178773))) (node (node (lf 6644080675) (lf 14227767307) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 9150422824656682041388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 1103492969312894996) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 7969714100451206758426) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217805837) (lf 85771235328024) (lf 909828291207708714) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 1026926274868150296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1117018059967332404) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 118757591285786) (lf 1007715) (lf 1007715))) (node (node (lf 29138736029701) (lf 139647037456424) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819259559) (lf 1116978477548339228) (lf 12819259559) (lf 12819259559)) (node (lf 66526426865737) (lf 981894675970048072) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711434936395595868) (lf 13556596804) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 103914386137229) (lf 12483354682) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 981886979388424232) (lf 175926223028272) (lf 175926223028272)) (node (lf 5973352481) (lf 9372063002007264231514) (lf 5973352481) (lf 5973352481)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077))) (node (node (lf 55528357437477) (lf 14630469643) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 9371864818334892130348) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 134702523777060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 7453376403172240179226) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7527046286980976582794) (lf 196615) (lf 999907981276201030) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 1026937269984591896) (lf 11879702699) (lf 11879702699)) (node (lf 114912791167120) (lf 8412634134196832010298) (lf 114912791167120) (lf 114912791167120)) (node (lf 1728691) (lf 12349374500) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044749778950) (lf 1144008872412823596) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 32439015923739) (lf 109961632350236) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 9150539935839179931724) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887615) (lf 130856380121176) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805829787) (lf 981890280943468608) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695649) (lf 981901273039798312) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 10738425888) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 6493974571253223391252) (lf 3522861) (lf 3522861))) (node (node (lf 11745419427) (lf 1144040758250029158) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 9150611975841031946284) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 999913474338046032) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 828759099197227040) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p39868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5c87d41a78ec6069a90dc6370dd948662bb83a0a42f013c05e813f023d48562c08026a4271c5437647a58c9e0a4a3bdc78f0eab208c3bd43d18c7610ea091c04f0245087602483d08247048c3aa821c8f4306142a84771a20e15423aac7710ea91d9e3fd87a487171d9c41587a087070e2c372838297db14ec5f647cb8f4e1f2a07dc0bb020e03ea908c267241f02c4156520d83c64342905c1810141154e044808d0aa51dbe3b7821c8e73118c2f040838e72020a904c0b9240f11640504d038976340a8c5d18b00c94816050801b0209480e14282ac8e672cb4595832d16791c6604187190e651f1e41e87c6a403016413f80a0a3ff02d40d751818106460407e51fd816247ee0238281014147e6046809f055147de04682ac8e7b1cf4041481d8112026c15447a381061ce440e87a3066947d60418739103a1e8c19b51f38e66020a8f8c2fd066d47be0c782f4904f210c413866aa3db0ca417a51eb807203ba8f4c81d0f45479e14182ec83eb002404181f50e3547960228105031a0bb28f1c0c323bd478604f847ea3bf01140c78104a3ab05d402791d4a3af011406191d68f6f20ac3db51dd83e2476e0e38264a3b301148ebc1810209475619a811f0eaf1e943fd8756a317462c04151d3806e093c8e8c1c703d51cd639a8082a39f46cc1b251cd81620a928e5c0392335472635582f8842f0bf410b51c78a36122c2988502a38b06241418358a377026c8dd51c3a34e083c3b68834a34f1a0c8d351c1818a05a28a2c29906c91dae8a2876aa37f0cb41af51bd90a21e5e42187968ee320743b851bb81120ab28d8c0b1236146e605a82aca36f1f5c3d38730a36b02c412a82a4a36720c43d651b184aa0aa28d7c6af235b1b7c4178843108146ae3c7876d90461db2358c683090e138c28e86b08e4b1c943f051a9890215928d3c6930d5d469642887f190861fc2418c83310611cee39d8082a3471fac40288548fb7210c3ed51538d120acc1634795a2a61e5237bc69b0a761bda8d0c2b30589467e2f290d0a2ff02bc8bf484d909e21348b0519d88b602828cdc1c503d545e6044808f22f1464e34482b32325466610c876f810607d43b7519790561d9a8cac03f01f5464e1629141060546464278794a31f02dc0da47838d120b148af86ae853b1dbc3c1829c8e5720f439547818f020a72393c7270ded1d963b2918d907a1dba8c5c73310761ca28c4c0a504760a7239bc73701051ef641587bca30f1cac3c1c83d0f05461602d918388aa02823c3c78701051d164158744a3031d1441587368f0f1ce43a380fa8e3f0a7c38f8786a2ff01540ac91788e8720ec3a1517d83c62eb28bdc81d0ea91d4641e875083eb20f439a413780ae04da0f6c1ed002207d209dc057019604ea3c0c0830f0220ec3995179806a01e28bbc047051a071410251758d2e2fd28b9d0c10d5945c6009802503d51c9e4268727107f20fc36f516f80ae04ea861c693218545b604e8358895b1a3c2565141a2821e520e7c1cf03a21a02896c323225945ae34584ef0bfa1b22358c4a30fc21ac4392c725106d45a634786eca2cf149c0cc8564a2cb01b422151638232051a8b0c693228d44ce8998794a2bf20bc3c5c8430f151c8e41887230f5a0d7a3e8c29506bd1c6638c87d108e145760c8835922b7027c2a8514b8dbe159c8a58840a2b31a8c345871305ee1b328abc8030e4a1ebc1b05155a1fa009a8a9c7270f5107be01b81eea2a3068c1b0514f8ac245363ed914b90861ffa8a4c19d06c1451e36986f68f1b1e341b091458e461eb28a1c84d2283213c3c4513f858e43fe36f90ff0f1944f634186b08fbb20cc3ee47ef8fde213c3ac513b8d3e1c1a89cc791022a1d36392874ca26f1fd4402879aa26b213c3f75133909e20b23f2c84f0fc944c63ae912f90661e32896c1ab00da0592895c28904591ed631b843a8e2f0ec400487b510761c5a894c633224f103c21d51258d5a448e2b08481906220cc400447788ee023424051218d1a12b288fc70f0d95447634384c7090a128288dc1c9038e0c5a126c1c7049a08b288cc46321dd445e19f8312a22b031c077454d872e1532889cca10bda2d8a888d1111dea0f747755111a20a3be41ef8ee8a21f03bc01081f0a21b0c7418b510b811202342a551098e220c843765107811a02740d7510587ce0f6c77743c980920f223a3c81d0e8d17162de85c50d01440e0498099004d440636f880f21ff20cc42250fd8392072c34050fb809211741e450f98d3e152287bc0490d921a841e850f588ce0282879c0c9093143c622c90ef830a152a876c6a10d9d06de29a85668367021c04a81b2836306dc04481b08da31a2c36850eb8d161a7c36650e988b211fa873c0b50555439605a837b0559438e34f86a50c01438614286548a9b016c22e84168a93153404e8548a1bf11642a750dd8dbe0d7c42088430f55436e31d867121b30c9437650d786461bb286ac5010dbe1fbc427883ea1a7073411650d18d061abc2c9882f101b210c40650cf8daa147c31790cd848a432e36f877b1046211a864c67f0cee061c0c482eea18f146c28150c58192034c0b150c38d5e1bd4860c82d217f213c42650bd8d061a5c26b86b0a177034c09a50b9899e136c69050b78d0617dc27286b2a16b12442498026a167146c36a853109161402356c6830d59) (q (ReplayFast.packedGroup 6 0x2c403e42a7855e022c153530fa25e1eb2986c33905760c42985c07702d14c266338b510be63172983d0bf0de549f6194927ca60b15bc2c95303890a13142515301896a128a97cc48525f14bfe29d86f725fb159497dc80310a94be626286f709461f7442952f78e261bb207ac0c5026503c607a800f01e14bd696684aca5e7123c256424d85160932978c4670ca94bbe059847ca5db0e5c1e552eb8592199c2cb52e98d122092973c0b300f94b963f08840a5c714d4970c51b0ac94b7e24784aea5bb1f6c40685910cca128296dc529075a10c296cc48f09614b5e1968304a5ab01dc969c12d02cd4b3e3498575081e144c967861ea5a314ec2678564a59f18f429786f2a59b19ec2cf52cb8f3244bc8a952c9844e4432963c52f0a294ade26492b709454b162ba861ea587103c28952c18ebe210295fc7db0a764af63ff8560a57704b428a52b98a6a141295bc7e1106e44f295ac7f325671f7425152b18d2644f2957c28906b14ab6417913ca5571a3490d52a9834615aa951d2a3058d4a9e07684b0a54b15e42bb8026a507149c94152a38cba44f2950c46b0ac14a7e26d84a301ae05a4221819308d615aa94ec48f0a254a6e18e86eca4f3147493c5299a3660d820a5c0e502954a5e2649284a52b0ca41b05293844e1882948c75d0ec220c4947c6df0cae44f2946c83f05664644183528ba35a1ab2944c22706214a1e1598306a50b46b489e5283809e0134940c19d029149fe8b5927b0fe549f60c98386a4f720c489e5279890e141a93bc055015e028293ac00f03d549ce8968323014201540b25271807207c2903c185016e481a936c02b007e028c93680fb24df1d0c394526d828a0182935c68d03e11e8e2bd861e8ecf09bc1ae87a2866b1d9c19a483d814a1094017883c9ecf3d9c2da8f5ca4d3061c0658132a4cf18ec22052658a1a42ea931c28305514986062817f029e04ca92fc0a7005e10ac032522d8c6248b292ec133026e034c289525b830606d290ac5832429496627d854aa4af11642a8525587360e64340476f80a209d417e876ea4a70a0c1b5924c86f30e041bc86eca4a3115c1e5524f890e1402926c0b90559492e4109249804203ba1bac3750dd9491e3198624a48b193438252438aea167a920c359063e48da91fc51b101148f614282a8a4170114905523b813606b291cc2fd02ea047a91bc2bb062d0cf619e80a0a1eb064487a52358caa48ce2bd8624a44b119c91242e185d20b84340523188c6087287ac29121e948be23183cea45b15d4312522b8af61772914c18d1089489e23183c8a44b1c0c90b522385660c027b2cf5d0b5e3d92910c4570791487e3d5835e84bb170410e425b84ba096c376436f86de0be290ec36f0dd9485e1488654a3e706442a55193a1fa07ca1dfc391077d462e22b821c84c718d4130425f84c61bac12f511183d6072c312510f85221bfc1ac50f78c661bb2875d1010b2d431e41490fb01de166c06482d70d01430e31a8264853b09ac14e484f8dbe1ec41b0484b8e1e43aa424c26b04620a760de829d0431211e42088030ac12116061810490870f4c27b42f3a31a1e7a175c2eb0cf20bca41ec04d23151c9e3698726842f014410b483b8da6430a419c68b21ed20ae2f19110905300e488740fb82da03ea411c6d72325208601c81ea8a131b5428445058daa1412280c6d50a01165634285948b2f1a142cb411f809e047a032c04d00c908660288218877f010c1df4061809a0182201c05308050ef602183bc8243013c09041fd808207f2080c03f020103f601f80fc81ff00fc07f440180a61002031c04d00c50b2634482c8858f1a2416342cb8d120b2a252c687094912a634384a8894f1a1c25344a38d0e128a162c6890589101602984048d5f1a0c35746f38da61bca180c6d70601141e36a85068a071b54281481b8daa431a183c6d7060d0c1636b830486071b5c18146b38d061aca250c68709411bd636986f48df31b4c37c421b80a2086a2ccc6850b31164634285908b271a142c947e990661fa23a5c8330e95203e419880e900b210c41447cd90861f323bbc8430eed1d6e421875a8e3b20ac38e474190561d023e2c83b23e51ece41d87c48f631ecc3d8479d8f661e723c9c7b30f251dfe3d9877e8ec31ecc3b0474f8f661d3a401c80510051fd640287f48fd720143f547e1900a1f823e7c8050f9d1d7e402875e902f208c40d481190462042390c84f0e411e9e42788168ae31e9c2b8481f8f4e20823ebc7a70fad1ee63d387b88ff71fec40f471b907a1c6a36fc84b0dbd210642486de9053210436f4825908e1b7a404c8450dbd19ae414866a8e4320943354571901215c2004c72100111c7638e80088e371c6c00451c782d6485a8d0c689234145ae36a91c68def1b4c37b512b8d4245aa88fc05922554456345911ea1db1a2c87650fb80724452126c0590499105e02d841681030154040407d80aa01f22d0c68d0b4108160238204845b016411650d380b2434a364c68b0d910f2e02483ca80f7015403d407980aa01e203fc05500fd041602281048b3f1a342cf45a78d1a169a2d1c68d0b45169634685a489671a3c25944af8d1e12ba258c68f09611b2e34586ca8d9f1a2c36746cd8d161b3285dc057217504d602b81348267015c099413980ae04e21e6c04907990f3e02483ce8ec7) (ReplayFast.packedGroup 6 0x7c40228017119a507ca0d80f31c4e042471d48cd89a22332a0fc097010e011400b800b040e506c07982ad283b38fc0848e2aa837026404a92f30a95272ea0c84d1139550660238ea0a82f026404394169397002c00c81f1008e233448d89cb03c639e2439c87309a2139c4cc487390e6133443c53fd813202549fe54178bfe11faa0ad08d139d3eb617b8faca81f273c2b1908d8092011477d8e49096e3bb27d6c563281e4234024907f008a3eb4a09c4b7139d503e04c8095281e50463878550a81f026404a86cd27fb1a7c2a84563813202542b1855127f950367358e2d008a502e0838e40a81339140838e2ea7fb4ff49f98ef6a80f02540439405836a0c8c0d74e33808a392473a81071c65500e0d188c0a7fb02542b180990aa2500c9fe8563012a02642a880451c92158c44084ef05ee025404c8551010e005c00581b51cea041c0798e32a8071b1c1f89088a60f4c1c3fe53fd812e0254023804505d61a8c17893a705760d629fdc35f27f31ec442b530b840e3b0a45cc325261521f6096816290c31e2c163456990e6068c4b74563a7f61b1c2b182f70d3e02640438569117221840d1847f10e601240238ee91df23a7c2d785f510fa4fe443d48618132021c4b7847f0092011c7748ef910c23a7a4c1c20b1cf922e604a8087036a026423f8e7090c316bc2fa898927f2260a2b4c095010e06d443088c103464fcc7384563a7f61b1c26184ef0ac6218446688c90a460bdc46081a30ad21ffc3ed93ef11712456733820b1cd1240e04b80870559158e387869f0d160bdc2b148e5867e0c6c1c44563802e002c0798095010e06d49ff93fd1c4a23942b1940312e523964a3890301c221a22b1c017001603cc7128563122a15a43ff88070f161ec48d08365041a39da2b1c6d70d0e239443285230ac61ffca02939a91cb1a1c36b888f01c2148c2b1880727361ec4314914521b223929fed3fd0d0e148ca0181a310ca21a42b086d70ffe200c42094058f1618a48d081d903c6169c43d54038a4625e44368909127a500607093ef26e2454a9ffc047008a0d3c15d82f4a7fb21d40d18972a7f71a7c88a93fb07e23b329fdc099010e11fc76653f98092011c2b985dca7ef012476453f58b6a3aea9f9c099010e11fa9f8c047008a0d1417553ef81c24c0a9b2c6e926c94fb630d861d0bad4fae33d867f03ad4fa615d93e7863a0c4a9f2c18702094f8e25680f2a7c3111420d840107621f263db87c8a7bf17249a053dd813a02340da53db8c924f662bd85d6a7af1a9c383450d8a1a45ba9eac31f0dd904060b980c102010e7e1cf8680a7a7143c2a653d184e607f29e7c0390b494f360d19299a5321aca9e5c63322d14f263238706a61b041417a4a4d86364c3244ec89d149a28740708b0c949b036c0728a7e913b293456d80dd187d223e9e4888f01c222729e4c0dd01b62452902c04524094f1e0238205003a02829e2c7ef02914f0e18d86eca7831a9438252eb8d2a1ab28c5c3f923160ff23f1c6a30c0a1b223efc4ef095912961d587df094a1994334859727020b1a3efc7df0fc620443c992eaa77f199c16453bd8cb619749ba53698d4e0d149b453bb8d261ab297cc52325f14ee60b28163006a01f2126c575245a093430f53b7881e11029dac57327454ece3e78812a76315d41108620a75f146c29a8500a75b0c9431d807704c94eae31681df05320922919c05b00b248ca9bfc68926fd4ea635093a78e261b2a9d2c809225e0b129bbc52b01ba4dda9d1c5fb0b3d4e8611d8f3aa73f077c2cc539d80b6015c28b41f5872a07d29cdd3230ac94e663198440a72f1f8425053958a524a129c9c32326dd4e4632a8626a71f152c385538d8c7a1bd29c5c82f0f16454a9c4c2c7270f1e4c41c913ca70b015402c826504be18e49af53838b264e06408878ea6ff43fc8d04f75905e24963c591a091a724940ee81e511a5249645e81df12493c1602c8f751e0a05040a18f7c9e0b3dd402a80591e0a04fc791537980aa006c006805726f14df626e937b890e128a9bcc0f302cd21de02d805726d9219e9bc937b10ce039443b537b81ba036c48c537990be224c07088a0a6ef121426584a2a6eb128c9b9c2c726e31e4c3f1536f80aa015c0b2536d891e14629b5c00d003a07aa9b4c7110e114d9e1908055001a016400e910926cb49ac1335363904a20442c84f7580aa016402b8f111f6605147ba536184ca024404282aca6bf003400e81f0a6bb1b5c402535b8be6236a9a6c79326994d6623f843ea6af0acc89f53558a6a140a78dc145027e3c6a9a9c091010a0aa2959d2b310114d4697284a0a69f1a0c356882f101a201432f8592a69b20e43574f2b82863caa9a5c287039a08129a4c28126810906344878b100a090416553478dc24d160e981d50d014d0e3f887ff0ac94d060e28204a67f154499ec08908f94cee05c847ca13702d41bd82a4a03340642ab855f2035406684d855b20314ce634c86f4a66f02d40c180a0a66b02d4999c18501414cc623283cea65f09fc154532d838e08b2995c5f119e14ca62f585e519d92136426882ca34b469428153278c4e18cc20b5325807203ca991c80310814c862a6931f8c66188298ec0d122dd4c6e3d58360a30300fc8c053198afa4c5e3548680a5db11749765315861a447a989c329042a0c42988c259055f))) (q (ReplayFast.packedGroup 6 0x4ae629193eea4cb14749be424d8dd6093289dc5e52655445e1419336a1a7146c95c444f863e4b5210bc275042d1016227840490771a0c41d41b78a3606da817c18b2881028e0c5942e805700ac051502d8c6a4ec27e0c0cb27c9378e291930281f700fc07d4daf8636445a6d4c71127ad1f3e31892c48a1b062c286477f8b7e50f23bec70f27f91dd60c59264885f1c3c89d4287850e434a0f7c51b0a4a26920a4c92f0d1218a4029804d00a218d431888fb13da0794123877f085e05246d786de829310bc31889ed125e517402680530c52014431a88fb03ca091c3ba919128de258489a8419009e07bc7e7902d029200dc29780810a0a04b44ef41ef885e18c44f6892f009a014c31480510c6a23ec0f282470eea4644a3789610efe1a2411581ef1bc61b7a217c63113da24bc026862900a218d447d81e5048e1dfc3448615085e36a436f442f8c2a18c44f6892f009a014c31480510c6a23ec0f282470eea4644a378961226a1bac02781490a5e14144ef850f1f82446c0f7414980a60134314945d00a223ec123877d0f9e10bc3ba919128de25843af877f08321a240a4947313be1b5436f4149809e013402888af0102052401b855b205d51d60968516a8e71bac09694718a2a19fc18b546f809e0144943546d88ce51ae14580a09d7b3a1c1038ebca8d319e4188546783ca091aa32c7252179518e258946181ae0b2aa2fc12d288d517631989aca8b70aec17654598dc612b433b86cca8af1a6c3795455867e1c1a9ebc34527ad514e2f481df0c5a4c12a28c5e903be18b4a27c211260a20343b4544d8042003c0f8544b8cfa17722d1c5750b454c9e9938620a7a319fc1784f2b83824f4278ecf1d1e563efaa24ca9714f20eb454051059df2441477e53299cee387c725926d1c6933ae677932919d51436069850ca88f123c28a40f5831603d28b1c52122c551162bf8026a2e71a4c8b986f2a887034c288916ea883117c287854e956318cc2c0840d0c3d2a965528ab11572078c5644ab183ba077c56d4aa5954a2ac40f28aa6a87f089c130543d8cea19bc33d81cf05020812a1dc62b0b2150e626d84cf136550de31590d0a86b147424384a0a1831bcc860913ca8670dd417c54318e461aca991d3230ad550be28781349e3b051409f8f1ca85b200c3d7542b9c1612ba8cac32905d505ee0bd919482bb057437640a3828a028c03154298b3e509e33d84b081fb0f4c04c808708fe012407e93f39d923b1c1ea8ecc81fb03f4024884390863b7477483e31ddd210e9f98ee707aa3be207ec84301f9509611d806490871b1c42154238ae6167a481c90306eb0df41ba5421863e04d246bc793059521ce34b913c81fb235c07e942128260f4c439542180923ba42ab8eeaa83f1abc8af82c6a8370f7c1f28edca8333b2476783d71d8d505e9c08598a8273bd41ea8ee2a81f0f6c1eb8ee0a81b21348d3540384761e029ffceef07ae3b9a9fec69f0d914fde09682bb06254fce1ee93f6a70f1a9c9ff537b8a3a4dea487d38722a51efe32e82c681fb0f4c9f940038f7e1ef43a38737000603f246bc253121e235a9fbc3d91dc1235e12988d707a60264043847f09ee3bd2985c5730b413a969858ea4a7e3182c30485730b493ee627b90a28bbf1e2c16545db8bbe19d42ed4f25a7e23ee40a18f24a7e3051409f8f16a7171a4c37951b5881e187a46bc25311ae243e27284cd13a5235e02488d7121e3baa726c63b00ee110a46bc3db07aa0f4c46b8ee29c470cb48b04e0d808e0114705c6770cfe0bd24dec82f13371e2c162498983c646824b7d38b0d65250e4a18e251c1205047114943928638340a18e4c9287051409f8e0a921f0f4c46bc25309ed158e04a8087036a5032129c56311ae094c363890f27ee0f54763490f9102235c12986bb0d8e4fc404a8087008e011400b800b036a503406b82eb05e203cc19482bb09de250c4b78569121e1e348a948c18fb61ffc447c5230ac9094e460809527e2021c44081b511ae025c0238045002e002c4c48e4b1c7a38e42b484ef01e6500c710820b0412223c71f8e3b054a094c8da81689313230404a93f1010e22040da88d70132503c73a93fd0aa239dc0248e6f008e399c2d780451312005c005899b09de26f4079892701c23892a07c8c127e2021c44088d7012e011c00b800b0ad2041c27780f31c6a38a4a01820b055a38aa460c09527e222042b180990092011c022940f27fa154446089898bba177c33e870305e923064608095010e06d40d180491cee0f7473748c1809223044bc89890bde0edc77751158d3e445243ec31f10f94e7e316939ea7e3235c9d386c727e2026404a85511da1504628d8726a74f1a8c17b93a6a81f012477683dd1e013eb631c86ec91af235c8ac8881012a021c0da8e73034626324f5c4850941235e46b856308d60124005801910e6503c1fd89eb0bfe07c47d6540f90ca134448d49eb88d601241fd85ff13d53eb60f18049008a38eca098e849397081c76048cda7020b122b1c881012a3eb404381b5281e158c0228017001623344e5941102160434710941b01e550469fe8099012a39c4a0b94110d91272ea0c8097010e3bd4739941728063bf410582ad1d8123367d68095010e06d4a078563012e002c00c81f1139623347458ef51ce6500c103924d1d8123364e5800b0032) (q (ReplayFast.packedGroup 6 0x11b4673532389ce4c8a9e6d3cd0a0557a60d58388abcf130c25955e5890619a4a6855e386524fee9fd86f4a61b0ce415d930cabc3077416254578a82515aaefc5dd0bb2577623283c8abb718dc9da55d98d1a18dc9ea55d78a76133c8b954d1a9a212c2aead0fd03d5574e4cd8850aba3045c28354ff891653faa52d4a50ef1573e0c98162ab9b0aec1a78312ab970aec1a78310ab932014ae3c7ab06c957160ce95ad0299230626288c0ab8718dc2d255c18a76459aaaec23b05954ece38793b2a85f0c6ca1787112ab9371e6e386570cc64e22adfc2e5063156f68d395bba1a220bc333899aab73197446655b7806a01e2adac7f50c562102ad9d1050d6556c60cc8146ab5f1d743b0912f0dbe198c16455ad8d121d743b0912f0dbe198c16355aba7024c12a1ec527287956a62458500a9df14d4a774d0b8a4a146c6854d0f8a36149468755a7a25e4efaad2d0b31aa5568e354857f0d0156860f281e31675567e01a80b100f1567628d8527163d565633d86772b29566e0398442ab33146c2938ad89b8f1a0c6e3559788da1582557c51b155d353634a86971a99565610085e0a5171a0c9455593813a04d2a4ec19d2939564633e8310ab1f46a489e558dab160b226e3d519101219746e3558b81ae12c2ac4c2bb06960c42ac3c5270a4a2c1a581c5250a4e2c0aac2c5250a4e2b4aac1c48f2b0300e4258557f8d160aecabec6a30d0155ee3448804aaf3122c5f0557783ca557aabac51b0a4e2c2a391c7230d5d4eee89193baaae70aec18c5541852a5502ab8c81128a554263168804a72f4e5c4094b2d83ca078c59647fbaa121ab23e0c7fb0f8155be07084a2aacb1e4cab2556d8c560eb49a8556b901e1eb2ab4c3ad25b9559e8598c52aacb19741625461a25e5182ab1c0e12969294e06e8a52aac319b433785d6a74b1a249d2555f83ba2e02aaec33f28d1556e9b984a8aa7b2024897953caab3078c59e55578a761bca3d3c7a7105955560c99294a33f15bc34a919eaaa70ca43e85551a7020b2a991c1a32645553e15d954d8d520bc2aa5c7b1228955262888680a6a31a1c9a855438d0e550c4205547a61e0b2aaa2d4b30591550e3f093eeaa83064c1b253b38d3e1c12218c4312766165aa8fc6952a3d54fe01b8080873f0e741cf48d791ae1b7aa9ec1e5059554ee33886ecaa730c6c15d8339062554de26d80e5296954d629185270a4a2c02a99c03700f554c6589852d19fd54be659852d15e554b60ce884eaa53204c40a87930fc254a4164552b89b652d69de94b486c71d843d8819d063a4434188811706524a041b1805d052a0992a94c669094d457e8af86acaa4f0764162552583c64c12a91c6791b5d548602e8268aa3f1794357551d8f221e4c3f086df0cc2129aa8dc34f0d4e1c22a8cc6892509230629d88c11bc5545e29d939aa46f04d491b5469a8d21c22a8ac17f03060c52a89c2bb2a230d34188550fa21a543618881890269542e8808592aa1320bc3f890b2aa0f115423f55058a621b549cd5503a20a44f2a80d0b5095953fe2a08500a9fb14c49cd54fb8d36150439354f9a5f61582a7bc6d32645297e52f8af6a9eb13942748a6ca9e7196c8a354f18aca120435654ef8a7634faa76c69324f553ae19092f6a9d3031407754e78d061a1462f54e58e1e5092a71ca0929c314ec4e753f1a7e2169aa6fc6830d1224caa6ec0ef09614d9634b9364a9b70a240c48358a85b50b41b252bd8fe24af2a6cc117250d535e011801301e5535626d929f0d65534e26d86b2a9a3035c16354cf88ea02828e7d1cf22791ac607086b0a99b19a416254cb81ae045c0b354c9824a0592a62c34f29894a7e41788370fb6200c94f54c781ca52faa62c6a70e1945068a09222a9871b5c9abc68926ad44ce19691a72266488aa60c7e1102552fe8a9915f234d52f635285e0a8ff51fc4295143a2861bd2a5dc4c9189d52e60c380cb026952de0ec85a4a96b44f49ebc82f0f161f6c9eb54b38cd2128aa58c0b708fd26f64de86b2a85f0cfca17547b8da651ea3dfc805101220bc89787bf0d5d52be0ce814ca5834b040a654ada87e128aa11c5f9284552ae97284a6a9531b1c73554a78d42175aa52d12f0595528e07280e114494f8626e93e0a20b177c417482b90564412a50c0e501c22852a4fd30f06c948362f9920ca93b0d948d986aea56f121495b549ba26a1ff2a4cd12f0fe5525e00981f0a92b19b4376549382fe0e22a48c2a304d150be388942ea5ef1a2c97b548f813606d2a46c4810d65522e943914123412136426913ca9130cb464754878a761592a42c69718a5520e2f085d90bfa0f2295bc0e50d2e4adaa40c1e90b4951fe41891a69b972c940728d389b8f44bc1634dbd9b8e36f43788dcaa8fb05fc050547b900a20bc8d354798b5e45caa3bc32d104533be26c84db19dd51ce13f82aca8bb20bc3564a5f8332297aa20c4a9287f4dc4165543d833a051a509c1a31425176e1f885daa85f186c38545db87d6176aa12c69f0e114ff60ce8ccca7cb136426d84c519c54f8626c84c514d54f5e25193cd8cd20b1a946c6d725194ec63698693250946b68d686b2a6fb136c2628c50a6cb133c942533f89d24f32948c68325214b3e31992ce8edf05d43b753378dce4d92995c39327c14c0e22c933ea3e309d48f852d58c6a50fa962c02d2849) (ReplayFast.packedGroup 6 0x33d42368d1aadf31a8cb7556f1818e032434056ed81c22302b75c2bf05d95b9e0c18358adcb5bac75a5213a3420cb48a05203836a0582844c32d20ab14ec4a64fdb9eea469a3b7c6350aea167c31a92030c6a0c94346876f2846484a3b7c5750c6a1894230865503d2079c2ba86350c4a118402d863d012e022c04d8285051e0a443b78415004e04ac24b85510a291dbe31a93ad08fa15d43129471082e153c011839d22de15d431a8625275a153419285e328e21a34b7285ff0dda1b0436184ad2dce588483a907f211241547ed906320da010c22380ad03821dbab73ccf51a76346c23696e6adcb0764b7696f11ade356c6518d690a6a468434c96e4adef011404a835905d55bd60358164ade7125c28a4d4d8d5e469c6a656f1adbe1abc417878b2342325cb77cc8f2dde3292b76d6ed18cd5bbe2a0947eaddb305c6348c23065a20ea901c32504ce09840359202add7082c74a53958d0613249ca56e58f121e4c85f88390de61abc6b75471864a15d431a82270c425b8cb72812d28e20c54148870303224902b74cc3708da30b2b73c3a709b24262b72c68d0aea18d411386210c4a1184b738417073a5b92b73d6e30aea18d4113862500b61884192807729024eb42068267050a079c1568087016a009c0948164a8ff51fc9c556e5844e0c9415d95cb2632485c18856e3844e293219ec33b067932b6192806b05460992655ccab195a13842638a5c995732e465584d514b532b652b84cb19595b86142870697a313246a044eb9a722a7c2658d4e89bf137c2758a7c886710cc3764a3997a228f42638a3897a313842658bd0a82f505c16256df8d261a5c6a856dd8a82313aadec1e52b795b6e0968518adb3041417c82eaadaf182c2eb56cbad962f72b6ac67f09615b4e2f38d68a3db1a6c8f656d18be217cc5b856cf8d521762b66c5f316d55b2e0ef8b7aad9330140f28c66ad8f1ddc12356c58f265332b2dd65b107d5b0e0ef8b82ad834fe437a56bf8bfa1b228d2c69b0a82122c8d286f286a70c7c1a98125062555e62439578ad7b133c2748a88a6cb1a0c9b255b9ab72164aa22c57d288947b63f290bf0916150425f914701ee47b2b5dc12d0625468e8d184bead730b2cb5bc0d709655a3eb47916aad6b045cb59d27f189d2136349884cad63148c5bf54ed8dee53b442956af8a46310a5f0c4cf09b62f82a31d12f28c549fe267927ead5b0ffc28056ab8d524c32b54c12d2a715a9e05684708f671ecc39456a5842a0912b51c7e510595a860d18e72ad3f596c3c4569dabd20282b4dc3ad075633529c1d3830ef95a6634d848b0a8246948a35697820e12faa12c70f284a59dc2a5569580e605a2b49c6510c0955660f29558ad2314c46a8568f822e058ab46d2fd228d5566aac8bb0ad17079414c8244ad13146c2689343216552ce26e80e1101244fc3ee94b2ad0f148c07088d6a60f4c1c2b25685834613449cd4bed8a6a2fb2543c5350a762a1aa52c1e5294a091ab41c52317cd592629196489a4b148c28d8d24ad03077c514474f8e9e201ab3fd54b16e159f68a8967ba61e0b1ab3cc78b0e9159de387842f08ce5092b3ac3c1074153f628d94fcace7117c2a554cf88e6533ab38c5e726094e0e16285e327054db6096936cacdf07945fc566d825a5842b35d255043959a61d6943529821662a4cd499058d599e0b181652ccb00d407956638bfe1df293fc69724fd4e3e04f828b271d5986233854aa71f1c449c7565f816e06d404e847ca7631a0c9d8554b8346552c36f565d87fe10eab2dd1350a054afe0d1939aa23b136495f911cac570044b15514fa29e50d2b2cc4c519c1595e69084cd19b559562368cdaaca714bc9b9c32929c94996070937324c94c8e2369322aa4f0ac4a93565185a60c42b27c5732c9b18dc2cf564b98561462b24c51b1a51591e0108025093159160468550ac87201442886f2ac83201442886f8ac7f0e9c88e563d8a4a33f2ae7c1172b9d58ee0709264ac73138cab156378852158294bc697252d58d62978708ac67068c1b24cf98a4633e2b04c5012c12141a891d12322794c5e0b18167015e01f267cc5250a3633e2947c68d0ae64c5a669c52519a54a169478793058a198c32e9284a6ab121c9aa56318c6e566a66ec4e519b958be2748a84ac5b0a641af44078aa21164203843aa6b3015402d808501264d6200ac057002a582ab15c02101e558a685590270ab642c2b13d60306214f969f290951506134469156258a3634aab11c0b722c9588629d85351a81587e08282eaac3b1a0c402561b88be11849d95609822e5822b0cc4f70959585e27b84b29857117c2a84a4b9496291c2688c2a9497139c2668a4aa59b12b437192ccac2b585462d853118a5585629d85351891584e27484cf14955836b068b50ac230c7cafa83132c1f060c0b1560d8bda318a8d6c6832359582e189831500b2580ab04c52f2a45581e02b80590629581623390eea12b13a426784e514d5405e042808f036a4dba809d013212a157c80b50138ab2155c809560385820b0c013560180ae01540b355ff9fe20d7481b55fd825a0c7cae655fba3f20e2289fc689227d548ea9195ecabf30cfc1c355f7899e13a454555f582c6059c05781b4a51f20e494755f3888257c6059847eabdf0c4430c8680abdb1c4419f8708a57b14c495e90b2abd7)))) (q (q (ReplayFast.packedGroup 6 0xf635380f9007a06cc04c80950aa2094c0be8087110e06d40d182f9201d06ce351803d0d4e28320bec99104a61a7c4ca853b12f100f607c803d12f203e401e88890a761a9c4ca403d911200f435389c6807b24b4444852f01f219dc28a8117007a06742978691227a20bc3cb878b02fa14ec33b86a711624aec0d9971882fb19dc451978d02f900f6444852f125a1a4489e88390f6203e41b08329007a149c42c88a38cee2774196817c90b32224496853b0d2244f441787970f1614bc02380450d4e0bac45881b39206237a0bec8a32576253201ec691227a20e43d88365106e200c2b580ad007a0d84137817d089219dc297882f0eb61e5c42c8515022e03f438c9089036622b4940842d1afe5462844c6a70cee14bc348913d10721ec41b0836504de05f422480ad007a20bc3ad879710b2020c8f4878b0cee14bc95d826f02fa0ca4023804505d6422419b8903234221249434859a5062162a6ec5251009240e3368677257625a428a91a12e42045c0ec81e311fe4a1c4fa83250c7208544818260a85f02b41b2448d8176123425f48899112025407c86ab008e005c42689e386525b624eec6a713a9222607c8087012a06d404c86a7132a154444489a1834639d24afc12d124f0c7c18940f98d222684493942f0d4e257ca6e80f913aa278c444851b091642f493f882f105a20dc08b878b0fca200c25f8565020e54e48a9896881f353744af942f124e26844e78881109a430413e835b0d22277485e88371006459c41687e5105e1e2c28d848b24fe159425f80f9020e454c8ea57bf87fe187aa6ed7bb1341257e4d097bb0132025435385510cee5efc4d08691002e002c89e882f0f16257c95d94dc92bf257c49386772b16454abe0c7972f195efe04c80950d4e1544a1789a10d5613d477d57bd823245aaa71c0491dda16d4781542f8d4e538a42dc677285e144a42cc85928de4aec42d57bb899e13a443c578d85660c0ab84c4e92f19249e3538926a8f3121425e49279236026404a80490aa224dc29d8eed123624dc29d89a1099e249c48d89370a76011c04c80950aa23a8a493d4790d52249aa3cc5b528f150e65068099012a15444e994391382005c005888701e613d40708f9a938f5c2429d8535138d5ee607e8998af6f222429d887893431a8c5014999933214ec4d04a0d941a14ec4e943018f2e0c02880d1012875563e29184db2b1d5ed60838e76af6719f433a82f0af631b5c1598720af5f1e2c36b82b32bca1c82bd6ce950b6a3b22bd5c82f2f531f6c4f55289863a4a22bd3c6392f4b509c2d257a3a526089cac852938c6a4a4aa1cd439098a2702bd0c5d32e2947c60ba91f0abf31c44afc577580ee499aabac5232ae9571e31d9480a5ab0c7496a52c5814a4b129dbc633276d557631c9774a9cf1a24a734787807e1e1a3b3c16f0ecd000e01f800284830904aae549fa93e454a120c6d9047e0904ae3555d900a20243d5912f2aba0d92a84c6852a114bee2b092fb228d5e7e15182a101415e7628f8808af3718a4404579981b6454abcbc6a50ca61c1abcac0e522a558fe294963eaf2702dc8ce5791a2c644c68989152af1f0accbc6c0db27115e2e1429334af130d241a380a0abf30c6cafc567bacf65cd2bc3c19d0a4e1592a48c06b29215e1631082870bc15e0e02a805b08815cc602b805b0a31490677197311df94476291911ca407015c02a8085011e480a3c6c2b3065a1e3200ac31f00ae0164047809124820052bc0c5770b3d5dfe0838e3e8ba31744340577d83220d62669c52319a55dee35485dcae5f580cb9757798a4a4d92bbbc48f092645ba957d2af030606240b2572fae5e009abbac57903ce1682bb9c0c902cd523e045948eaee305fc8b7576f82d205940629324ac17009c094960aaedb015c8b78095004d5dae29d8846aed314945a25143865a450c8d042dd85ba1a02a05ce6b281638b2bb3c2b32e9d5d9617c9080aec7062c0b041e183c24682b99c1dd2e654af628d92bcaec31b5c60c575f892212c2baec65d228d5d6e0c1971b03695d6602b8059062d5d5e3728168a7430cb4b16505b8a46149467f502ba0b64e8481557558a9e40bcba9c19106255d462918b86ae9f0cb4181574d8a4615aaba5c08501220a9263bc1dd18ed5bce09596f2ae93154428b574781ae56caba2c27f050a1882ba1c67d0b3d5d060c4916ea4eb008493a573f9c625cf6723973b820e39cab9cc39d082d47968f282f08edf15d43b75737891e586291cc5350a76350a3c6c78d05891d5e1468204817b02f491c875723e15cd61968360ae6758b498791a0ae630f64775572f81d65cb60949610ae571aa4b8b868098ef30948d08c76ae53068c8a253238a4a4c8ab93c1dd29155c2eb858e7eae4b0a64121572383ba083ab90c1dd23415c7e178971d819e1a02b8dc08b01120d621eec3dd1d915c5e15e9716ae33011c04b96f6ae175c2c75a476f8ede1882b8bc2bf004d11e622c8478ae2b0a3c1025713a0ce425c17e8fe8a1831a4c86057118a4a11b42b5570f825614628dec32d228e46f4182570d831a0d62b85c2071d295c264f1853113a95c1e85a802701d612ba67bc52f28fd337667b84db19b95c1603b843eae0719fc176528d8d124a3267bccf709b234f2b80c32d0601595e9f0965695272a4cb7fc531151d5bf60c782eaadf7) (q (ReplayFast.packedGroup 6 0x17b42f98d6092f335942f48d6892e717d46b249699c7e042c76049659d16042c71d4959840a0b6c0e7494dade203ba4a3d0fd24e124f61918164926f4d14116493383120c3492e492d89f604d248dd345223d2426355860a91ff23fc72f490382de3e8247fc10b1c6d23b65d691531779237e0c5813291935dfc71548b180a2013c78847b98f721cc2456ca1f03462be2451c5730bf21682444d5f50302058a443c45d072e0872440c8810346067450d488194ba066457a487b90f629940cc8afc90f7068c0ce8a248f830a148fb90e08c871f04321487988a6112c2b040478c62011a43ac40f0a3121b643686592b7121b6add86ae90d3039429594b490cb14c497047258e4a21ca40fc6e328451dce293939a8c8b133ca76458f8d0a4d3c32c86572a1515a631992f689731054289441d8f264682202c5d307f10dce341852d28f50da621a92ee84a71df4261880527361eac10dc52f26e60d820d9c4c92f564ac207ec63327a903ee0bf8057016e460a07cc63b054d00060568277088a013c00087350f96207c8c68403080a190c322821b083a107c27f869905fa1c9a000c7730e7a000410c409982a604d204bc05900aa097c45b4095872e4c842bd821c810f08b40ea861e80930dcc1b486ec805700ac93780fa808f15d43104045af821eaa005c00b139d00f68a98031a6e2378a00bc3292c69002e0228095013200c42a5852f04a6025c01e8087036a002c27a848f270e005c4848991036624f200bc095008e005c0d18049126642f441c87b113c60d82024c095008e005c0248965056612c406b89e32cf9012685e88390f62278c8a84045812a0264018854b0a5e094c04b803d010e06d407c800b80164e1c25c400b808a005c00584d12e7e4bcc079403d806214bc04a80990a96025c0248253125a4e1c25c803d008e01141a282f50cfe15a44b290bd105e1f6c95c80fd128d15a69c384b9007a011c022834505ea19cc38888790ad24bcc4e0456989a2011485e873f105e035cb9e80e10f164b7ca0391a11192078c0ee86ed137218e447644b990ca221c25c8868809300c42978253012a02642a58097009203e64328887270e1a5c07c8868809324b404a80990062152c297825309ea123c04b803d009203f60238045270e0d144b282f5217a0ac4417878b29a1012604a80990062152c297825309ea123c04b871103661b5c34794df002e002c25880d701de454c191912f0dda18a440485250c6626ba018c09726d2025c01888810b1e14c407e8095010e06d443a80490aaa068c2b4897f270e24f4a00897309de21b243cc523280121b60d98990809300c40438095036a01244368087012a06d40228e3890eb011448481a31c72068c024886d897639ba2c7c4d1012a021c43a858f26d224240da81a310d921d69b484d10a6202540438045002e002c0da973f01de03cc43681a3127a517c4bf486d80920114436458f89a202540438049008a163c9b481b52e7a1cfc4c881a310db3e9425d901c8e7f1a5c487458f8b1e45644c6458f812a021c1ad81b52d4112e615986d70d12133c34b8873121e20bc06b878b0fb64b7c8d0887503b2148c242929713d6209c314858f0ada169443d41b38d2e03e626186ab121e13d4074c0d725b100c604b8095010e011412980f9110e2194267869710e64da49c3882f105a20dc0da886d10d21e2c3f28803121e4684bc3848d0062423427a849b01d21cfc3a18e7501f6392207cc253012e025404381b326d203e44c841b38366134434b8095010e4da49c381b51c66035c48789a1127906ce04a808726d2242407cc1b51341025e49684b9007a06cc07c89cf012e130c439882d217e20bc3c586970d5602540248047008a005c27a84f705f24c3443c853b0dee4304194863d05ea383433e85e11112256243cc8df12d227fc8d0972103c623fc4fa85b18c724ed225cc03d036603e44e78097098621cc417878b0d2e1aac04c80950aa2011c00b84f505f24c3425c88df12d2243c8d0972101ae07640f188ff2f4e27d225cc4c310e620b485f86970d06011c02286d30a761bdc86083290c7a0bd415894e30092011c02290571f4e16c425c8720812f130c04b86970d5602540238045002e21e427a930d05e225a433f8889ab16243a43cc873105a42fc0238045232a1bda04bc097008e011445196f68ac715ec94940f9836622244e9825301f25ee400b800b09de03ca07cc88910f222244e98253123606cc07c80e1120626ca07cc88913a6094c4e3891b13aa026404a8551007a094c04a808701f20bdc4bc81b50346389207cc095008e011400b856305d60bc407c930d065219fc82a8515022e4b2c1814889911224cc49b853b04a5222645888890366026404a8551007a22b45069439129a38cc02380451da20db4b6a82f4929b025404381b51c6522b604c80950aa2021c12989c70a7622b40da8995034603f44cc8e2509de03844e148ad84a614ec023804505ee0bc433f88ad0f321f7495c84b1138522c60d98017001603cc4588a0d120713bcbdc48b184a6280a456c047008a0bac17883290cfe0aec28a8969022e5e32451c2bb05e1222644397b704a506ce0d98a0890b3148ca9541b3813202542a894e1282903e604a8047002e0acc9869054807b1a8c01e97bb007a03e44e9417da7f25cd207cc4d1110d) (ReplayFast.packedGroup 6 0x1a5c9ca48a1890a132425148979e3a2662449c0db1b8d07ce9b881f313dd21c6292851b134d07ce9ad81f290d70be417748678a62211a0f9c1f3140d085e049808f00b6015cba441f3842e024c00f81f304390bfe372901683e7024c00f82170792178c9d3801b001a07cc89584ef0dca405c07784b283e707cc047808500aa006c0068057036a03cc0b082ff0a4e148c45042ff921a21c40478085036a003400d80f300aa015c0b08867112e246443582b31126067478282ff1ee521ae48389511296550c435489780aa015c0b086d71b66367c6da8141112d2436314923290e324344be887112ee50044a04919811e02140da805500ae003400d80f302c2219c89f891f1232378c34392e48a871264abf41f383e6256c47e41f3845e024404282ab118a08bc006801d0dd64ed40f9854293070c6cbac495b8c6a48ca4abc63b21b124ee89b8506925319e433e85d691ef149ca9648f5a46a188a471c2b32cf52376156938491ab065c06d8f7e889b024c04788770a9507d622681f4842f4dc410b48d38c6e5e0a462c2bb2eb122fe02c80570576443245ed1ab234122de79289948ff33aec2d78e928a87015402c82f39d520bcc70782311c290bce11982371cf90a9633c944a842f016402b82a5042e0d3cab94217854a24ec70d87f928ea16ac2d786ef012201540068059003a015c2f19115040a07c473c8e911ca2384475381bd046e150c74b91f105e6085a2a1c6ef05aa1c0c71e85431d451fe6048800d00b2007402b85e313ce27f44ad93a71316081446a81f11252078c8d08e4f1cf639e43c582fd0416487a152c93b0122023c2f182a50ff227f4500895b274e0d644c5832d0122003400e820511aa07c474b82091d011fe6152893b1c36178c2d787f90bd22374048808f003a4e9c1ac820511c622fc4628e968ff30244047801d13e227e44ab93a706b2261c19682051d2d0a9649d8e1b0122003402c801d00ae0aec88681f3054a16bc3fc88f511a6081473c47f99c3616bc006801d03e624ec2f48091003a081445e88b703ca39e2152c00d003a016402b82bb221a07cc5268091010a279c49488f703ca081446a82a5130639e22a1c0571ca205cc02d8e9d072a113425d84ff0a861fe43de83bd07b23a624b6c0930122016c02c939092771aa42f193d90bc65204915893b05a6024c048805b00b2178c91a86e30d96281a49dd481140e015c02c95730bc64e9c0478085001a00740f88e19127623144ab88bf10d6241c4a081e3036a068c73248c5801a00740f8805900ae0cb44c3890d1d5a231249dc00d003a07c402c805713f225b4471893b1d5b078ca6f4e19801a00740f8805900aa38647568e81046e53847408091010a08341568eb6a9c3024404282ad012d537e72782fd1cf552d602c805729130c6c18a54818bc63922754ce131cf608ec7544e498d4a15ec7244e1b940e01540488085001a016400e85e3274e07c47428e1b1d5f0ab412f4e1b80aa386c02c8eaf046e5d2c45b820d1d7551d64f885e911b950e627784b2a84f17cc0f19105234d5056a1395c2a80f146446f8512a70f1b74721c5f31c8547a619291e8a6e715d4011822705864a4c916910d08c204c420b537180b2016c916534f8c7252029a2c227063a4b5413380b100f54c862bc81e72b854bbe19696c12e6935ee3468d7aa5c3118490b52dd8a5e4b0a95cc80d252f266c3338594a4df18ac43641c3a3f617620ddc1bb03860b128c1cd3103c62e1255bcb2303c62ada6c6c45f08ce187a6bdc25503d926ce33382c48e3f26cc346868f0e3e2cc24d9c68d0d1e55da397c68d0d16182a38fc1e317c9037e0ef8ba680c32a2c274810d0d161a3c8c184dd188a037c8d18d7d06b61a3c3458c450d1a34c45c281e30dd2362c6c0836d06f63634030815123a635ec4d98d8480c3361c137868d0d1e1a2c6228d31170a078c6c081ed045e04f46b980a500c21c7c39751a38d160be46c55183a346460a8f4d79f2d393c1e3168f06a3471a2c27180e101ba2b7a677ccef1a6146566778cd8953329440f28a98a3071a2c3478c451506036c58951259626038456f50fb89c62a22846c0b102d12a4e33880932e62152a543ca871525422635482f4a0e318d482bc57b0c4141560f18fda9f4f0c3c3ba95ee9f4b15ec7d0c6470c413e1634790d89ef71a3c7bbc2ed05e20634b8f81049e130cfc1c240f58a3203d42894f0783ca21b2752d2dd28b939d634082df0bc1397e111910c9c93191c2eb4e4383c621b271bc6471b51168631c85a09c67119cbc54e0d891e4b0a6bfc64727652e86207947496a7119c22f87a295fb062cba94af98d4a191c2ec4af59d4a3a3a1b7c6c506dd299601f80431c85297637581648033009400e801900220c7cb134a25838a49c2506c6930c5a56f2504c5352715280e34b8531224927fe242869b0dee14ec26291a293eb2eec5d081e31655278e301897920e12776aa4831693ab18d41138315062219f406880a30c49274e01c90fb01de04c418949cf8d0e1a2452449c78c6e169a4e1c435006a4b9a4e0c05905165e4a4dcc6772e0526ce10a811705fa0c5464449af88ae0f3a4d0ccc1291235424cac9951e0d26667848f7b02823e224cacf8502823dda4bcc97f12f22e6a4c8cb9516a6079459d498d83ba077c62f497f92fe2e4c2f28b9892ff))) (q (ReplayFast.packedGroup 6 0x3b76a408edd07c23ba2bfbc6750cfa57aabfac0ed01d65112752c525075a136c75257f389d252348b3565d8ac21404235965ca8bf14bca2f57f18a764beabf7c63b27a95d262c28602ab1f06ac1c651a98e225d22246d1a910e5069e242869709b6148c89e958f105e20b441b87db0fca200c45089eb097e12342b0803302da041c07380ab0e82069a9d4c5fd27515fb627792f2afd743a422c80890aa11dc60c28770afd30aecb36556ba8a655ac8a257e78402075abf2d3f9228d5f8e08280c3019e12babf0c63b1f095f7e2b995c2afbb5dbc13455698a5255a2a3dc68328f55f6e31d929a9f5b1a347d654658a560374a3288a0afb317e49d341cb8396166c93857d781ca14ac0a357cb8b264e04be5440b88161102beac45b08fd432e02f852d21960922be9c1dd03be3172be8c6470f46189c31a828699b30c7c096931699af1a143438cd894d7189430f84df85161952269ca6b09a6137a535ca6b09ae138c66b4a6b94d21324535519980a24662be7c0b503695f3611581d6af970acc16457c9aaa24c12be3c2ef05e20a3400355bd8ade56f2959c68725655d26ba48708a35f1a0c8d757c3867e5d24af64f058c623c12784c1e310491ee6388831b1e110ec601783b10f72018a412c689104a1b7c40887932f855f1631681e5101a1e2cbe1c9b30b254e362b68659271a1882426d2e50cf621d22aac32d27624ac442688390aaa1ec4b9a56878d125a1abe0cf7525615eee42b9146a967148c34494b2af7346042ec57b7899e21cabd0c4c526b55e4e19686f6ad375a6c66d83a919f9565e2929596af170fc423b577f83221c0cbacc4670aa15d4e221841695e7036c0708af28cd715bc34e866aa82f0acca0b574b881e03d203cc57525ca18dc78293b7006e093c03c45e58bca1a543c157498e220e1c1c28e330e0d5cf609981390316144ab98c05d046640aa016c02d005e3a0ab8ed255079148ee045923a80ff02bc03f571988aa105a99ec09d26795c160b2803502c55c0e01c803702cd07d602981f48b23202432f8590aa1f0c74113937328e2543ab7bc63529d55b960628134adab03140bf8134ada702bc01a807aabd749541e653078a6a4c1a9a1c56529361402675c51b0a6a4d0c28145f1abd634322f3c5e70bde2e4a2f5cceb2da617c42f58d60ada75b4c6b251b58c6646d2b60c025045a0a2c558557383c655cc165569d89b64a2ab44c58325c9399e7328e69040e399ab3dc30d0a1958d631a8227063a099a9dfc80d0f164efc2c9562583c60acc3c155ef867e59daadec3ad2875434632f90d0aae74e042ca41118d6604443a68836a84355cca108310ab77008c00980eeab7356e406e80e115b956e658880db1885348e2748d22a667016c22f9332a06314c4b444f51a0623d4479782311e8d562e59280db18cd3dc601f80431ee1348e26884dd1a4555de686862b1aa95526b108d5caa87062cb39552d831645baa76c32302d1538e15d931ca9c319dc33f82eea9bf5c543105481a8263baaa3ac57b0aea1802960c6a31b473f041774da19b42368c960447b8c7611eaa25c463265d50b605c90e88ef7090c3bd82c498570aec61553d98c721692615c31f18554e563189242a72302a43c0535b890a0eb429484a098574aecb6d8afd18554cbe0c88550a65318d41138624a5cb103c923407980f202cc89452b58a465892936c0b300f1487e0398440a36f0c7c8b4519d8c765c128c1d2390de5460633e867505d9458e7e09572a27703c4a054099818a026282ec3230711340e27f8d02a06340c482e8237207540c611d8233206133ae675913b19e5443632a84610c4943667fd8e089fe7015418f8ff29ff702c4125932e9fe701ccb054f2588123c7631987a29973133c26d8cb8800f073c10240058d52175a001c44702da042c1ed84b700060014003400382160f6c0b684b700050efe22383d5077d3c162ba85a49cf702dc22d8e7a9d6f18d48844ead8c6a09a274bc0b91d2d3aa606880d30ba13a9e24984b08bab1c0434045d18b9a175434045cb8b961742751c2bd2b2a568a74cc28501420ab4233936885bb0afc06782dc9d2f0a148ce400380060ef207fc10b01fd3a4604e808908fd3a061cc84b09cf70fc423f4e4f8a164c9a70dc0b524150e4e222839308053866066971c9c2b00941e44df3a1722e6a6d9d2cb2f19367e192806b02d12da6b16930f2bc12bd62af85571fe52ae62ad8ffa94a718b43158bde934f0c744d34a3b93322a12515ca2b14762b0c0708ab89477036c06e8ba6945728ec50880e514692126054884894531194bd085d3004a087207fc16d096e03fa3c3c0bb0f0d283e27a8df2940328a451680e5141d27f6345868f13fa13142678c4493fb1a34345868f098a133c8c149f997022e542648b8893e3119410e49efa36e11c2003d1810006001c1de49e79da63a541048e7e934f44340c483108ff35b947694145929624549948145041638f49368e10828b23243fc8e15028a287a48ac9151ced2666a518a5315c1262eba181ec930f262c4c34995890e4ad4280498b83460664554498794560674507497d830a06d24a5ce2b129638d24bbc0d10265252e1058e2892832bd44a58941129639f24a8cb41165a2da24a5caf5041a08247494941841639e248fc62f048d24660d1942d0ac924360ce9162920f) (q (ReplayFast.packedGroup 6 0x5f0c3dc95f90cf24cd4114984699c7624419f989b0e2213dc5388e0519c618c430090e32791338e6b8989106361c443764a7194e2338ac4dd891067e626c38886a52791626e2f193a731220c6c38885eb0d1a626631886ec90b7624442d98978daa339a42dc85b2bd9625632393c0b127038426e8c2998520b1ac48c6d718f1455e8ab856aaee7088c03b9773073a499abb9c00b063e582c013830d2ee5623ebb88168a1ab1b5486a447182b203bc07880c90959112621580a724be1cc43eb844908d63b74238588d801618d4c2682272652188c33e89a71d2d51ce05a9472ad9f0804b6751fb817247ea70cce190209622e24292b2b11318acbce588781c2243a81fcfef2082156c81f5885840e360ac41c6350c416206190987f8c6a1bb2c3ec6d5235d61ee7338969021625941038e3ca26f0ca489b53f7863e4fdac3cc32912bd61de27d8416b0eb18e47c2579d8daa5e72c39c4cf091961c62b79572b0d70c9403b863b04d13a963158ea48e4b1324392852b30d54406315856f220161be2bd8647297961b68da867b258561ae26489eaadeb06acb7a586984560c5ac33c2bb25910c3e340830f126d5f0e18d833f2c0e5f0aa3ac6a528ea191c9e092270bc15b46bc491a8aa3b187c312828b126d52ae63c846d190150a631b9428a59b547416386630cd252aa890c5ff09de4b343644f298dba51020a1c67709de44820a0cf29028605047c34f299c1204fc794547d8dca058a4b9c05728f917de4b996d119da17dc5c9497399e625cc5cd50ada052157c8564f2d84623cb278cc04d00a63c62c32c50b08be5ce2a71d4e330c750848b7586182325a62c2fc4c91a7547c66038299199d340e20d8d028f3f0a64602475180a201340298f4082eb42d4258412182ea47c417e879f0ea20482c2ec68130b7125c24a8026b0b30f0c75480268ecf014c3b356cd99925b346665857a49a027cc1f58558bfe4e52c29c5752d3e29aac28d32908c24a4ac27c03703e1601654f958b1946333463398051add329e36986d7194d13ae85c84eaa51b351429d8d669f6f18ac9464fa39962067457f4f9f8d4e1a02481c1c104e608620bcc6350b060894310416b82d605cc0b681791f6d05ae481816b02ea3e8a481c9031f3d613618e82272185612e2928527160951b602c946cb0930f4c238497783120c2c4bb582b8ade078cc154ce58a6a14c46724f759eea1ab2c23c33f308b0c6c1885559a3be0bd2811d5592046155cb1455598ab258a2a98d55916aa077c0f18bb0960f54c42958529160d610eadc8a2101ca293a309c67b0c261462892c6072249610626e8d3cb07f02e423f4a71a12a13445384f3f80a2013479f583d8e220cfc82e51aba356084aad7c6892b5e0532c1dc227008d338e84a8a8d09ce338ac1cc6790cfa1762c1bc62d0c562f6aad5c1e3131217a4ad5583583b24682c19c325164960c61aa9796b05f5c742f053278cf6123c2489326b05b124c077582b8bd21652c14c4ad0cf6570a022c1170089609e3c89152a26f1a6429a914698531e2cc0e490d81b624320dec1bd233113666148a4709b22922609c6d50dae304a614c4e709ba30a2181c7970fe20c0c334881aa26344dc869490da2622432b3cc19901b6454cb3c84e702294b16ba2924ca313137426c8a16a2bf457c8a95187a58a461c8c447bf8d061efa430c365239e1eac32e8860b04b1c24401852f2f0d608e32387a2b043199c2db581f8d2a17b4357530b8bf64c2a58ac32d162960763ff87ab0346454400b8564808b01141b0581b95f6308c06d8a62b033118420b4e21821638828d9c29106b12c561b091b3234d28ee102934b0502097a4ccc99914762c5406d8c46b02f006c077581583c62492c09cc810c56326abebc11901ca5f5ab4fc64b0f454f4608c969f22a531969828c64a547538414693d0a24b17ac8474a838a42051c3ae8759225e44d49e64a5186c21eac3d6878b10624a8a511ca23224a037406d8c4494472a0c51180e514a15d76196975d2e9d60462938ae2ab17562c54f580f833a5cd2c06d0bf2671602e33e97c6b01306743b953578a5603949ab58078a4634eac02c19711c5340633e85e096132c246748d00afaf44c4beb5803990e2bac0728c16b003298c0ce8a20a7fb4ff459257ff83b251dabfec13f2e694b1e08b92c6a64f191c99357fb8916150425e56a38d2e122c29886ad2d4612f2bfcc69719c15fde91c8d5eafa315ecbe855698c5655a2001c0ab0005555e34d9556932b14744ca49d5863a2752af4c3232bd141562f99054ad4f112cb53409588ba0252a48c32329214e3e04d938e829714ac0a552818a4e4a021c9c41b07255f5633797f6aeab02e4bea573b88c61e82b8fc181231d47f602a91fc95f315ec57c4a93811e2a4a1b4c45506d1005600f8014ada70564b6956d5829e5b52458c04d116104ee0c3813aa18f00e4863566988be5d52b05c31f2c15568e15f971ea50b1a24942551d8d0e5472218c62b0861520e35094828ecf02a43b340bd82ea02f2aa1c62b2cd1519e3169466a94b18b4a52538f868e4e3a084c1092e7500560068014a6ab14749aa5537857a568a674c52b2a6d337e66f853b19d151ae30f862508ca51aaa40c50f2a85455601c9154a8274bcc078540f807254049925403814a500a9e8c67727a13b7676e940f2825) (ReplayFast.packedGroup 6 0xc8c669868f0e221bb4b00839502d2058c0398437001612c4010841b8a1a2be21caccd321320ec40d48395091e32a21cac4b119a50d264a08b7080030ec484c915919a642641d8800106460db49b780ed01d61a7c388868f0dda12ac1ca893d08360e1c1a39741084a52043818545069224dc6b88626884b1a7c38893b30c1e2be220dd09905ee0ec21caccd300020db4076909906461a3c3888d030dd90db61ca909907621a7c66981a903560c8c226836d068a46a20b9c173084a108420d8f52884b41e42158f5486db0db421796770c9e02821cad09907620d14a7241739eae420c212907a80030ec484c832319a612c424784930002058c286974129c90006669909907620c8c2588493091e112433d84772c021c4434786ed035606a48ec9771284a0d1c1b683712cb2586c7668dc722321c0c5328173045e09440008e4082e701f43138011045900066c48ed51d9239547658eab1d6a0e540b980009b8f4454b4993b29a074c44c2c4ca9868a50921d8d0990646334c34787110dda18cc1d84af9af421c22488d23d07111126c4781668763334c84c84490e22585c23b813d093613dc538982f0cee19fc24784911952244457c85eb0c020f3485590a3213a429c7b4841b0722029c1d84af995f25f44a3a491199a629c427b80ed01d64264347871108ee054cb69807d01120234082971d0a96625480c85eb0c0242ac7d890a3214e3fa468190b088931a9c669973719a65aec07580d7045e11dc84c83230d1e1c443768629305e19ec24884ab14e2616c4888449127a5d04286870888931c440d58449133f1c24b02870688931c441b696590892118c38196d72249112638295dd0ca21122488c99f122221c46e344498bd6180484e90ab1ed21124858585b99a64264191868f0e221bb4b69825930b30d1482e582fac32334abd0d29d2e815aeeb0b8cd2ab5f0c7c15d834f06a65aeca125099af42334cad78ced196229bc5e9958f2132146c2928ce726da335284cc68521314db6207936cab5f5e8418f95aeafeb0764be1c0d72a8121ae15d834f2b9a3f0443557a1996233b4bd0870f19a61a3c63c8c2d14de068cbe1895717a607948d0878b0f5645145b857c38d0a1a7c38782c32b223354670852509a22014c0e4e05881e3812501c51b14055e862fb8a7109ee334c25980d718f233cc4b78c2ca9fb068ca7e554191725504c354da1864a3682908d21104c122267e08888af3f130c25656618cf619fcc17560f8312583aaf6c33f0e2257b4b30870682eb1dccb2988f68017002c0ba546d801651b24b9c00b12e55b4600596d0af13002cc2e578580166162b97c00b30b55cae00597c2a2ab002c8aa546b801651aab8bc00b2fe946a600591a8a81f002ca07533380164ccaa22c00b28893fce0058ff2a30b002c8c24e9780163a5a74cc00b1d3147a600591e8ae0f002cb9552a580164a92a80c00b2a01270600589c0ac4f002cb13567f80165e7ab2cc00b2f1103ee00580fa9c67002c719560b8016582ab01c00b2e5d0cf6005833ca99f002cb83543b80165c5a9f2c00b299d49de0059602a403002c90051178016445a939c00b24ed48260059272a40f002c90350f5801643d285ac00b2411028600580a0804f002c0134cd7801642d2669ccdb27ca1c3c345943b19ae334c2918ced15fe30b4b2c958f2fb65642b2cc0e5058621043f08de319c150fea1f93eea8bb065c1b24cd3a7ca1c3c345943b19ae0b0c07e8cd319da5644a2e8cd4abf33c245b855d1869e572c308842e94cf0eb453355199ae24a4a246c53109194f969f28cf315fe33a461653e599c250ec676831f0a464f94ad7958ea7cb4f9467986970586546461655af844e572aac8c62b19a9563e3168bd2883b107440a55698ec61782a1dccdb18f2148ca1d5099858659fa80cd0192131517640487dd2f423382a1dcce114de500461653c98c7644229cbc00b00ee22e4726977501f6059a9c0c35f042a0a549d65375858646b299ac63b29d53a9629483ad1d4a196432d939728754b4eab4945ca48b26249c09452a44b0c9403b977502ce0ffcae852158af65e12871c3230ad13e863198fa09c0b18ccc114da18c7601dc1334caf8c8e33c21a4c00b23520d24b68979f2b1d2be67248af90a9a5f42654c6772e7261949224c298d2a46ba613c2272b224ca260dc61d062d2bbe9e784b095a300d42584081810200dc7824a57ae8a4732161c6d3058633d250bca17061a21d250bc633081e4b94311857b244924ce9618ba10cf624ca161ca170586596466d4a178586336c90a8a16948f10bc30883149267103c97289330a2d285e36d86630cc22bfc61680e526e912e6005985b0972009a161d897091e0b0c25847b9863e4b4a18ccd710d010b0ec4b8e050d3e1c3c06b87b931221b6c36c90e3098648540d882c3007200d478293b72c6a2f4c18c8a4718362bbc6578ca900be066450b4a478db61b645238ad1184e017c0cb8da0948f1b6c3318c28942f0794ad743198db61b6450b42c3b12e381490a98910d3e123c34782c30d0203bc09885190c3a0d3c18c4a1794ae285c5368a67148e017c0f2819d2b5d0b0e16180eea42b625cafe9890a1c74bccc4b4e05ae6e625a6b8c00b2429338e323856290b70d4432787068f731b54673885b312215143dc82f719c51ee6005833f296a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd2c2cc0f11c1150d6a1a8c5697c714a428f8be2b07b0c947d64c4d8d2e1a54626582f93e248c43825815808e48b43268416adaf4d2cb6b57cbb0060b2a2f6cb830bda34d2be0c82f2f7321cc62757af8d4e55649b457a9819e0bbabd1c69718795e8601b803902d15dc60ee8be6a17b178c31b9429138e03ac85e574b81ae002aba0ccb50c5e2f32b1ec5232c795cdeb2694292c8b19d433e867b0d1a5f1c061810501360634b2256978046004c8b886392d2d5b5e102828104c15b3605a82a8ad77148c5c1521d8116027c23e45878b0e178c9ca4b7d89b62df21b3c3672439169e00785a7217b178cbc0868d03e6167c33d86752179537e9a594dead2f07cc2f19693a54a167ab22c579040a4602b02c19d115954ce0ce9710a36706248d951c9aa6609922d3c5e30b4d43ee8e490fb1a3d57e606b875cabdf0cb4a7d4d278a36148c693475d8eba4fdaa6ec62b29b957b6a708006ab2306a41c34087810e188aac7c0892c8955a635584f6a40b1aa417682ef0406040c90255638d1e123c3404c3b8a4a30eaaaac68f19ae5c1aa91d7a910a1540e1e184990ba12df62678b7c96132c2461d54b586aa0282a3ac03504d150b61a5834d014150462a8818b0a314f4e33d9717095d4f4624884aca78b0984c278264a27b1a4c28d8535224542f68aa84b0949352ec52484d71879427622b971c91270644050475daaaa21f22c3c6ab0b0e25e22c5d36908ce36a2246c51b0919161e3ae85f30d56161cafb8b8b1462149c34b930901b6224c2c595028b0f1d742f986ab15662e2c51890bd213a2e0c98484cf0d2e17cc89e882d217e38dc5ce86f70652161c5b1953927ee045c93f8b908b0f133c34b913d105a20bc34197c10b0e5eba0d3c53b034d42f63ae85f30d5228c426786970d5607ccb6690bd034620dc401886517224f145c1868f091e4b6406b971726121a041589388a78b1d742f98a31213b1aac267909d26114e4636b9508a6eb19fc987d2a728754ade2459262a19718bc86552638a424f4291ec52130c1472626b84c914fd464e29592b6a2bf1aa414182852f7143068d0930f237d2e3e3588d89171e5aa45b050ab8826144a853c2bb063e57341a7897f9f820bd2487c2012ef51d7662e8b9312fe1d742f18d450d2e133c85397b7193620bc41688370dae0acc487878b0fca200c16280d72bc207641068bfd2156332454b8d891a5e1a3c860928d25b23554245969710c943069e491091a2218a4bbc50ab864a5edc41c87b1105a42fc64d86d7099e1a5cbc991cf06be55046b3819306523444bbc8629304639241d893d302c5429e15d831f214e57344938d6706521912853c117025a49fc6aa509d8a46558a329c6530ca2028283cc0eb00153fbe292852319f51d76590852720f231747f791c92a72045c54b84e901b606640a3875d0e9604527f7c97f0d5241e415d8fef0672368ca9c4fef964231745c98cc9033a2a5c0d884e901b63e044308829041a3fba83ccb21193631741598d450d2e41e284cc3430141420e29d84cf218141ee4019166a0f35c2454b5019a8761a027d1c31d2f453d5e9068b709ea709c49c84eab882a187a6e3c3251b5f01dc0b24d8989c6621a681c5352821338eac78cec99a7192432580a0995f19249ed845d0f4532a6ab487a296df099487e984e96b31a149b14b43834655aa57cc62d2a95259606d915e926f1a3c86b448d899e12320bad3c50a0d00060ba89650d3e00044ce8ced15fe29bc616893701b60bdc1a28da9274e5cac8d485e318f20c845e981e52f9615bc6574965800225942938afe948f035caf3496599da24dc0008cf315fe2594616493782ea563c190893692cb29bc44984d719c124de0ba871119a618a48b44175926e05d40008cd305862594387877d0bc633b457f8af90a4e57e46164965926e05d400081b119da2bfc6798fa314de13a4523958f19c617ac3009026926f32c40ba800119a60b0c63c8ced14de2bfc6168527121a0acc06d8ce7227e123c96f974b2b2105d66588cd3126e33b427b870f15f2000434284c3058625947d1817495f318a4ac78a65863a45a2523c52719e617dc9ba496580022bfa49bc4c300021a9c49b8ced19622bfc3878c7914de30b45b88527302a607249bc4c30bee33b463c8cf30d6620bc3c58c2d13122dc2488c64715620f2472444378b8616ec7bd43b18d4a191c386436d811a02740d64001a132000466987110d1e03f4669909900020db41d8983d06461a3c38886ed25e612cc0769311127a049435395ec87634bcc19f8711035606a41d8814f2a4636bca44867928da1c1a1d8c4af0cee57b21b6d09900020cfc1918cd30d1e1c4437684f72bde10bca72836d307a094414282a9148e0224096942484a360f419f94b504a224f41cac1252cfd0db60d581a921de51b4096948884a30cfc12c8251307a0544a444001a1320ec40009158869325947324001876242646698001266a1a7c19187110d1e0e5407684ab23262f4c1b68349127a045c4889481087a50b482e838d06521b1c1698941086d24469b49098886f2dbc5a18b5903ca208a1a4d09907620c8c1b68001266a1c440368349071a109693183868693334c84c83b1000201b41b68395266a1a3c076869f0956464c191871106922444217434985a61b1c1b58348872b00041d8869f2132) (q (ReplayFast.packedGroup 6 0x52f61e2845f2fa252f2cadc40f10ea145c33d86fd236965663158cfca2030eb488059578c563202caac19d0919654e3158b78b2a32ce43178b78b29f2e2c8598b90849b103c1265941b2823012ca6ca410c5e29e2ca5c6470c6a3aaac72d8e51d7d648e1139922b2930e7c2205521852a5482875c68521d56466c8c8026b28f189430f864f2659651635382ef23be1c22589cbe919fe017c58959438c42188c2c08416826f04dc0c4818b0e1165063178d18b27f4b240a99634b27b4d1401a9634919323247345927b1e229bac79d8f306256466b97991894a7294cc9351959ae246540134eabb1ce01646b88eab004d649643b9924b2771964a85593988ce29aac60d8c1087564de28095a9090e347a5f0c62d17c164d664d862d177964ce10a884cb26332042948c86b25f148c6434c6f8a4631bac96cbcd0c5a3322c95c62b0dbd64a60d19156b24f34543178c009abf1b4c36a8d5eb24b35c4ab15923862e5444b72556d8a5255b2c90c57b263e0a1c2ec57f78172647abdac075004d38d6bfb8c0494d35ed471a4a6794d2299c536460d8b061832c8fd74505555a7e2bd969f265a18924b6c96d0961541ea8384408c1b35c4306805931cd64760968495082a1462c8dd3dd0f41637e33f98deb22b64546b256c18b024656b609904a207022c04686548c1b35c430c860d0122440a677d19509ca33bab21c6d32c8533ee67d862b0c5a2f52c8cc4150741645e1cb83c114d564563158d1899f72f943178cfa963f2c7c69585211625644e319924731d6187a4b6c67b12da335ac88c4d11101643e53c862b152d542e342950aa80f008ca035605ac0a2982c86c5c30c41642e36a86d7192d642626d8cfc9aaf14c46ab5907813a29aa116c22d31dd501e20a9406a2071604c7391030ca964162069246b207117c31158418b02189ab25d64b0a292a8ec208aa287030e0449e59018dae327ac7fd83717fa18bc68858f7b1ee2902c7ec62931dd5fde3168d64a47348e4bfb85311aa563de3168a969a1314c4684541b8c6663ba9ffc40d24593b9e8fc983e87cf13fc77943e59dce63dc1f283e71dc14906920941b27fd38a671382071c513b9ec7b8ee707c23be2c7dc46d16f159162b99644b1f301b423f58f79dc63bd41f18efcaf6b5ed472558f58a824352c79cfc105d5638ec718ece951b1d8c99887ce94e32a3453858f188da29e2546d095151963be8868620b1db1d8c2e087ceb1d70a2c11658e9b1ce438488685812205639e310862300b635c24e5cea113963a2a0d7c08b013606ba672c3c91db9337e6728cdeb1cb3ae41ea8ebaa0fb3b3476983e31d8d0f761ee907c951b139c2668a8cb1c73b341ed8ec8b1c318dc8b458df8cfa0e82c6ed22f26624eca58fc52b0a3a2c7ac6dc46d1a315526b1096912a91636605b847cb1af441ca5858d58ed2084a3a7c74f0229634e73b94a9a95239cabfec0ed25b11e9e3d386ae8837124c20d4c33958614b45ea44d79a92135c54d4ad995b214b46194ac7affa14b428f8ac6affb2b042908bd895cf5ff4296851f15cd5ff663e852115c55c4698c94452e0d4a2e34b84cf251542debb397fd22a512062729711090242dac66c88708755e9ec6697a68b231abc4178831101a16429b0c05900aa4d82c68c665094d633ea0a9321319b07a400558cb890a4a7ac64d37b244b035c91258c79a6613246a457a58dd65e92438c87710e163162948d1a90d321a458258c38a462e9a56ccad30a3e2b62963d787258e50f2c60c88707e962fe35998bd906a1db414c81dd042562ee0ec80d7282962e614c8bf0a94322e4a39d86b28e63682579c4f7211d296ea508af314b562de07680eb2549610ea0a95c301da03ac46992a49747149c8d64b2d965a25440ef8ba2ab73610cadc8a80a47748ec9394a13833a284ac5ac1172879297e0d18afa943b28740ce8a5eb1670f341cc84aca2bf0a048af57b18d125ec2752c4db1d49574637595d0adeb0c84b7a57fb8d365feab51c4cf2d45434632b90d09c9f117c7274a03899e280ab67c57f2d9d309e18e8c2692fb02dc4be45778aee593278cc04f1e31597628d965ca9ab148ca6a4fa7861a3e9a120c68904814a7e291929ea5830bdc96045918d0a1642b98c6d3109d0d8e293836283eb010c0fa56258be658929a1c51b26854c1e28d9306ad3b148cb4e568b8c6e490a335c6850cd5434636c90d0ac4f0a54b984e4f873a393a9a2c63526894dfe36b937e8edf18d43b756078c5a5a2a845d6072c4d287657b81a3143930ce2908c32a0fb41f484083d52115598633b9660b1631d8c21d4a7387560ea453958af80e600eaa01c04d280562b628d8a90b157148c69958a98a36149c58d50798b0e46b22d3c1f30bc65e042d39079004d471e9bd92e3238e4d52c53c6e30dca0982c52c5251a0d0abe12a82aea5eb18dc97a58a3b1462b542948ad2b14714ac2968c2eb1430394450589f899e2e2ac4ec5230a4e2c42c4dc0390965625e077800ab123063c0c68708ac5f136cb17588f825e623c28b867f15f9623e0978518b0bf617c6495763aec6152a5dbc4cf176d2f7e2928bdeaa5f54bc295852915e12aae29285271555621e1e2854aa393472413058618c7645a2a2fd45f17216176c2e8b050a3e2c72c2ec52d0a4234321eec3dd1d990c06180885098ff149463f585b8d26) (ReplayFast.packedGroup 6 0xff4995520d872a36a432383951e0a161c27183450e2257a46d4905d03521aac301809729792df65be91ac969f2d3c36b8b3e969f5da45a744e39e0a138c9ae979715565b8c90691af0d2e2e2a9aec3951b52138c782935d2dc64e7c721839526d214bc56e93bfafe6293a9cfcc293026191c0f182b30bca65829aec39509c63c1458196e326ba4e7c32b96bd23594e7e8d786d719354d769b4852f16425fccc87520d8dae2d8a868c6832b0a20bc752935d181930a63158c3693ab089c4ea946889c73c1427198ff1852390c7f7cf07167130a6ac28b5131fe370a5a7cc29169d3e9e0ef8bac9b872eb42b6c1df165d138e1ca8f0509c62e4c78298ff1606317464d937f03ba2ff2271d3691b521a9c355831b149a54e47d3868f21f603c444e84f51b850e562c384e3072a15b461a8e43173930d63158d1a89c70e547828d66872b0e542b68f0509c65214cc390d116f1138e7828d110a4a483461a8395234e20dc401882f0fe21e2c2b684e306423c1464d915328f6035cc8784e901d23554971913d0326107c0b1811721a530d61ca86930da615b47828fef290a4e7cb4e8c34a73f3c14a4299869fdf3c147f78d110d2634bc26d947b251a3514891842903650e5690684e30c6a4b54b1a949100aa01c41ca833d30a219f46b88129259148362b68f05273e4efc90694858c564344bcb53bf960651ecc8784e90d26604cbc78b20a68b089c9a2993d001e004c96c92d30cfa6594964539fadc6138a969d32930a2105a906d47b335e2aaa8e1d5350c56642458293d719f9434682a8c80986b31ec82a8b7297670eb4623456d8ada31a25d3d485235d2bf657e855096ef180c1fb456d9e0a1aac9848c3716ee15b21cac227184e52247d1846107292dde3159986967b18d41139293134e334cc77456d9e0a3172271cf05186a138c2b68a530b0e3c1c7218b3c965f4344c9d91ae8adb31a4271cc350b0e3c142718b77141a4b4c2b68b2f20aa2ecca9c96a9022e2e9a2b6cf050b0e66c478292d331fe161c50691a7105e1a4c9c3905503c648349df856d0cca035c5de84b10cee0c8cb0092d90b0e469c41787f106722934a9c812512fe045c11581f72696002c8e1829500760544033905d19a61b8c30f83ff0a0e2fe2969c587336a63fccd74ba797b249fc5eb4b77986a2eb461b85250b0e469c5bb882e89c7161c8d3882f0da630d478284e3141a2e9c59b957a974f161c50698ff336d2dde369950889c7138c2c38b77234e20bc406939e89c7161c3498ba5174e4b4c2718a3498ff18ac67d942701ca2b0261acf051ace161c8d3882f0f161a4c3698f0517fa5704c7f99b3186a5c848d78c7f2d52342a61ad987186957067828587234e20bc369868331fe66b25bbcb370da6469c4178b772af628345a8557b965e2ca459885292af52dde5bb8b810a5257029cfd39f18860eb461b59b9875a310acdbce4328f62e9c2948ba4b36b2aacae059b396ee66c629295c0b35f51ec7219584b35b2c0c40259ab89ca565acd4c329124d669e9eb8c60b34b22745159509105d668e1488388b34321dc2479706b1f763ec5b84be397c62f5428e8bd8b33f0c7cae5599d83ba40caccdd10b28d966661948295286125fe15d897f06255efe31e97beb32f18bc6864bfb8daa2feab7ec551265e5bf2c32d8650c3d1c3630f98650e19665670c82eea2db027c8b6599384020bd2c5bc67b316e12c2c05c67b3015664600780ed0891538e191836b06f624f40b480eb29c56316c628d3ab31f13dccc6c4b301da5402bf3c2bd2fcd5baeb7591df05d507fe0ff98eea3530d1435391a896ab51ec5aa598bad3a2d1a20dc677083566263888936b30f1494a3d59858a4a2de2cc1c62f28f56606cbf8c572f3a30daa1ad435188565fe5d6862f186d4f5e07293bd27ae1ab2cbed35d181d312631c868d22112b5e624811915ad65ee621937b18ad175620791b525ca0894013972f0a324b0c06885d4b2f3062c0505977881e46d4535997588b610eac1bc63d0f9d59469a59650955314b45544abb976614b455d4b37b06e2cdaae0c6930da6469c8d7882f166e54243158b2e99ff1344ae04be999fe017c5f44b37966e18bc5bb58118a4a6042ca9d953177965a63539968b2e7210c1fb8000b2e3148c598479f8f3e2e6a9e3c6d7190d2e1651984dd1709025e0478059010a024404993c7012d156e7448e8d0ab63992cb7d3e508852f8671a8be121f5025e0f98055012d2376042809111b910162e1840483af075c3404ebd9d7a3f1a757c05900aa02140488eae812f3d444a0809683af075c66b596d8c8e011acb5d371297952d61ab94b4b2d30d5c08182f499cb33940004903a43a49323b2c76512054cae3048001248249441f28000a09b13d41f95049b13e28cc2688b8c96772ad45bd805f1675411674d82071d7532a68268f2f208a4124016932a958b15ec6544abf95822b14b1f8abe8f3f1e7c66647a586a208a43d2596788120282c4ac887312965964d38134b12b27c43115317ae064c5aa5ec64f0c9a0282157c037055d47ce3528647312a1c1ca5e91f2b10f1a949e087070bae0644c43596399fa18bc5f359538c5e3202bcbd95317250d1e38883472f2d658668b862b1ac1657e10a83ff24592d7634b8b5ca97b191c2bd94bcb2bb642c8d658ed8bf663b2be8c1df2a15))) (q (ReplayFast.packedGroup 6 0x623cbac4ae78186599a571c025292d2b86656833c95b314ec6274aa99552582a56bc3f109592b4e0f68394959b18b4be84ac195ba14ac6214abb9e6e16d47af4aaf83b21c8a555d6350e4601d493b4aa98456422a54dc6470af6621a4eac3c331bd0cfe19f89d494ef18b45d64a7380ea4eda523ca092f7e4eba499c40f2652309c33d8932880f103c319848f253a21d40c584069357149c557488d8a36149c58e480b891e46d4961863d19ed1cd624792dc8be74c14c06880a8b2329b4597437387fe4eba074cf0501d22c0c2c3837318ba2c843df80db152d15b6160938886e703a41ca8f0506e6332415d858701d23c14c7f934525aa4a2487d999886e73c1407485870be62c842b686970d5e20bc3c58373193515b60748f051a89135e6a4869709ad129e41788390f161e5c3d890b685731b4cc80429d85761c8a0b8c3ad094d03a62c381710b223c1c15c80e9053a4d1439a85270f7e035c96c856c8b2305c461b42b9853a03a478282b881d305c414e888d0b0e26ac72180e90dae2aac52340e9b022164407487be93573034ac286d726ca30c2446c1710be62c140b883951e0a32d4446957732aa341a446c6dd02e20a742c38f05302626ac683819d0d2e5edc2679873293a20bc7ba92990a5e14f429c875b03c60caca239403022e4a022f9cf0514d916465738a470daa31f22b6cbd70d2e2a6a1b9d799321d0ae69a298fe853b54d40b885871e0a0a7458482b905760d3c944856c857354d40b88587057216442f9888d185e29cca6942b98b0e3c148e18a6c853b54d40b88587072a3c1434991a728f620e431687b106e6469c41c87b1105e1e5c3c5829d057229dc85b8ce918f529dec078c0c911b390c3df80e516e515b6c7f87350ada3c1c3df80e517a915b62b68b448e6b29dc56945f395c62b4c58086d70f7e127c8d6437385760dcc2f98723166e31fc5d24723a512554c96a45f399663074072942716c90dce1ca8af115824a2496a8329052a1c8a15cccb3183a531c636429da34e20e43d8882f0f162bc45718ad3237e5cd48999055234202a414e41718a4a0ae4315858706e61efc06b92d91e0e390c0b89345159617cc0ce8bf9091a2cca2f9c39517990dce1ca862b0b0e164459782b902e24d141b98c570daa46bc7d38b5686e72b7496c92f31846035c2618a130d664a440a688370856200c2b542b9aa6a0dcc2c3862b1e0e390c0b882b9069e0aec2c883ad25122cc21b9d8a30c56161ccdc8590857314940b88587072a0ae41b985870c564d143df80d725b23c1ca3d8bfb16cd0dce315947b15c230945d386d50cae316c5d986ae8573161c55485870c5651ec7218591075a2e1a0b8c62b02e2390c555862b02e2390c2c385910f7e0eb406b82b90be61b5c1b945f38b0e1efc06b92d91c86291c36a8b5e86e7579c8d642b996b61b5c2c38b7c843315ecb834171ab0a161c2f98abb045e2cfc0b886350c561a0c2c883ad04320ae436b91af0dbe46b432e86970f3a130c9798c4d1f4a085456b83068573161c56682b90cae2eda15cc587235e1a5c6084219981e1b5cbd191ae82e318ac1b98aa9168214b456c8891111a2b8424791a7065a2c544178839281a20ec3cb87b10a5e114c0b891bf0a2a0a6c14b81170e6a5d3c96b918d057208625a0c6d728f62e9a59fd5850be62aec5aa858716822cfc36b862b0d0646bc36f91ad0cba1e7426192f3189a191c8388215060e2a9c08c8b4a976f1abc6098bb3905e20dc24792f325b21d6c40184c301ae4b1a5aac22f0c56161c1b98b550a5a22444468ae1234e0cb458a8839281a20ec3d8845302e23d4c8df4b558c56161c5aa4abb8c56161c55d8e432b0a18ac7218dc29577161c5a88bb315761b5c292862b148f1efc52391ac9577161c783862b15761efc06b92d9176e65725d9c5871e0e18ac6198591075a2cc25b3cf0728f645d48d74b578d2e2d225a0c62b314616441d68b46955318acc51947b176616421b9cacd06e630622f9c3950be618ac2c38e43159e302c29686d7235e1a5c60f45f38be60e545ab86d70b0e2aa431591ad09862d04b5b87be8be70e54a97862b0b0e16441d68b668adb17cc5d2939d0ad92b1e27d854c8cb30854b8045918d06164432c865726c52a6e7838ac730fa2f6253fc3a9282d163e0f2858e94ef3c1c5604a73aa6a1a0c41790d132f929b66148c5c94cf29dc53f83a714d925965398a6689af2c8c54d84d712ca327a9cec62d0c562e92619cc330a5214ac56047bf8f7e195c331941ea72f0384a1f53898b065f329aec48f280d4cae192939696bb18c45ae520d857e65a2902c57f2fcd3e862bd8fa09c9f19ec72751218b0264120a1c1432241429e15f9204886f1aa421b502380ae5e120bac52102e932a61a297ae98571a9c8534a1780b25dca238c03508e112e69ce84b89267285c4994b5d813e614a5a7c69b2fe123b6297902289c757f46154395872a38dc1ca8f050b0e138c355860311da18d4cc484f509d63bf2476c395241a36a414293690552442c1ca86a71e0a161c2718323241a4d4c6d48285055202c405c81ab31fe4da435584fb2d5253b40b280d702561434287932b0d1e03b418c82b111da2d3c824938912de2d72476c49b01ae1aac301935d098613dc35983d3105e32a43c597d311d94d761fe90951df94cae30184f529ae) (q (ReplayFast.packedGroup 6 0x1b2c0b3844902fe18441699420b1d317e49ca50b78f621e4c3ce90b6a46f0c741139236ab2745c493a9593082d05ee0f481e7004d02ee05d817aae931a8c17c4dbb8da626646dd4aa3ac5e2a8a74dcebb1dde082c74d45cb851e256416785ca8e5b0f5439647bd8b365132396c72d0f6e1ef41c883bf076616a4ba456b78dc6110aaafc6a30d9d2cb60d18951965a254461081dd179553be0cc8aa4915b06644564a5f8332297a2d0c5f90b412f965f2955f187d3b2eb8b84b09cab3b2c76884ff1ca9355e6ab94ef1a9149460858e76a4830f9492892409cdb39b41ec8e6e8ff7133c3fd4b7396e6103cbba96b6b1cb18cccbb58dba59219f4994538d8cce19649c64b5da45a2d749965317822e4c5ab9fc5752bb618dc5358b550f9d235e34488d6a08b20bc41687f1217e291a5abc5c1266107fe9a581ff29bd2bc6207807915e25dd45ab4e3d81e23e0271dc30b2639355ea778d569c73636cc728a369297252c71c8207208a12dc71e4e399d0a12dc71d4e2183060614a724109ae7e3884084810d1c7138867108e24b1cb0a6452058df97ce0a6465e58db8532298a71fd255305d252e4a584b71c7d630e2688b8ab0f761ec4e558b98442099ac58c257054d628e5c598a1b1723302c47d14517a547de04f91f6b10f5f3c04d91b8b0fb082c7605853873e105ac16d3dd296140d6141842e9297411481a48c9919229a44a589150416041c71e58138142482c0c194e0b02339fc2c68ec6b01f1524c06d5491da15fc607698aeafcf1b946d155bf85763f04adf57dd88b61952be8c6312d394d3601d800a95334d341654a439532290a868c67721a120ee25583f48e73119c39c41c18b0e20ea020c04103815f36255940aaf7f17e436557af97260a645fe4fbd833a5d32111c223240927c62fd8887169627c43e7454f88be153a139c6a70e2907060e0827323313de619297dc9e3713bc8ac414182823ef40a08f1b1ef15ea63ab9715085d5e8e9398268af334d2c3ab8310a3ff47fc1c3578f8b0e48e2bc2c5ff274d15e631c857903ce1692951c67b269e335a8a6d14d25c5303e9518c0ea29b45349bd576b8d165daabb9d7a90d015dae3878956aed32b2c5f88bad2eb314acc50574fb1626392b83c94314415b0e44389af08751bd607b82ee86030c0437a56bd83b23c12b5bc6370aea3c142079946ad63142c2a5569d8aea63bab4ac6992d195a068b38b24a3530c8c8d4567587fe56a2b05c48f2c15592e31e9600ac171a3cac195d4ac0315d48da55edafaa167a22ec45d28d557060e294dea6bb123c31885752ac64d74577943a9b470aec6d18312ab4f15ec143990cab235644102557b964655ec6305591ac8e001aabdc0e51a6554ee3438689187d2ad6ba298e8946728cc5cf8ab519fe2e32a97c1172a470c74ae64599aa5216626b6cb9f0bd235b2a6ec68529b9215e42b86f6aa0f4bcc26192c6a93745aca4d8864a9a74324bbb54c78a4634e2a4ec48719d547fe8ff838496bf18b45af549783ca5a1a67bce4d2eea11ac67b54918c8e485206fc1e301bd522628d96b0a90b330497c8ccea6a3378c8a68cfe8ccb4d443328b58a4fb14ec34d86d32a2e49f439354698a4632f2a1fc2991759509e29196c332e2078cc61517da84e45f459c542783be07945a85177a3ca45dc9a082ef283f026c08254078cfe12b2a01d50708ed4f0687198fea75f18b459c539f8b7e5eca617c6a30d1657b41754a358da6545a513cc2f144e078c51a539dab763a029c4c021057a65129bec84511114db608c978ca5830aec19c92c12a714d8eadd975ea68b1b8c375838ca5bb162c2a59368a523151c9b4526d8a9248e423b8c7d14e213dc8544411882259d28e1d6f92c3d463603993b6a2eb03bc96c516586460d0cac8511d8c662d2c20683a0a203149468c50e78d461a2c868c67b0cfe3dda846d2d901da03ac6b89918a0e31a142949100a0971034bba44e3891e138a79bc62d1e6d3e9e369976a9ebf548caab4f5385764a2279bc1e52a152d5e9db8b5731f244a26e1c03724d933de1ff92bc99771d8c2204cb388da4472656d37d188931fe68e83ad1a7930363538c0c98fb636c6794c6d863a648a62dc2bb069e4a22626c6d31bd631ac0f28c0895eb2bd48254c47891e592a618c6332586103c5d94b5f8da62d7a617c1e52d01309e34782bb06722934a9c81250252587c9a586a90af666525afc1e516bd307660b8c1d189d307e204808696bf1a145af4c1d8dae4a2a2c7c62d0b1d2cbe2918b2e9833148c6234b2d8b0a2cb2155c2ab21ce4232609c0713321303e1ac94e0981b0d3ca2d4c0b8672516a5fdc4ad305a12ca5ecc31f0c66566c5548bd78c66103421d4bd599a63c925dbc67b1ae204ac43a4bb3b272187a5d3c40d004d2e9603b86331b4261ac110924d08852e865b98af0970f59bc62b4b2f8a3632ea578c31f165e19ec5784b7d8d1e18cc247936d081e4a9c43a92c3025635c48da87012a392dce319831f16e654ec5974b73825a656a25cd6f309712d9e23a916496cb17841f785d896bf2024ad3950a96af18cc04f8409010e2d56319840932e92d2e1e19916968b03b4b4a431999ae0c625a0c5450ca24f0227cc4f907c92cfe1f88e4c966f2ac498f822b004d2cc66698b08965f103cb6d4b098c664c7c30f822932cd2bc620791b51742) (ReplayFast.packedGroup 6 0x288c097407f9c6e15ec3548a4d05765b8ca9c833925825aa4ab1813100fe103c30d80a30a224a3c34081ed01d2288c078812f9b6e36f4a98899c80ff1aa4a9c8131025e2e5498682bb13062934115972f2d521dd433884830af6558cb71833906364b0417d80f11c32368c03f86e306fa0dfc3d184f509d6174cadc8f9b1f323e247ca8f8f1ee23e5c228876680ff15ec70c80f10dda43dc314863103da03a45118b0700fe00ea583cb070712436427584f51b8a4acc0848be914312e56a9c812f0d520aec2bd95632d52293411489832dc60ce418d92c10a264a3c34086e70dc207b43d18b5301e227041c48ffb216a10fc0748a231b6e36fc6e08e09133a1084b6549c181e21b9c4e09273087e03a457fca231aed2a6676e82c294df2074a49499d972a26345ff45e586461a34388921a85870b0c6798587058633cc616899d18f217940ec91a10f2620e4bfc86ae8bcb179467a8f05000126762f28cf5133a2bfc1618cf32bfa339c18f95cd022e49fc67045e5933a2bfc1618cf30bca29bc66a8c2d058633cc8d3882f0f163c140ec91a118f2267457f852528e2660c5e94a6f985a0b0c67991a71e0a076431b882f0f16468463c899d15fe0b0c67985751742339ca6690448a1318f437887cf07fe14224cecc2d027a0b0c679899d01d2076454c8a6f01b64254ad94b5f8dbe55948d7499d858633cc4ce8cb095330b0c2c38cf2933b0b0c6798587133a33b41618cf31e0a07645af84c30966338406b869715312d7e1618cf3133a33b478281d916be56ca658c587058633cc66d852b1961338e8a091529963134c9eb4bd98b0e3f6c0ec95c296e315d4ae3868d063a24cc113929326524ffc845927725c24b244d390bb043126761618585000233cc67a8587234e20b485f8f0717a626741948f5332cd26761618cf330b6458431e852f0a6a61b467342c394de0b0c65881a316e10b0e4ce8bd914de1a2c3898c2d05862bfc07e8f5718f10b0e61696f714de036c2938cf119da1a141618bd319c654f24ceca6f22ca33d44ce8cdb219e2bfc06e92f919c1433e66d8a6f219e32c40d184dd0a462f644ce8cf119da1a14161884f22ae338c2358e4ca19f438c5ecccd519e233b48b28cf5133a0b0ca6e88512a452dc68b28cf5133a551c1b04b5f81b629ba4cec32916be31e47a982bb22ca4b046588a6f185a4fa46708cf119da2dc40f1868519ea26745e981ed054e0a6489b8aff063e4fdc092831119ce08542a090cf2072335486f8bd8a7d30aec9f4892715fe44de06d8197226d2d7e6788ced22ca33d41968cb1274e456461685e309860acc5378f5719b603842918b5f2ab62f4c99a969a99e333c453751c38d425efa678cc2d22ca33d48e18c79258232c4678832922a2551e3d490bf2a471bdc6704cf1a38631e467886a32fce1a8c15d82ef28b65efc9a595bea3873d5c66d80e1238533c6c748cf0a7f3068cb76513796e22f4cc7c81dd2a8d33c661693f905ee32c48b28cf516e22f4c14c81dd218231e415d8cf114de1a8c0d198f90f561ea43c590bf0596035c06d8aff063e59b4b288ce7226e25fa9fcca6f05ee32c4351916519ea33840d1817d18f20c74c91832922a24fe437b533986c24fe499c5165985a459463c97292a4632c2b94c69f05ee5caaa91ca6f22ca31e4a9180db2b5e2bfaa91c70f0d3e459463c800116e2541c66d972903460b2c3c8878b0ebe1eacc4799692a4662d457f572983ba316c5e955078a46038426e981d27831e2c3ed993aa2cb1a7c387899d185a0acc9e08a6f235245946588cdb0a46624a9e0ca6f15fe459466d80dd185a470e01e8ce0a2cb30b47abcf5717a6459457f85270332036cbc8915319ce1e44247875f2b62053408b805f10ea33528b2cf5717a60acc4ce916519ea2dc4af0878b0f5646a4b948cb0a3530bdc8d451659eae2f4c15986890d16541c658871305ee456419184c319c245949e0927d0a4a43dc66a516585ee338438991650dde2674bec98b716e257843c490bf0dee0ca431881ff23853d5e7ab996532d233d4c3a871332b965a63879874b2cb000467a96f732bb32c4a83c1a302fa33827abcaff0332036cbc8915319ce1e443af88031eae000467a88e32dee32c27abc48f15fe18e4a759507196105f60be97928bcb000467a8ced185a1a4c2c386af105e6574678856f0bca3d5c66a595d8002161c67a86930d5e20bc6768c2d26262f4c4ce857b32ca335403b995d03b23f6c2ef8c7901ae3d4cc28984d222e22e2cb3cc7920aa2dc2cb2c00119ea161c34986af105e33b416194dc9eaf18ac7ab45e599da000467a8c2d26262f4c2c3995d03b23f6c2f285df18f20ac406b928906964caacaec077000233d43498ced185a58d463c962516e1655618d9922b28b07641ca593d81b60664bc8593b858e19a4ab7593983b22492c91c2bb2ca225fac8cc3291ea5645e57192d2a627161c50650cda6264332c86c58728f55086bd78cc8a1df19fc33b999299bf50842fe990d31d2123c25986c727ba60b487793f30002337c768590d89224f741e45905944e2a5ac80cbf905322e42c7cd88f16e15086259867727ba1244247867f0cf61a3c27795df2e3a175ca1093dd2e3a175caef81b10c8e52c422184170c4a63e4192831f050d63e637686c5301d508633b867f0362124c24786e30dd6)))) (q (q (ReplayFast.packedGroup 6 0x4f9472642c9859254a43c88597160f1f84c684aef8c5e1a244044aa38a62146c420939b0fea064cb474a8389a2526a537c78b0fe24f32252c0e11e521292521d23319a528ce8b88f04945f170c14793408b3303942cc494b9296272a450c4870a3a21cc41787db0fe248944504a278a7653e4aab489388b2224a06ac67b0cfa03524e0c6852a752676008924893234a94b26480f89f6152203fc1ab0141019e03f831b149a08ac03396e3101e1a342ba86310dda1c444c88677133a30c41ca81eb0072560c4e049e39766144a4e0d6a9258213ac27a95b91c61267640786310aea16944e08a4d0456019c4078575063618c434686ed13221c442a4867705765e6411496e32a724b048e981eb007226745778441272a5adca5c860907e203ec08484eb150e56e47cd49c1949a08ac033807f101e15d418d86310d1a1bb438882bb2f325b8ca9c839524ea267409a9593320d267619c831b057626341bf98f293230c6c15d979906726554605480f80fe161c18d80672dc60ce4960860303da0e544078de9208643dc38899230b0e19dc33a8c310a925524829480f80fe5b8c0f683950c664b0403386030b0e0c6c526822b05765e6411489832a720ce440790f70e22264417582f51c160dd41bf86750d221abc41787f1133a03144a08a69144e28ba4cecc310c6607b4301899d026a027453583ff1282653a4cec603133a4a9c85c84f51df926760138b372fba2f5a4c8cfc12a71203e03f87678b0e366a03fc0672dc64b0403f868d12f2180c097c1ed1bd2028e097899080ff0c6c526822b0576019cbcc96e306724b0403f99550cee19d435387670dda0dd41bf80a32d52152491c880f0b4a2636bd081ea901f25e430181ed13c6416482982071321028e4c689790c0607b440799770a9248e481480a320a526362d281eb00722bbc27a84eb144638c2407d587328225e430181ed29ce35946268809100a203c3ff8a33025e3c2463247678672019c18d8a4d04560aecbcc807f32aa1a9c33b95392dc64b0437186310c2a29bc4c687670a261dc4afd8550931b4b04b54876783da180c4bc8d650a9248e48be9052814753bc521407f86720c6c15d98f280cf293411482bb13065b8ca9c833906364b04051806700fe1b9c34786e10d1a1e8c53781ed0c92334c1ca8767071257a44e047679ff6154e05c843e80ff5b8c354857b00ce161c051807f1c6e293411582bb130654e419c831b0d02034c2a981ed072a18cc78e90f70a9225fc7e08da30b860dfc3b3813501121104adb8a69150e3c023b3cf1d0c66034c092921f19a6009c66b806d29ae05a22a9c6a906720c6c3e793950b8625fa033d2c11c6e01fc6af80a30af61aa4526822b0576260cb71953906720c6c3b386e30dc21e8c340806701ae5b544c681530882650468789992ede3c142a99309133a235a4ccc0ed19ad263606986a9297204d407882f522f212ac220840524d9019ea9c82bb0d521d9c05186e30f464b0471b807f2dc60ce403394b905ea170c9ca898c80cf54e415d857b0d521b8434080d301461b8c3d1807f1c6e2934115898306364b040928cd3035605a403680670166009c66b925509ea0fd4936476780fe15ec3548a4d045208ac15d89832dc654e419c831b258229bc3b385e3272a17dc54186812786034c85d86112d56175c8119503078a03b44cc4a83a5825b8c3b385e3272a4c244ce81ed1b012676ad0899c8ecf0c6c19c95392dc629bc051807f0af61aa4526822b0576260c9608767297204d4b7290bb05ea003c01186812aaa1b9c51187a30b8637223b3c31b067254e4b718a6f014615ec15d89830ece18cc78e8b312bd201b474b843e8ecf38dc960831b067254e4b718a6f00fe29343b386110dda24dc34685528ecf38dc96080a300fe15ec3548a4d045208ac15d89832dc60c6c3e787a30aa61b9c340854924da335c07684b30ece266605081ab00ce05a23b3c3c527b60fc423440a380fe38dc3548a4d04520aec4c196e32a720ce418d92c10c2a028c3b386ed14de1a3c34680a103da2f5465783950bc6154a3b3c07f057615ec35486e10d0254e40698767026a0274b9c8a4d1c6e185408b92c113322a8c6b78c672b162c9454f8d5b033214d45414aa3911a5524afb96df088611ac891499980fe1d9ca9c82bb0af61aa4370868101a629341158983073e009cb7180a31c6e0ffc08b92c1006e56dc782898d0b0e223424c95490966130c359882f106e1fc440185051522459c58e498d911a357c5cd8c672b1638d409788d68ecf54e415d857b0d521b8434080d3149a08ac4c1839f004e38dc11496e30146186c30a807f06364b040928b09014232bc2f18499184e0dfcbd083951e0a65046878d5f17361d9c63345539abe650467c8553170a1d9c65645539abe650467c8b9b025e154c3b3cf091ac9154e61c8c4518b2550c62f412f933a2634ad08bae8147293471b861500fe15ec354822b0576260cb71953906720c6c044808d01461b84340839f2e7242ec7f98aa9035605a45a290f28147293430d953906720c6c96086ed0d1e04bc2a980a2825f023418d95e903563fec05c816929ae5d4a051c68d03da1a3c04496e52aea028c2c3812f1bda379c6f08db70de22662097c0a30d1a1a3c552812f0da6469ccd28dbc825f54c455199a71a65028e34681ed0d1e) (q (ReplayFast.packedGroup 6 0x20b441b88390a7214f43ed87e510061ec42518fbd06c202b413780830e321d1c1ea80ba99e350fc5a846fd989e1c4461186fd19db068c52746fd9262123462b848f254e4b0c37e8bb72369339e0ce92990d660ca4c12883699c300d4062815301dd13062b9863132da4cb42d240bb81761302637d1f918dd336e24398c897c30c9403b8cdb1b411e9e34a87a70b7123e631a86248ea701c4132471daf5a3b5238bc32912fd165619681c087234c1440a8793058a198c41241df9692077c5d440bf83da02fc5fe8c5d05f233b205fccf119ce07b48be8cf319c202fc30582f9208502fe5d6886d0c522f3467a882f106e20e4406878b0fb61fc42ef88030f62262416280d7326a199c33482b1017e0ad42ca80330722301c38a8717236e2fc45208cff15951c5ec9a88f911f62f9c5f08ce9074a2b2c38e875d0ea6471c5fc43918066035c31598ff0c520f4c47c88fb17e233e45f3871725b20e44b518bf899f30d3c41787db11fa5da4ccf8b67063e0d4c94f822b297a2ac47f94cf58d5e1a5c5f84ce199ce33c4679917d03da0a9c67a8c23287e338267acce719e23c1a679cfef16a133c62c38ce699db0a9ca10999d1725339e153879f03da028c670c2f9206532e6bd597b6995b180c8c54c898cc64e0a637c71105525964b704c318e225152212c6eb0dc610949a248ed91da42b4b1447b39d4261f477e41c381160a140e144018f66100223dc43908f64b9a616d4110a91309e23682c293df111c21583d513dd30665248cac97cb119c0504bd3a2fe0f44b6949ef814e27bc03146db8e9204522f6d2310b820ff2287c1d90b45085e345870f01f907ce0f982172c9110768b892750931085eb5d98070bda10742f186db2c7a18cc28782170dba51a461693a1065a077c3d587a9101a1e5c85f938d0b251b6eb1e840f0a1e085cb00922d0c7a0854a34829927420cb43d593fb0f2e1974b8045edac7a62745d0992e883b6274b1e8ba1325e5aec5f2821705324e542f6980721825aba0f9c41d313a58f410b822f2c922e840f985e30a1e0a9cb5d96c1272a103c8c681ed142e5a240e68940883b1b6c20e96ae965f1a9caac94e4883b1074346963d313a531c38780fd325e5aec2ba963d0a1e085c36e81dd2e421e3c3aa964925ca0854122829928d1107610b86dd165e5abc5e992b5191230c40f2841d26092f4e616868b313a58f438780fd17a6085a597d6af2c7a085cc4e8c1903ca2cbc6938d690d161c3c61391a10f1e1d5487b93b700ba055cc999466984f6274b1e8d2717423382597d63d313a2cbcc978ba1069e191c21792b4965f085c0f291a10f1e1d54b1e850f1c0a3e845979489042a581a60cd63d1a4a381467846db8db65aea5f2c50f28d11b6eb57963d0a1e085cc4e81dd0db62cbc5d08c6f23421e4c41c8cb90d651b6e0ee8299317a1abc32e91ab2bc1143e287963c8bdb085c117942717c9143e2f68ced0b0e143cc4e9649042e08bc5d086db0dba306461397510d26662c7838fdb17cb148c5f24c198bda33b42c3850f313a59245d08c19234e20bc3c58ce72d5d058e1bf81628bdb17b4b24850f042e08bcc4e8ba11683103c5ae45edafbe17b2287c5ed313a5924388834716821c441919291068a36a49b49379014244b403695e90a1e3a5c21e4cf18a4634b22f6c5ed2d753066c5593871831339e10b86dd1c865c8467345ed8bda33b461693872d5d17b6c4e96490bca601cb258ced0a4617b4aeb8d209863627482d8ba1186133b6c4e832319da4bdca634ced8c6658f2670c5231909309e2918b5a97a7079436e9305102a1e4c8d0992e842f338467692b5042e6274b1e9683184e2f4c6924cedb13a58f4b418077276d339e2918c8299c35a0cb1e9335042f085cb1e4cdb82ce0854a6c4cb1825a619a10bc217298e32c4b414bd38dba2f4a658ccb10a461b746218e432d75335633791b497a75abc7219488937b0acc359896f137a2f4c41c4cb1b13a17546164c898a4634c263cd1530f12464415983251b4261ac10a8295060e527c08b81931b5d30c62918c88942f5cbcb878026889f161ca064217842e5a0a095c12b092e21d210bd6490d166274192963d0baa5dac10b8c31025a113c6d786a3057651cc18b8ae3289a5c0c50b915498636274b1e976b1861313671081b4988b063c92b4c31b13a51a4c978523064a310c5ca8d3a985b148c6974b4783da0a9c81d4aad8d421b22516caad168e036c5164a5f94be6002456c8ad2c0917561928c310baa30b434685752de2309c075832521ee5d247269395305a1ad459f84eb1d9d1756626832500ee059c0bf93710aea571c34690f728e2309c62287150baa112498e80d31f3d3116192807702ce4dc43468575188a034c632c0d12af93136613977500ee18e401180130aee0e747269623280606d459f809b27c64caa622cc2702f651ca613c325184e30c645c8daf018a30b67829371209605ea613c6390d1a0de40d581a9275a0884bba91851c992dc6a388b7098175e543c49135232249e4caf928697ff06743d8876106ca5484a574be9ae8a47225eac2f921a12f4e0ec87b12f85011602280d722a61e243c591910f564e04911404580ee0c9445c8167032601125cac32d00ee2e543d5878b0f2e454ca65978c972b5cd48df8193052a36bcc3581172ffd2e1634392cc9663) (ReplayFast.packedGroup 6 0x5ef454892d901ae25bc527487580ce0be46064873aafe0d3c15d8e0b019e2cba41ec71111c917ee2fd93948ff717e455647eba76e123c96c8ce110e91f2e33b867f092645da3dcc2091c211d1634c93fa8e831a6434e8d528e7b18bc40447378232302a393cbbf18120cb45e74725aa622e5c60081dd18c10cf619e984488f7028c82143d58a564f5a1ddc2e7000d087e10f8b30852f1c547c2423f99a6158a0d9d64d11a662da08ec69b0a76121426286d30d0e545cc458fa71082590c393816f01561fac225827d0f0e12fa08dca2330b1044e0b29705016611ea080c5112175039e34e83bb28f102ee495892f0d060f5462181b318ae1b54243851d0176305c3dc8c2314925ee4417883710721d6c3ed87f1100a1d3440187b1286a65ec11f8725052e069407385330a0211142b040e7823a046c019851d0e6e1cf43a087450f96039c3fd81a32166040408941a5834a50bcba6429787aa29243dc85870176308c60b832b28620a5c5a847fb89fe0e4c2b0472583661c9211fc1192f0e067494092790a6614dc1b08365065608fc41e47b9899202ec3dc87fb098215d431883d5188606cc62b851d090e5834782994707fe4da429785010fe620c4a5d86b289830d1c26047fb8f721c4426483211f591bf62c386ae817706cc62b84c90aea02ec949863d0dfa31a42c396dd28fd1bf662d80bb89920f540d986830dfa0c7c3dc8a492f7220c405d92ab330102ee0d98683017666023dccc69099215d431881b318ae0f546218a4909024ac20d9c3d5149216c43dc8c69188630dc29493b1189e1a4c29481b30a7610a489147b9899218c42d88f0503b20f5461b893114921fec405997f175a21cc9169823042a071c63186950f725cbcb6d8add00be091c93d87788f732eb42d8997f09923c140ec8c37007200dc2c387b925d62b74417805f2d8d21ce49884c90b623c143fd880b175a65fc1ea8a49188630dc2948873007200dc2c387b915ba017c6ba91ac90e7105449884c90b623c143fd880b175a65fc1ea8c43186e14a43559277189e21cc115984716a2308c153829926ca0be46f84873899224c43fd85b11e0a07ac405c5752652079c0f49373082a009a3fdcc170dae0f5452484c90c62310c2d88c370a523c143468587189e1a5c3fd86ad106e200c40591090af207a4611890708523ef42b08add0a5e12e2405cc170dae30dccbf97788ff70f545248c430b6230dc2948cb88b6313242c8840f09925cfc578459196e601e219dc31b043e0cec18a44c98dfa16c462e8c4f07aa310c2648873105e1f6c9ad8c370b0e148c2078ba12eea164237ecc4f07aa310c2648873105e1f6c56e9377149d16c662e8c4f07aa310c2648873105e1f6c9ad8c3718ae65ec36a851d2a122eb445095b88b2329dc60e4555865a305a240c48720890f562aa8c370a4a0f5407481d90b0e12042c88c5c890315541ea80e915ba24c437e81e716a24a8c24082c30b62318cc0f882f106e1d6c40187fb18ae4b64405961301ae4b1c61147fb8aaa1bf45a88481058616c4631981f105e1a542c38c370a4a1a0c36a8c4f14061fec20f8804901718e43479109149e313c67f8c688903155461b858709ca0f5437e86b3106e200ccd58add16a212040ce8c230c721a3c8848ad918d11bf62aa83d501d249d437e86d518ae560c8ba46fd8aaa65fc2c38c370a4a4a2c62743d58b0e155461b85250dfa65fc60e86fd063e155461b852532fe51ec1ea8c688e4b5acc62b46fd92621bf462e85551e0a079c95181e916a218e419286ab0e4a308c61b868f0aea61fc38a86a70d0250ec52782f92ebe068c274933f01ae0444240832901ee0b0c17593b52b811c9637e8c5d0e4a31a431899888e4b155437e8c5d1e0a30dc4988693234e20dc40186310aea313c267853b2106565c31e82c3008e187c9da81c707fe221c3fd908d18ad1bf62aa8c370a4a1a3c61486fd0646313c2678725276231a2392c5850e220e54c3f81ec8dfb313c6118555186e14942678873105e20dc4018a4f034612342b28c570a5e123c95d8c170dae53722aac6ab0e4a1bf4319855501766624bf080be8aab18cc37e872518ba24c463496130aaa0c8c0338587182e469c405882f105a20dc62b90bf1006146c89e8a0925c64e44235863d03262eb45eb959b1b5e05e445c80c52ed9155663496130dfa1c9462e868f0d56308c38a97e101fa29dc2aa8c169017123c095880b254e35c237ec6fd18ae161cb0986b3105e20dc3f88803189e2b7443297bd033a305c0338c228e4b1c94b09858712621acc41690bf176e31a46798c57091e4b3a679c5870d6620b485f98b72b8618dc89e8a0908d618f422191d30c412ede5b98c57189e1d1e34b858714061fec23583ff0f691c962c396130d66313c41b88032c2601e462b8add10ca1c660cc8a4e8dfb123c56e92c30a5e161c9df40bb8e22308c05d96130b0e1acc41b88030dfa2b74bc3852f189e14c47068c568dfb1bf405d43d5abfa5734b5a8c5681772924be08c4307aa315c24386d5017629240f986e30fb61fc466d8bad2a1231749ca85e30d6620dc401965d0a62313a1eac0bb1492310c37286e31262161c359840f32b6313c09398cb00da01cca5e8bb70c3d02ee5248c4303e61c446118419125624bc56e819d189e1a5ca3297b7090a1c94c3991cf105e))) (q (ReplayFast.packedGroup 6 0x28c427782c3171637246618b7916c61b5c5a886891bae2dac0d1932302fa5e5cca899691739375ecc28b510d12236c8d48dd71739373e1208dc117362d8c6e78ab317163724661998516a21a245188de1173a375c5b58de7834605f26ebc71306460bdc6eb927c9bc328c41208dc117362d8c6e78ab3171614c46e48cc3330a2d4436b868911b61c3c6eb92bf23522daa6ebc6291f0a65426e7cb51327a28c26e4c4c3096609026e0ccc316c6627ccc28b510b0e1b5c8d686b32f2e36fe41799391e09330e5b1824116a2330c5cd8587313e1acc417878b0f2e46840ec9415172645f45f0886099eb505405f4cc384822d445b182b328721a8c1618b8b099a330c0ec82c50f121e443c590bf100633d45b59793173a1c3c51881a3303a21942938b9115665dacb054cf585ee4cd40f697d919a71f2c2584cc384822d44a0a8b9319860bdc518933522fa3e3406d90e31565330e120941517262d445b58cc329422acc11e8a30998709045a88b63275e45f49bf851b25b22e423f4d7972a1e6542120cb5104822e6c5c181f319a5090612081f31706330c5a842418fd22e745c18b5116d633d4559819d01ca090267acb5116d61fa45ce8b831462038426e81a3229a238c5c897e916c51fa65c18b510d3e1c3c3f48b6b2a0e28c2400cde317151fa65c187e91566236c8d447e999ea2d423f3c7e70fd21fc4400965c9b7b21945c8486190c228c2488c64912212db6338966093074dc45b6488582fe221219ec98306791d4e19287529b6f18d4c5c441189221042659c3a71965304e1928c1282e314a40b84d0f8cea343a6dad69715c511e605b8478921f1474927457f8afe243a3a0c6950e8116862b985a09b5f234cc674c678176319a6bac1891c7519263248f2490e321c40f94d5f8da6622a696d8051649349eb2797368e1b19dc3864d25af0665ba687c66f301533e61679650969716045a5460d8af6183267bc5792f4d005e07284870232498c00b8db2847b036c11e49ef805e27ba67ac52b198533ce1d382c299874b045b18cc31461334eb1c8a3097ff1a24402913f105e0acc6068b6325822e6a120c8c1171508f65598527032e21843518cd317fe178c5b182bb047a0b2c3c8878b0ebe1eaca1e94af22a2045c194831327ce1b9459c86c90482130c369981d1739334e559852706b606c40cb88610d462ffc5b182bb047a0b2c3c8878b0ebe1eaca1e94af22a2045c19493e71672090436a8dcf1bae36d45c886c7282508f615d8527047a0d943d5875b0f1650f4a5782c7022e198c12092c9167108f60ec8295047a4b5459c4bff9566149c0cb886111c6454c5ce878b0e1e630cc0e423d8a4e08ec11e95c490c32acc5cd8b5101b6161c6698b6b032e149c27486b30f7e25bcad98861107218a411e8b6303b22ce418e8bfe99a72e6c5598b5101b6161c6698b9d181a52fc4178b630eb654e408b8cdb81b6149cad84cd397362acc2c393690a5e5fca661d401171532e631891b698630cb49c64c298576202ca874b5f8d062d7a60ed6bd234130362c391a6826b513409a493b823224ec96b4c0ba85a3d4a604c7db0fe2336a5dbc2b10d01130632386a5186213025d1c64715612e5e319912701664eda5bec5750c62004c9a798151e0a4cb4ca38b73813e105a155c6e505552db64058f0495e347c45ce4abb9c7228c2557c22b24092ab68fb91bb01724934900958894b746ac8d049d3ab860be4b2249319d6a1b1c761487783c60a64be298d4868f24c41a3868f0d4a1c44383905d13a64f24979881d0a950d1e52d837f035206ac3d086a5068e1c1c999927310ee028252dc32314b606a40d587a10d4a1c441a387072da24ccc939887793a621dc878843c94b70c8c1c387111261274e4e986470f41274e347939327a624c4cc4871120ba12cc07695012622009449e818b3342152a498d2f30a9124ae6b7832d1999241e0b0970691cb2aec7b6484390860b0a450d3f3058522160a8923a90ff296c567425189de09446ad486b8d4e0c744354251898613bc1288d4f0a365412128c4ef18ce064c13784ef098606640d1887f30662214666998904a2328c28d86d5056644fc06b8aa31a9d094696e809d04a122160cc8b2490ff09bc0d18199032613bc59284ef098621fc18f888500ce146c36a8cc310125184551488589de076478280a290ff146c36a8809225e13bc43f8bcf18ea5c845b6487f8e224b741a2881d20b91ab6120814c84df09bc2778a9e84df130c5458697114209bc54b85870d5a20bc41b875b100621fc510888515224b647828a210986035c25592c714c60c6c19c89d2910b1a5c356882f0fe21b543a38a03216629e420f8ba290ff22842618a8b04de2a5c2c3831f149e3c140ec9747110a3c1496c84b12ebe2a44249874724fe05ec98b426f9142019c2618a8b0d2e161c35688371006228417d887f1106298c4728a2114be149cbc3856b239e4a64a4385390a7a02b413791f491cb298c45082bb09862a2c34b85870d5a20e43d88585149e3c1c520890711ca643a483cf0714822abc43648a195161a5c2618907152e2284956490794aa2a2c34b84c30b0e293cb5e8f749143161c2c288a114aa1b5c44284c329ba29e447298f7235a62b45be840691cb2a2c2618cf72eea103c54848a194aa288454586970986161c356882f0fe2) (q (ReplayFast.packedGroup 6 0x3e5eb3f8f8c9f2b02e423b863b28053e4ea048e709f234774c354b6f96de09827c6d1db04d13e1e0128f6d8c6a160c7b64f7180b23b0a7b6c2251d85397e01392771cbd3d5eb3f93449e6f161c9fe4f29ab0207c21b7d6d706de0bd2792c2c518cd2e9e02d8ba69d871884c0c8624959f41f416140ef804e405c0774a13949e284c0cc8ace9d2f45f45fe4e4b9dfa494472548178d2a1abc41788350f16205cc1082c4959b15bc2f48acc9b7336e43764be5830a2f9273bc1c5309d39b654e85e9152d0f961f282c2953311dc54c4e47a9de641270fc3f519c920ce41992268f73387c3dc8e0e99d733ac5274e3ba4820b0a714c68b0d3e38fa419c463246217f44194e21a6fe2952708c0f1264a255c93a4e0d8ec6488421e4e09811647826fdc1dd03c62ff26f8c4e1058537b62f497c89bd317a4a2742c98a52078c31583ad059104364e5810d170537860f6810908ee0b0cc7899051d112fbe5f781df18952fbe0f18bee9baf55247c944c7898e0b0a6e7d44d264937260f195509b8337ec7d34dbd9c8e3bec25d8eea99d7078c54b4cc3a73a0f221eec3dd05852ffe272800097df07745f74be98d4e0c74ae6834f2b96546c0c5999b0e0d2e76527915314a92e6e4e5833e97330cfcadc8b82972750747604b8b816e04225c1ce291c552de62e0922727651ce604994450e712dc6142903496d738848c74b6392820cfa55ece6712962202508cabd14212d465a88b631fee08347fc4b638412081c8024b519fda3fac1058ff4942328440ce8a36957b068c0cc8abc96731b7c87589b38f2626ca583c66320e12ace2668fa6954f15d4c41969d22062fa23b5c2990346084c3b591448aef15dc5714885910a05441b64a6f8ade3cda528c6a12d7d28c60af92aa945b0c94c3f48db84de5402430c65d0df9203629580e51017078c1659573160e1e42400c6f5149d1fa662d8b708f7f146c29a96408deb078c19f466b8642638232cc62b0a4a3c222c7c40f185a4b0a2b4c80d03c64a5a27eca2d01ba038455344e3ae160cfa216d90526fd109e7368e76867f053411e8111156611b406b8b51258245645b184c322a61e443a68a31033204520a6c11110c1051e0888ab3028e06645184147847a2d44088846d01ae051c8a98b63258221820a3c46d01ae1e443f0814710022e0a0a3c7931072051c2718793047a0c845a881111566149c34480e917361c4c0a697970dbe1b4c36b8b9d067e2d8a0a6c23d0e260c8431c9168828f11b406b81111566149c3c8875f028e045c0a687931072200c3c49135047a0c842718b790ad2163c213842d0ace14bca238b91023214d427e8b632c122e722c7cb7903b244bc5a881111566149c34488db2f3a4dfc5c8880b16c515a6236803903b20444559852716a25e5c0f8937f22362d8a271c68f047a0c849e48b9d0ad230345cd423d822208f2246d8750c724c942d24111891a0444387868b09c62d8c18f95d10dd9044624684e316c60444cc2846d01ae2d445cd82bb0b0e57f43f487be891b04445ce858f091a2e6cbcb9985321912360888b9d0b1e5e5c5c986d309c62d8ccc28b7908da035c5a8868925822dac89f88410cd21f840b8848d1705163e5ce86d30222661423680d716a21a242c79951101244bcb5e82ca8b1f138ca388b6289c70444cc2846d01ae2d4436b82b30b1e2dac8a9913f0f125e5cca8919109c62e7432c876e89c70bec2718b9b0222661423680d716a20acc36b913f32a25e5ccb4866a8b1f2d4436b82fb0222661423680d711b6138c5cd868b0e2646a45ce8bff0c52435a088cb5102222d8c23680d722a61e2485f84e31736163c389870f16d62e74bc98b8a8b1f04445a8846d01ae2d8c2c7866b970600f45c5458f8222138c5cd8b5108da035c5b191530f260acc36b8b8b0b1e050c3ef912b1726120c3358b988b1f28c45c582c3318604442718b9b0d462d4423680d716c6454c3c8880311b65f842c78637316e24dc2d28b6b2c16068c6de458f88da03b407598c30222138c5cd868b16a22d8c36b868917264ebc2c784ab091e45645c894fd16d5163e5a8846d01ae2d8c8a9878f10224ebc8be96711732236ca9b919489c72d8c23680d716a2161cc4f896e822311b406b8b51063e18cc08880fd22d21a2c5c181f32a562e6a088c06702222e6c10b8b9d16a22dac2718b8314624fe45c544e380ce04445cd8217173a2dac246ca31318611b451881a316a2035c246832922a259f43d487af0cba42fc401914725c6517a246c2bb063e11b406b8b5127ee0c4c5c881170a3614d49718a6f0ffd04465a88b6b08da035c355871514620be427481a314a20ca415d85870d4e1bd4088446d848211b424684e325b212c433d849125a5138e5c5846d19861234ca8831f04822d44344858f09c62e422c7c6d52bce2a8a246c46d19860c7c120868f16a21a2407e8ba117221b542468b9b2872085c5c582c3173a122c2668aa30b1e4ebc5c994290d8212ca2c7c8b900ee064c0b3811719d512362368cc317422e4428d8b51313e161c6e08b930b1e2ce445c8193091a2e2a6e0c46d19862e845c887471715330e430846d258208f65b58a31156608f45a8446d84822d446618b791b822e6c6e78b9125be13bc1618477146211b46e48ab30332036c7c381b105ee3e426e4cdc1173609046e78b9125be) (ReplayFast.packedGroup 6 0x152e345804f00a6013413f86c30dda0a9c30a8ebc84ff250413f87b889770aec18f804b009e014c026895f025a0d341a58fd91e260c5c209927304561874b82978883a7013c02881d3120109fe13f91cc882f2ae483041d392725c9c470415782ae013c02881d31416263c4b091bd0d36274211fc43525cd074e0ab8a0b0a7627420abc1d302ae08fc9d9861b0513013c0288e52847f055c0e9813b009e014411f88b10512105c7d980af291e4cca20bc051009e3f2c0278051054e3f241ae898e8513074c09d8157047e1c0c7278051009e3f440c8961b0d3e1a2c025854b082a0a24310868102924c3c0f94289809e01442bd858313f6221c7e685b50eae3f1211fd61b0d3e1a2c30d842f03225ac448d415783a61a7c09d868b02ae186c9d9842f2cf6246a0abc1d302ae520434f868b009a0144a7293b30312510c79d82cd0c2e1a020abc70f0d16055c376860f29024eca0e9c70f02761a2c11f841703a6055c0a981890dda05240f997770961074e20b813b047e1a7c345804f00a601447e7911f12360a2400881d32766021c0a4863303e601f4247910a83a7014c02780511f9e04ec20b911f03a60a1c7e3870f047e1a2c38186110c8e3f8c0ae8fbb1fb212ec2ac8fe0897727ec387869f0d16013c0298e3f0d8e3f7c2d78fe4882f04ec11f870f0d16013c0298051085e105c7e78fdd050e63ac30886191f8e071c0ae8a571f863eec7ea820706ba230a20bd4e5027608fc387868b02ae054c28686ed029212c40f9423f8d3e1a2c029804d00a23d0478c823f29ca10bc28686110c32547211fc70f0d3e013402980511e823c64345911f1236074cb3d8f631afe3d5471f82d51eba0a9c78684bb1e9a6284467413b847e04ec02680531c3904ee2a785e70d1604ec04f809d2c3611841ac897b130a4c74a21861d2af904ee476854f0bce08fc3458857116225ec09d869f2ed653946ba985282770c9445889bf009a01448d98f3d02764eb48dd84168277014402688b102763c2c7a2854d1e7e12ec4b84417a2de008c06291b91172105a4dfc285218525ee11f88b111da153c19293b312f64714861497b809a08fc0288f4911da4ecc7a2854f0bce25ec79e498591da4ecc2a785e7047e013c0268f1f1e4225ec78a48578c3623b49d9854f0bce215a4bdc6f112e214c44f248ed8bce08fc027804d00a223b40c581911e323c4430d842f0a9123b62f3854f047e59cc87c868b1e3245bc98e850d00421a042a5804d00a6027c23384630af625ec4fd454f8bce08fc4768217130a2ad42a789be956b013c0268051024a2ad24dfc23f009e013402889bf156b089c78849bf91da1a2c07e823f009a01444df830d275a3d1479d97cf0d8a3c8c2ac8f42937f23b44df8229275a0a147d149bf847e23b4726804b16623e54c2649858c66012cc46843e91db261447685e7047e1a2c55a8227116235d44df86a330a526fe11f8325137d2ad611f85e7130a58d4a388fa30c2e645a4dfd3dd02d1261611f804d00a601441138f4092f73d9c1028f3491db179c11f96351f0e51c493845e799620c9434588ed03e6179c3878f308bcf08fc192804f009a01444c785e71e224abc78a8a0b065a25824b8c97b13ae0cb44a748ed847e0c9447685e712db0594a238185188d23b6345870f30fd08fe11f870f1e2d12e60278051134625247db8916847f08fc25c986710ad12e6505898f009e014465884b8847f3c5c38785e71e2e1c3c11f8857809e014c028898f141625844ef913125ad08fe11f8f170e1e1b8c03881290d6b183499445e7809e0144096898f141612e64b092d7065a2744218c79d10ad08fe55a824f1e2e1c3c81783690dc6054403580710d161dbc11f96f3024e144425c841531ce43f452186b50d6e27ecc4a88ed0bce0fcc161423f9e2e1c3c55a824f0ede054c0388077047e282c0f7804f086226144aa89d9139a0cb4b4c44319f0e1534127870f06d2012c028843113f6002c75985fd07ed10c60ec85a912da1a640f7804f00a22744218853b12e246f44a2423f80d601c40258125025208fca8c92e11ea510c6029804d0ade10c41d689be956b3c5c38786e300963194035807100ee32c40928129044e4b5411f8f870c1a2ad2632c04b1e2e1c3c81786e300e201dc7998c650e1e0da43718b4b07ee1b041fa4f339e2e3c141b48f330046160420a839722de3ce430d8f470c0a210a7a3d4a70d861b047cc4f39a376629a799c04b1e2e1c3c81786e300e201dc632cc65314e3ccc25c91f7082d3cce03580771eda05e4093841314864382632c15100e20c9434582250c3a009c8628c649d67595c2798eb29e2f1a2c5164f0f9e1e16d44438f169e6305243764ae1a4f21fbc0a549b58c6a089c57048e5a59651ba46cc04f00a649e485989b48f3328149608961125e51bc1598799225e5bdc47d95e111b116b64fd804d00a223942d68f311e66186c2d58f3891cb27ec7b2804d00a23d1c30d88e48b5b01342d685af1ec2186c79f4f6580a601347b28f349fdb149c292889a9fd7170cb8a4fbd8cf6124c24784911f0e4b4c60980269f5b16147d0c6ab017d3e7e31a80be9f374a9c93b4c1f813e307a5d3c6330876110c0398ba688431aac2c38f0718cd1006006981686830d0484c409180b2016c048809311e9029e0538421080201927ccd8e30585)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232a25dc77703a601344f684bb11de4eac46544bb93da1ddc0e9804d00a20aaca3393ab11750aae47588e700a6013c3f8927911e61e5c3ad804d28de052c4748ba1111509fe41c87b1055612ec13f85051e0a27b2282c053009e1fc493c87970f161ddc3ad81d3009a076425c88f311ce51bc0a582cb11d257e4445427f80a6013c3f884bb24f210643cb850501323c1407489d9196209fa282c4190a0a1fc43cb81d30096013c028892302a61a342ba81e903ce30a4b97890525ae24e418386a7176d141625d8053009e1fc493c84190f2e1d6c026946f029614144ec827f196222aa282c04b1852258225dc4190f2e1ddc02589bb1e0a076425c88ef122e51bc614894889730134028891e85571f3415584190132161c25d8917138a3c1c0f984b918b623ba25dc0990b0e1f34155862b10721ec43cb81d3009e013402892d7129212eca3d852d113e32c43ae88ef01ae529448b44bb813218ac41886832f3a26da20bc51f0a0d086e04d96d883a7074c4ef8099009e49fc4e841d38132086c60684171272263c03381d2882f02642c3821b131e38dc357869513f5074e25d84170132086c60685870d56013c02888e112d61acc472948b03a6607c26180d703b218e44fd92df2616337225dc099043630344c780670a0a12ec49c45058436263c04c8e372a3e27ea25dc04f00a223844b5846d83c6522a20bc0990436161c20b86971399105e35780988437086c4c74305a8de245a155c053009a18ac96d41758f2e1d6c027804d28de05d213fc92328de25520f7c7f10f2e013c029815304fe51bc0f7427f8fe21e5c4a4946f02a5086e033821a847f07740a6421b92c220bc3cb946f017602620f7d27912a5054e027805302a5075e11387e9154d05d60a5889482a7245c93c8920827703c4347894c81331e644c7813b013223ea09dc13b125e05460ee833e827724bc09d814985320cfa09dc151009a01441218779225e0b2c06d88828133281404c805302a604ec38781d702ea229c44888a50a3642cc0a487f70f3a51bc532889482eb04ec502870f02a61e640ba81ef13024a0c3ac919128de2fa44a941ef8f32263c09d8a050a42013c0299283033a1d643af91350f5e086c2824175809e014c0268921121624740ce848b02e9075e0a980990f32013c029804d03ae24844858891122e121c0ce817483af07bc502813b02a61e640eb827f01ca08fc472895284ff26dc4ba88d90fde4a0a11fc04f00a6013457041ef827628140a98099009e014c453889f24f21fdc3ce946f112a075e3878be8827705443cc8153009e014c026813b13ca265c0ce81750916275a09dc04f00a604ec9418759226a434c4ef815382a607bc49c81ef03ae281404c87990e1e2244482890b063a4a0c0ce827f0ebe245c3d79295047d07be0a98a0b140a1c3c34f81ef03ae1a2c3cc852702924a6c4a7893f25061d6c52a84d1303907be0eb8153140a026445988950e1e0c740f7827fa2d261847f6814883df1e6404c889902a622cc502870f0d3e227ca83885c83af05440eb804f00a24a0c3ac919128de0c1419481ee847f4a0c3b0880729ca14bc48e84c52f0d07be0a98a0512724a0c3b0880729ca14bc48e978709a2293a0ebc0990f32013c44c890b28de1e6c3af8cdb10dd054e3cc898f0da6013c02881510a4e4a0c3ac876123224b5c0a989ad02ae25844c189ec82af1a14c954153809e01440a892830eb2464496b893312c1054604c88ae82771e644c74099940a1e6425d81570d161a8c15d809903ae07bc09d839f047d04ee029804d1c3a02640ab8417061a075c0f9814902a608a44c7813b063e1a2c02981510dda0aac13f907320160d74835427f809a1b1436191d31106042416c827f08d9105e02780531cb607bc345815705761a8c1cf81d70976026411fc61d0a8507be0a9815705765cb20ebc157013208ac15d86a30d16012c0eb960300460c620ebc15301321a8c0ab831f03de059c0eb830d2afe368c2bd992283df055c0a9809905761a8c25d831f0d1601cc25996111f820c3417786c50dda07bc0a441d782ae054cad784bb0a92026418f804d02d2059c66f830d03ae55247ac41d78d46648a0a9c13b02ae026425d81d7131e014c02681531e320c34b6a8f5b1e4e0d741538f4c82a7013c02981531cb5075e0ab809904560aec35184bb0d16012c1cf861d2afe5bc44cc84988133055c15d86a3097604ec18f868b009a014418b999f2a260c4411f82d303ae0264b6a87511e4659a47a285591e861b1436380fd30a615349ed85ac83af055c18f82bb062204ec25d804b009a01440eb917103da18c42ba8047245a3b0c230942d00da384a0ebc157063e0aec188813b097608fc169831702521a8c345804b0ada105c6b8802703ae0e7c0f981490c49105e0ab831f05760c4409d84bb047e0b5418b804d00a2384c029805102a201cc7828eb100261a2c2a6971903de052437686c50d860fcc6f0423f85760c7c18b999f0d461a2c029804d00a2417c79d839f2cd20544831823f00e65c6420b423f80a2014c82f804d1e7608fc20b44bb82ae04b4c8e831f0d16012c25d869f0e1e1bb4309814903e6123c7cd95628977055c096813b1742263c18f868b0d460aec9fb84bb062e0ca4169822b2cda20842a588b51176218c46388e10d12068c31785252e61) (q (ReplayFast.packedGroup 6 0x315c1eb8d590ade1c3c34f868b10b60e2c277877d0bc62e440f183db0cb234349e580fd063a22345668bf887b71b6464443d78e1e17f454d438b8e1e1a7c34582bb069e546cac882f5031e5092144cc591a8632646959401153d026604c806705124da42c3852f07162c74bf98a908717315c38885e51aaa2a445c88421270e58e45fc97e11a510a2664b839507ae315a04cc2890132325c62b838b2aee3c141ebc1d923421e4c41c97b71a810e2e686852526fe07647828d551c8608f204cc2890716000462b8c97198a0d4c2c380991a5233a458e8bd1137902666628c57192e0acc6a08697099e1cfc4de80d7163a5c2404c438b8512315c64b82c32bb635642c386951b7e1aba144cc5b05120d4e2c383a085130e2c31b8c57198a0b0c4f095db1ab2161c34a86af105e1e2c1eb8b670aea3c14ae08289323e07643d282c501420ac41a943d798ae2c74aed8d590d2a161c35788390f6220bc3c58f0503b264041658ce928ba035c04c8d2887170e2c7d08f0503b22fe4686862f18ae14946a084cf25090e8662b8bf91e0e35521c5c6ab10d50cde4e9941484f32f843ca9540841f0d149d382f70bfa07f6387869f0e124e24bd496ea8377083c8d081bb04f20cdc1c581fc86c724c4760423b81c24f0211bc66929a908ce1198237047637ba119cdd90466376a1aed02b2c4e08dc819434387b60b0a182c3d705850b9eae1860285573b741fa82c2806300c4165429d9c0a1644301427f88b265e2123c1991b9a1dca121c09b06864d0417541d38bd254920d7c0d717c1054e1948da282974a24113832906c65eea09acc091c9a1ffc950409984de12ca029cc3915be017c5d74051835e481a027c48d22e1013629f863f28fd012e04c86ab18ce0264025882f0dfa013c09a80530cba013402896bd0ef504d60e98149009d014e0278099009620bc37e86970b0e2734783891c809f0264025882f0dfa1a5c02988f10132012c41786fd0d2e013c028813518b6253c46789cd08da247209ac099009620bc09a40538c620264025882f0dfa1a544fd857b27460264025882f0dfa5fe404c804b105e161c27286b28097014c02580990296316c09acc0d026a1bf20a5c04b0f2e026437e8697123a51bc4a7405380a6052c47d892f03ca27b20a5c0530eee0134028814b048e18b44f640538eee3c140ec80528297012c3c5809911ce218416241358d2e275a029c1d3009a014447d9725067d012e497879728de25840a587f10f161ddc0278053009a014409a827f0096076416582c501ae19a496c82430972091c0a989a48487013c02988eb082e23ca025c27f026a02640a588310fe21e2c3bb8683009a014478280e92bca012c121946711d66224479404b863e012c96c812d323a03b4075927730d2009a13fc14b0f16074c13f81d90596035c1628669026a1ddc026805125b20a7415588f32e4a2342155c7f10eee013c029804d00a2141c36e8521048e222a14ec4b1092619ec259975f0c661a3c18f93d503da06cc14e80372b362d1405b83f128050a7618f81d306b60264355804b166e2aa437f8714851318cc2048b550c3d09fe0a581350f1609fc78295e5053a103cbf887f10eee013c029804d00a20a2214ec78b2bca18cc3f88777009e014c0268051243e4e6401a92d905130a74a3388f30512222a14ec04f00a6276445582898a42141a13fc04b0f16052c14e86330d1e09fc012802309224f44558840d0b020e8418c843b0b9e0facb61427f8096052c09a827f051208ac005804b051208ac013804f00a603ac06282ab22fe567c72d80c50d1e013c30d861d2de21aa444389fb05ce12ec1828e6285cf074c02782db05ce3ed47eb835d1fa512ee0278e50860b16d472c42ab809608ac01380c50d1e013c0268f191e26186c30e8f212aaa5bc44fd82db1e1d0a26333830500960aac01380c505110c16333804b00160aae04c8587009600842b68583240a2cdc0fb89fb0c7a1e9a13fc13503a602640a5878b06b61aac16380d719e904d60e9814b10721ec43c5804b044e09fc8908aab063a24cc0e981ef044e076416582c501ae0ac496492892a220ca41b08193117204d213fc78b029602640f7831d0c6a20b485f804b04fe32c48b480e903b2560c162866705621974964928902620ca4c9295190df618f4c2d858713ee50dc4d8427f83a6052c41c87b10f1609fc0ec8723053b19fc15894d084ff1e2c0a581ef0fe20b143348243135a02642c3926e8487013c02989a9082e27620f7cf0503b20b2c16280d7056236bc0bac9832a1d052e3cb804b04fe090c0a589a3060a252449981750fd226ea0bac099029609fc2c3824310721ec44db89170fe21e2c04c804f00a60a740ec82c510da19a40a9c6dd0a0d052e13f824310721ec43f8878b0eb6013c029804d00a249e425d81d90a0a05d40a981ef02960b2c113831d114e035cac48077275a22e48728f3a82eb0aac499840f2eea05d2282c053009e1fc493c87970eb601344d2891328de052c4a28cb1113512ee029804f0fe249e43cb8099097603a44d28cb1128a51bc48944bb89760a760e9829d03dd12ee0e9835b081e24cc155817500ee61ac192919d1b6e4932155c5b10131090e25d8f0503b2141415581d90eee074c04c86ab009a01441218299029914163bb81d3009a014447782430532) (ReplayFast.packedGroup 6 0x4de9b4824d25ba063c3538711068a267c20c852f026e161c355835b064261841c480f109ea13ac13a8fb11f3a409c125802b1ed115162f3882f00ce0934377800107a6026436a80e903b21e2c341985d09f2201453691a132ad13e607481d90f161a0c40282c994da0a768d08c9a800300046d44285964202ec1ea8d2e8003000471b8909266265ca028c2853345000622d8001064260fc9c282c880032424355858726d20a7400080512ad229c40f690271c8e4142164d369068a1c4402883888003242435582c900024d8c27c42c98002242471b858b0d560f2c27b882a853b093404792dc84eb161c84b8fb11fd25c4c83380c114aa09d4bf991d4849b1aac38885530642161c1269861279213ac27a829d1c0509366d483450aa60c8416493690a8e151412686ab0e2203a4571935f2cfe0e24028870309ea33942f68e1e8e071a3cc404553849a2b4c9b485471b52154c5cb94bc8aa7015c02c884c85930c8c9b485470a8a154c16487110c6a4d9ca4a94bd2cb21c1a164d369059209345694553a6d20b2412685530c6a2b4a2a9d3690e2206ac12682c90aa6417438190d70cde187ca4096f515a5154e1518ad285930c8c2a385450e220b24207863321ee193cbbf8a93014257a403685528a9f65fc8d09952849b1a34388824d0c62435a126c54f0d5613d4126472385623c92126c54f2b72161c2a786ab09d603c46e28c49049a3c140ec81f3235a56cccbf424d9e0a1a34388863724364f0c126454f9e0a123cac18c490d1a1a9caea432b8656153a38dc6a706ae47bc384470d8eca3caa37fc8bd04211bf62c385ae8df71b5491f46b3a37205a2333c6c30d8a3bf232bc31f155118be0f284ba8c2744fc33492b28b631c244cf97628a970d5c9068b2e8a8700e4aea44d38922486211fc6a90bce20bc3c5868d0ae602ec11f82bb0d02134c111822f0a8616c478281d90596035c20e854b063e04b4b818cd88a97179c417878b1e0a076416286631062161c34195350e7a2c141ea8cfc8a8715cc2a1964d044608bc2fd862e8a8708fc2b986a905763c140ec95630446019c05d84d30b0e1aac30985430e2a32e22a1c54330ba16ba2a1c22f2e8262fcca84223847e1a342b986a905761a042a58543117e088c95145438bf608fc03385730d5618c42a1859e8a97152c2d8c5b10bf6593c317c23f00ce1aac2a1c2f90a85152e2d885fb01761aa411f806709a61a342b982bb0d02179c41c87b1105e1f6c3c585871e0a07642a582cb01ae18bc942996307aa45c493a84990eba2afa317cc330eba2f8a2a5cbc5178e2f24b1f8bc28a871aac2a1854a8447079c11145b18d5215cc11f82bb117e0c74346822730a24ca43f489dd30a5134e26180bb0bce20bc3c584d31e0a0764b5c44d38bf6134a11fc6670c6e15cc05d85e7105e1e2c11f94b7234108fe33386570baa2ef42d880bb0d5608fa2d8c0bb0c5e321c2f3882f0f1616c2333c0bb0bce20bc3c586671e0a0764357d1a11901199e05d85e7105e1e2c78281d9234218bc2fd87db190e323cb1f82c28caf18bc05d85e7105e1e2c78281d90cad19762f3882f0f16195e8d097ca8c5f18bc78281e70176179c417878b03b246844b192a30ae61a3435486150d0118be2fd80bb0bce20bc3c58f0503b2468435486312d3e1d8ca4892150c7a582c64b85e7105e1e2c0ec91a10b0e5bba30ac67f05625632309c6470c6215cc15d834f0e1a4a3a2f8c5e7105e161c341880528f61b546ae45e78b0e57dc35945e58e7a346a2e7c1e91e0916c68d082cb01c229522d7cb5f0cae198c3c14591a17208bc3178c670b62161c359882f0f160b14158822f017e1a343538f050b2249d42d745b1b2c6642443445af8aea1a0451984988097012c3c3411d80960472004c04b001116b6025871a8107012c041459780961f122b4c04b0e75153e02587808a9b502c54f454b8d5215cc15d868d1eed150e2a182c30a963c14305454b8b9207dc2f181d92832130c35988350eda084419f454380ce1e7c1538eb48a7f03842ef43ad92d239a2164ccd521ed05c61d681e30c560b2433386690b2e53040b84505a5561812218c431244513868e186e3114512ee3168824894b3bac3638eee87170e2c6aa8d5d094a5f6425cc2f7068a07f2252ca91013235745c884a5198a12e45fc99011a82135462b870f0d3e607448c878b0a5e5c84a8d8c9689732a4404c838b1aaa357438784a518ae350426a84b918b6325a25cc2b3280234a4c3a8b1d032e036c89c82c6894b357454884a51a520e2c6aa89e10e1e02645c8888d0a4a139cc3a91a91a1a2fe41538cc5217a0a641b144a5893607ca1c5cc5701320e2c69483ab1522138437a84a4891b170cb754417a74e38dc302438b9aba1c3c04c8c5713c20e2c2618a91172217d40f183e9082e325cb3c8a5b163a46a4bf0846db202331220bcd5d00ce316c662876b17f10fa62fa83d31a1a17c41d483e90ad21f0a1c5d159198a357462b877d0bc61c3c04c8a911722078c3b58bf917d2642c64b86592cf23434bb58b1c8133357404c8d5b07160b0a1ebc2cb0dba1e3c40881d287171c3c34f8c57071635540a18a911a52541cbc28cc48717083c1eb8d590716642c64b84171a523314387869f18ae541c548441798ae0acc2b78689172226246a087890d3a1c8424187de8717))) (q (ReplayFast.packedGroup 6 0x1c941e281df034e037a1e2c35b027a1a343478c4b034e30fa1b8c5e7105e1f6c34780830bc61a340f181dd21f60dac38f872501c24deca5f8bf72d5210721b5cb3f1b290a86346868b0d1e2a7c527833f320a0e540f18b3f21f63652144c6e90d1e35ecbb741c38d1e03c4adc8d76825f13ac50741038ece19b4339812f013602748dd810306f60dc470d82ee820704bc6cd8d8b23760dac0818d7d1af21a2c54f868f021613d46ca41038d161a343478d39153e4c24070866d0dd219c416c8187031e040c4bf96670a2a328c07881c3163e36c408c8288825f1a2c23d868d025e028c15080a1055a162c1e289790a66381c26d9238878b1a2c34783c52ac2116c826412f8d162a7c23d868d0dd21b8434786e7025e0a84156841706f637d46ef93091a7251342114417825e0a843458a9f0d1e348c25c42a18d160a0415082f9082d12e6345868d0dd21a3c25c91b1289a4c94bb78afe89731a2c34784f51bc904be097847b8d161a340458089011a02c48d182a308f612e42a9c0a31b0112e637384b88a8b17744bc41c38d162c92097c68d0cde19b4345881d23f20aa409781c312f114de3458d188a6719bc3738d8c89b719c485544b99a4a0e5223dc68d26be59fc0f64423a64a03846dc441d8d1a2eec5b081dd1829105e336867323cd04be346868b025d102e3458978874f1a2c63381e3028d044682a811087130884ba290c286ef18ec03b840a86bb03749a8435195fa409209ac53502690b26316949684f3035c13c41d781220c74a3881d6855f024418e81d682970aec0a542858dba074c0f188cc80d701ac0388f53057650b49649851025235c213ac76328d615ecbea42238b9e1a3404186a71e0a088c0f3860919ae5e0480c424b864a2e52120c2a7206507ee27991588107020c0fd42378bce20bc3c580bb234264d2041c0830bce20bc3c585750d1a07cc3538f0503b202ec8d086fd05960b141588681046e600c62d996300f2107211bcf0503b202ec2f3882f0f16020c16591a13006179c417878b1e0a076405d800101060b2c07281f30d561bf462d8591159507ee2f3882f0f16000404181e9084202ec125823d18b6078c4c498030bbd07a62c381bba1f60a120d2c05900b6491a08fc2c130d103ee0398633024a04a40968057063e566cbd084412c4603eca5e822906a22c2433e986281070004355808318b602fcccf82292bfa316c18f95cd0d4e1a342ba830f083a3c12041c1e9046e175413a80010aea18cc2f388390f6220dc40188350eda20bc3f8878b0b0e04f40f986ef017616940ec994723420b1416583ff081e136c4ae8c73177a19a415b80d7192e069448785070a6e14cc08f824122f60a64b91962d037607ec04142758bce20bc3c580bb17ce0944643423783d2000411b8cbd049a179c41c87b1105e1e2c05d8c8723425fd48a9424d97ce108469742378d56319c00081f303d218cc11b81d910b2035ca50824c846f161c2d785e7105e1e2c8d08587326a0b141928077046d07a61ae81e903b21aac63385e7105e1e2c35741e9855e179c417878b06ba076426d87db0b0e07cc35386ef1d4a09d4346857526e20b242a781e903ce02ec8d082c50cd20ac4250978908520e9c2118099257a323a164c1d9250a02ea13ac5e7105e1e2c2c381f3059209d42d78c1486bb0abc0f98f0506ba09d45369639321d09d636b827486bb3c1464085871d4a326a157d3c70bce20bc3c586ab18ce321c8d081d91e0a33f4a6e8d2e84eb179c41781f32c390946b90833e8357179c417878b0b0e3c140ec81aa849b00047d0424b97ce2fc48c98aca8357153c2d74049809220f20c2c4b9030a4da20c5d9271d9906160c293a70b8636a20c2c2f7068a0bacb7c91de809338dc024411b8daa596a057c25109e9025e815835d1e5a3d2a024c049015e025c08d897900021c446fa988103da11ea08dc0af0092180a04bc0af0092180c6d4864d31b21a9c0248711012e2b8cc179972812f193c32680af26d20614939804912f20ddc1bd80011d5a025c05194bd1e5e06ac59d8c0512824d2c7a840af8092083c20b405383da138a024c4b9009215d431886090b3d01266d48c4930aa012405781ab01124dc4000958732824da4380806725ba4d7408d8a2309d613d40788b1300a637143094049a6e201243278be526d10126346871100920d1438598990a8e5012024c7cf008e18c43468711271e4ccc024870a8003000462480010d5613042f38da9105e193c782878b03b249d49a08723195104dea46856480a31c24233870680030004191813726f2092c000936900a206a46d481ab28da162c12686ab1c66194c9d6860308fa4464cb94051849604dc0008da926d20d142c586a706460934388936f20ba01448f4818b1b8e0e54a269325055e16c2125c1370bce20dc40193690a5e00046d483450b161a9c191824d0e222b4c0339379049641740288323103a31bc904806d238254b2125c1f3032642e42b241379b520d143538001049a1c44cc48137049618444cf8da9068a0c8c388936f20ba207474c80b129c5092e3479369068a1a9c191824d0e225f8496e899f072a062c12d8164826f00041a286a706460934388899f070d000671b86ab0c0600042a285e7105e1e2c4188067049a1bbc1e980990d0604dc37d80bb326a63dcc9e8aa52341) (q (ReplayFast.packedGroup 6 0x2fe41c586ef06b61dbca388215192e0cb42188d4082ef05dc2f1833f03ba1dac5484177a72a3552088c38b0159040e0ee82990d12433486e40a9a34e20e43d8882d217e20bc3cb976722662c5471191bf0b2a05dc13b80a908a64662056c2391aaa02640568d5b0bce20bc3c594711e0a076462b91a1192d02b65fc8111017e15d4318846d1ab6179c4178777015a3c140ec91711d86040cb5240ad9ab6179c0888271017e20bc3c5809904c23574056823d037a315a138c111198909866ad8099022202fc23685e710721ec48df835f06520d940c98c97063e0aec188822b131a3c1211cc239022208f40f18c568473315c11c81110b0a02fc6ad85e7105e1e2c2ef91a101ae044404c832511ba18d46ac8c970af601acc2683890d6508e604c81110b0a02fc1928d5b0d2a467c11e8c572aee589403b8e4d192e2ab4c2641118472356c0008d5d0132315c0338111192d08e611c8067192d08e611c8c5684bb15d43188ec3265a2dcc5ae42399ab6161c6aa8d5b00023574b5e8fda82af18ac36990eb1366055a114c4c5169d028618f82bb285a0c444938229024a0282119c31f03525322118c27918f1077e1d582c2827f20e43d8882f0f2e5cd48df88492e01026609f81df198a315c4468b1d13b6325c0ce82311ab608cc0ec8f0506a6355411781e30bce20dc41c84a71a82200c3d88099099a61cc2b5914906ca14f429c846f065508ce8d087931072179a118cc97027e331458e819d071605f46a041df846604fc6628b1d033a22340ef8d5b046255246a08239058613342b288070f6264041b2423998ae2c7454880db027e06c4662819d2a9215246a08f8b09a203c42779024846708c46ae9919027e331458e819d06c21ea485f86f71a8108c60ef86ef0716356a0efc1df18b6077c37780990d4e179c41b8803027e161c4468cc5163a0e84272819d2a6615942b58ce71a1a14bc23586e5298a1ed430d95ca83bf357409f8b1d0bce20dc4018527198a06749688d40837b5c8464b414d801a5f6a09fc14d1ab60004aa4814d1ab6161c0008d5d28fe113c13e806703be08bc2f38837100620bc3cb869318ae325c58e89db1a82223415994bf1fb60ccc26793bb29e221e409f80ab037a0c1a0efc14d1ab6179c417878b0002019c11881df01d261740ec854f0be108c60a68d5b00023574118823317ee2ee482a8b34846705346ad85e7106e200c4178797000235742c393133152325458d8d3f0be20acca5f8fdb099e521c09f8239060d08c65d5842118a9077e0338575029a356c0008d5d18ae2f6464b41a784761ffa0a6c1a701e2315c17b81850a922a440a68dd6834f2a4458e92c11e360b0c62b9679192d053606d80e1161504be353972a8207665c5fc40fb8b06008411582c1023e4b94a8640df905e20e43c587b1059604fc8a240ad869e0aecccf8f05124e03ec8e8406187c20b0a02cc46504b900a655080e11a750036345814d001a069c06f805903be040c6c98d831b0a09b4056868d03da08bc2d491a306b63cac8cb8785053d00360068d8700b208c48e9812f038e49ac014868d03da08bc0d380df0d16364c6c18d731b1e018492f842b1b361cc4396860b0fae36441e996a70b823672118c0df0d1605340efc103310a36020d3c68d0d16069a06fc68d0d16037c0d3c60312f2366a06fc0df034d070e6338dfb067d037e06f85c91b35069e08180df0b5201646cd85c31b3a364c1388d91088e363c32183be820700346c340df801a361c02c8d930d1a1b9c19f820d1b0239dc2218d731b1e10ac2c3853680b3003402c80df0206361c6ca8d8104620834346868b0d1e27e2081c0df0d1a1a2c2fb80df0bc6016400686e90dce19c41f581c303be069c08182611c92186c28982331b3108c66c0858d1b1d040e1f5810304620a1c346868b0513019c05f42338d165e3a118c3eb0206077c147845b00b21b9c119923505120da4118428981be161c3458c0484670164346868b0d1e020c2a94231801a08cc6d58da50462369a0efc3eb01be178c346866f0cda1a2c2eb897883870fac06f85e3034e392422c86712606163c2a441a78386037a081c0df0bc61a34337866d0d16151206fc0df1b360fc439740df80b236040818d9480c300341058d8680b3018406f80590bc6069c1fc41c38d1a102a0d3c68b0d1e13d206fc0df00b20fac6ca406180b201841f683eb1c06037e345868f09d5018602c868d1b22366c1f8944d1b2a037c6bc81a71aee018425a91df1b31069e346868f1b9d037e346868f096e01846e78d7680b30b0c39780df0d1a115c57183c8801b0164006868d0d1617dc6cd40df9b3636441ec8d8e80b31cbc006c0df001a016400e8055266e4d4a097c68b0299040e346868b0d1e30646f989fd03c643ec6a340df81be621c345868f06f604ba06fc1c30512360408181c30d160a246c582f905420dc408181c30d160a246c582f90d1a037c05182a106d61a3434580a305f20e9c346868b0d1e351c6898d3118be14a4a0080671939037e144868b1b160be4150868d0d1e020c1ca80df06e20dac0d381df0e490dc6345868f1a45077e349868d0d1e2d345c78b80834f1a3434780830e4a1a4c2f181a70e3e28343588d892cde5aa44fa41a788422ca206fc68b027a0a246c582f9072a1a3c04182a106b61a341b88a4906d6) (ReplayFast.packedGroup 6 0x4e641ff899d00ba035c241940708d6096c17c912b14761c6caa4851b0a021fcc3f8912f0ffe2e742b099110acd096e2598bfb095a19ec9e792f30cee1b3416491f3301d093e256867b0c765e0c03b8325331a4b147c642438c765e0c1908067049e12b4c30824300ee66347c6837d29a60e02121c00d0642019c12798610c76442497985490966090c5fd8829006a09a41be980c849f003404a82430c76442412782732a92096a139c00d00ee0c8431d91092f0611cc96c83772ffa25b407581271f2e009a12dc00d00ee0c8431d91090a92304cc3082731f21093e006863b2212096caa4824e84b7003431d9109080d093e00680951e36090c261826f07e20c8431d9861049e44242a4825b04d209ce1be8ed084b7003412d84ab012a3c6c12183f10c765e0c9b180751e0208644bc425b801a025478d8243098609bc1f583f10c765e0c239910925b212c402e832b090619ec249825b24720ccc1ff844100ea625c2bf8a6a84b7152412d424f801a18ec884882925b212c42a484830cf6093c12dc5872a923c02127c32b00ba18ec91c833307fe110412792468487025431d97830af24a8c25683f12729025600680950c763934bc1844300ea0d1cc60829f09de09bc1fb93630542180c2bc8daf312e3384061825b18920c84a9c866b04860d9c13993d90cea0dba139c00d0c0618eca198daf01ae01d41e883ff1c9a076412781cb129a0b6c894827285271e243c890bf10061bcc8b38b2684e70174b4e82930c7a09ccace805d066e122c818830703320b2c56f433798a22c5cc9e8c9084e7179c417882d0f1642fc3a38a090596314a121cc491a1e570c1218c47301d096e0068095068e18ec22198c109de0a7c1fb86031b5e01d472697830af2625c06192a326c60a8417c83372f8e09cc12d4347801a44a402e95db012a18ec221807507a20ffcbc18e4d26c62fec26184ef04de0cac2bd82192aaa120c0bc86472a920cce28087f30fe220c43ff85e72d010b9e2589595001502568948094803f00340098023003e2754b88413783da0a9c5439905157640e2057c001015d0256006863308760d1c1998095096219ec98f813728520fdc0f688870ba64344a198b62826f00341a38095096219ec98f84930cee12cc261863308860ccc1a980672f0610ec20682a100ba178c1f782e70bf65244ad3843703da15249f58367174e382c1958105030204dc723855a85cf02541a384b10cf64c7c319844306660d4cbc1843b081a0a84204800d092619ec31982e70f9657041b38ca91c16507c32a40958c660d1c199843b06d6011c82b809516ed0dae006863308865e0c21d840d006a0dac1fa8617054220ec34086a70d220fdc2f18219098618f406b834706660ffc02e82e703b20dc41bd8c6705961e2485f9135230656921bdc5e722e620bc3f895b32acd0dc691c95b32c2904de73280a30e4a14d409b436b801a016444383fd09560862199c63308761034a1c87df09de19ec41d8333263d0d4e00683470c6610ec20684432f060d4c25684b1006a086414f83f706d6639c31080c305f2343a1b5c00d081a18ccbc184b1006a086415086170d021a9c17381ed1042267438a8a3086a70d1c319843b081a19ec98f836b09560d4a1b5c00d0c66110cbc1836b006e002c0e28bd486d719ecae180be868f0d1c1b584b10cee50e425986330876187430d844300ce474c14395c316ca0a7c5bb436b896250e4319978308860dac00580bf006e50521b5c00d039a2f521a3c00d0c6610ec30e97830886103401a8347095a1f7c10c829f07ee474c1734347801a18cc221917f006a10ec30e861b2f06103420483ff090612ac66b98c1038e07342fd948321a20dac17c83671c6e0d1c02e95490a3614043f988310bce028c57a904e86d700d45fd435390760cce02c83fc865726acace9599270e62a2183c05d0f121e4c89a88390a02179c91c42c9a7a232b2160cba90842312a150c67f15a250ea14fc3eb319909e6bf897172aa909c64228ea70209092631a88bf1ea6089c60590f5320508f69b8935e82eb0aec0ba423988ae330a0beccbb08ae57c20bbc61518cd05cec768a8c82233b4c76783df1d9102b635186ca81334b844f1405d82ee0b0c056809900ba0c8c38993a705ee05f42d48239255611dc088893730ea16749f983cd110e0f3c0128013013e02348fc820500fa5c2c0b98b7482230264056805d06461c4c11c92ab1a1a05dc16181111a5232cc6a0423982fa16a4056817700ba18149d3417d813202b402e90e3015a01749d3817d0bc64b040bb82c31aaa315c64b833f1a1a55dc0f18a7e82fb02b42fc8d5880bb017466241779522350402e8cc5015a4b0478d81f31a52325ca008c5680bb315c0bb82391522068c0be81110da61a240568099059218b411e833f03ca18b41ad8299228a1eac3d687770f165f14a318249059617d402e80d70586337cbab912a847b1b4c0f9954b16fd08e60be8a9102ee068c6ac956b06b608f20becd41152205dc0d1827102221bbc2a4823927f214ec0be829f04f20b0a14fc0ad09de34a213cc00d098602640568c97028e17d41f48f011da21b0c07e427789ce0b0a138ca9102221bbc2a496211a8209862688efa847308e408886ef0a922fb45fb8b8703da3a3211cc58502ed06f6b99833e82ef3554056809902ee)))) (q (q (ReplayFast.packedGroup 6 0x2d435582c30bce20bc95c83ab0bbe035c3c591a12c2e321a092c125016a02ec2c385850d56182c17c812a828f0adc3904125884202d416185870c761614355860b024a61ac13984e515e5049605a86ab0b0a182c21085870c76049427b8a710846423a095c6f520850496210863b064209a42108075016a1aac27b8bfb028d02d605d85e7105e10842e2812b057602d406b85df03b264fa05ac325012a4de403b863b1172059c092821f016a090c0da421f824a087c9d6412b884202542e280bb0bce20bc3cb878b035e0c949bc807710721ec431d8a550256177c06b80e11172059c0bf8377275a0884598437783260a541218365197904ae2f3882f0842171404a80bb0f2e1e2c0d785c70d262954192937903b2078c6d08b5b0d6201748c68377044a04ac01345c78176179c41787970f1610842e281af14aa0254041832526f21f6c645985f01c24dec02e918d06ee103c2d78a168b8b02540a3d5b90176179c41785df03c6051c21045b1a6be3aba2d7c2252d110efe19183be8b5b4b94523805c884310847d685e7105e1e2c8be8067177a468405d45138a2601722cad44700b9164685f8c308b1f1a0c402947b2ec116360c191172f4511e6161973b08f24fca2c5c7632bba4a749d98d568acf570ca0a84ad0d8e59121b9c48b2aae469442881170fe20dccc6d455b832e036c3564231a6fe07641184545857632c4964806b00ba045cc2685450fa1154e43e805c8a8b1eac3d487f1217e53cc40d45438da6146c29a8d03107e196c89a881a8a7b04a411386b52652188c3a9857b0f8114e6344883e82230b0c27b81108a6f0c74ac492108a6719247a9984d00de50b227ec07704660c7410f831089cf16fc2e380f481ab03549524337850e439c19b41138dd6044a26dcbad01ca2f9a25cc109157511ee72b84ff1dbd11c627e8a0088df0c94bb7446d8b5a1eea1a9c4910afa0d4a0d7d1a122a607640d74453a7ee01721f4c31d07d100360069948889f00342a14447801a575218cc00d063110d60068e10886700345b74423801a50ca20ec00d14590eee00683ba883700342e54417801a4272206c00d0865102e0069772880f00348684007801a001a10cc00d04310fa6006987e87c3003486b43df801a3ada1cfc00d073d0f4600695ea878b00342e243bf801a43da16ec00d05b90e9e0068f768743003470c438b801a4f221c0c00d2a390c3e006830e85c30034170437d801a455207ec00d01f90dee00697c686f30034bf74375801a5c721b8c00d1d510dbe00685d086d700347514367801a27721a9c00d1ce90d1e0068946868b00344ac4337801a246a199c00d12ad0576006815c86570034ad14307801a5bc216dc00d2cd50b260069536858300349ea42a1801a4a6a139c00d06e9073e00681ce84df003492a424f801a4c62121c00d06f108de00690c6842f0034884415b801a43f209bc00d0dd903d60068680815f1a1457c40a38a36206cae78564812b03d405180af012a5fb405f4095815e03d405182a700ba02540d880bf03da13bc0ad821714a217f43878549026e08dc1a482d91282261c732421782b6025405780a301ea02fc27787df287226749b1918b0d86003433d81ed017e06c402e863329be43dc19388730a92093c09b415b815e028c07a80bf0fbe19ec04a9439133a1a8c27794590d9e439c2fe94de815f028c057409581460254057c14305f2090a04ac05d0daa03d404a80a3054e11cc23a846b017e07b4a1c87df09de03ac076867b0cfe1244057854904de064c238814f02b6475c0da948f01de060c49390ef1c160734c7e82f3042e1c944a889f517da146c1968df92295085e2a481ed042d09be07a8095014611d423980bf28721f7c27780af0a9204dc0f6805d049f085c11bc2a70e4a2cb429a902520061344c514217aa923a32057c483017e017410b8c4d0e1e1df42f180af0dd6057cbc18441296a0ffca1294e50a5e063c11b8a4f067e2954c828abb14b508de0f682a706920eb459698a309a24d0a057c00d0dda10cc21c841b14b9028e07a809508d63c6c12780af095a12cc979867700ce028c1a282368147017406b81ed0a9209bc05192391d1909be2c385e7105e1e2c5ce8a0309d20b0489e896f192508de0f692dd26d21c44000899f031e2a7c0518348815f3c6c12794e701ea025423584c304de1fac1508237015e000471a423780ce0174aa482731c6a02ec2c38237227a5fcc55b42a18fd6017404a84c3049e3c6c07a846b00ce18cccc482731c6a08dc89e872484e7017436a94e70a3641e402e851b0daa48e4423425b859e0a92127c09504b6093cc4d83f12d15096ec1483f1138d093e04a847508e6234c1a086372bb603d40f5927523a20af40e2899119520fc42568e0b2fc6026cb4e4243abb6025469383f1095a1f2cc1440f5801a025423984750486093c27783eb07e20be469380f52eea255c38a86a704b625e4769425b853e4fb49d640f58c765e0c17c8c0b1a4e4d8c139857f053e0a8403a843519ae009c00580f5214e52d412d42a18d520be4693926727da097c41492d909624c9c12d429fa2be4932139c1b105f225e452f901084b706c42a49549201e3cdc848424f8486025425992f3280e093c636863b2f06025497984b30486093c5fd84ad0cf64b1401a803904be08849f282690dca) (q (ReplayFast.packedGroup 6 0x1aac304968b014702d46a280df0146020c05480950bce20bc05a800118b6326c5ff883710061fc45908cc92f7a5e1c39a805c8153179c417878b0146037c62d80bb01d260d421040a3814602d42f38067105e0ae40f480a9160613e2054c0df0c6a02d400486ab012a0b0c30394f52d8602a46a280b5076e3582054c5870d563ee2051c0bb016a161c0df80a303562c8c69998c707a9028e2f3882f0fb602ec05a80a301522ba4bac8c8c8153179c051882f0f1602ec05a91532f2a55ec0548af6837f179c417878b0b0e02d400480bb037e07041098cc718e232fc8d081d903ea03a2109c5e7016a02ec05484a7193507d606f863500121aac04a82c30c0e5b0c1db97648153179c417878b0b0e02ec06f822f067e02d44548ae92342076c05441c1817602d426b41bf816a359c0d5c0df1ea60ca418e82270bce20e43d880b50c6a070431e8179278a0a541af8cc8833718d415740df8176037c071c5e7105e1e2c19f80b50d5602fc5fe80672e42326a06fc009067e1aac2ba81bf03ba037c07181bb0bce20bc3c591a119022bac29681aa81c7037c19f81bf03ba197206fc1bf067e07742f388350eda161c033857500121aac11f824d0376639402e957501be2bec14c821281bf0cfc0ee882f0f160b1415a82b70cd20b2c41c87b10fe2002407280e31a6a32f469d962d228a037c19783310336141c28481f5102d09360df833f03ba179c417878b059608fc16286631062161c341824d2a6a1794a3d873d32c60394582424d837e0cfc0ee85e7105e1e2c16580d7047e0b143348663106215d4318868325b2612c02e90450bc908fe318857500123c14ae086ab10e906fe2ba8009067e1aac0df8f0518062b2c0dd81d9303e136c88241bf81d20764004833f18062b2cc0f882f0f160b2c06d8a4083770254304964c834b300c14c8cca814702d46998cbd187e16bc586400980120af415d82b10bce20b485f882f0fe21e2c11f857b067e1aac0518633034a644c05f840f000201740df8a47090202ecaf2824c834b028c004867f047e1aac14e81a52c3202d43558cef0d56182c2c386ab09ee3bf20d2c57b034a19fc2f3882f0fe2161c04a911d043229cc02e81f3016a355cc9b83ff2eea06ea14ec23f0d56020c0f0c0950c2106fe05a8c012bc23182051c23f037e002415d85e7105e1e2c11f80b501460e540ec829d0991028e00482bb047e02d42f3882f0146078415c84f9064a18d435582218e2a04da0f0c0090576028c2f3882f047e02d44ad82bd0cfe020c64d86d709f21e2c34186d7100a29b4953974b22a5028e00482bf057a19fc11f80b50d5607cc5818d0b0442028c31a8f850e2a4a9cca540a3847e06fa004c23f0012028c0dfc6ab15a602fa06cd12900b9028e11f80a3012a020c05a85e7105a42fc2bd80d9236a18f46b3928d27150366051809503e6020c004857b0d5203d424185e7105e1fc411f80b50d560174b238d570a02140c1ff8117322654e405f40a38af600243548587047e02d435594f50146558c30a80bf0c1600042a484f72161028e35584f1047e15ec3248009010602d4a7a81ed0d520dd431980f50906179c41690bf105e1fc42c380bf0c16019cc90857f20a263ac2d68724801b03d4c28932901b25ce2004c6350af61aa407a84830bce08fc05a800d0146020c0f990fb08460c6400480d9863a4ca41138366801315ec35480f50906179c41787db0f1620b42c3823f0b520cfc05a85710d2614ec68f89c9191a312c68284a309420784bd880d91fb60e8c0df80088ae3020c11f80b505721f6c3c585a9067e1a0c4f98d331a2a327c6a48c610946128415981e10d2e03648d083a3104e076c004c57100110c66006823f0bce15ec35480f5090618d4051808303e602d487d8423092e0c6428880b525920ae431a8837100620b485f882f0aca064c6b3938b0c7a05e475584f9064a5c1218cc82d217e02d418c4423905a42fc41787f1016a01746ab850107fe0c663d1863d2716359a051c57b0d5203d42f3882f016a558c248824300ba4b4c68586d509f100364ad86350af61aa407a84830bce20bc3f8823f016a1aac324800d09260254ab1837500ba028cc5484230632185403a96ad24cd185611f80b50d56355c308c60b1221108e305857e81470254354832500ee13dccc682011f1a108c7bd400d8c6a15ec35480f50906179c41b8803105e1fc405a808321f607a41928077001a4edc02e8d5721e6028a0f4c0b503d117c62f3882f0f163c140ec854f0b0e06ac2c745ed812a13da2e8ca552342293a2e5caed19d2322a2e3cc1d15d5171692584b08b5f129c64144e5a34e20bc3cb878b1fb606bcca244cfb0f20172210c0b519350eaeac0844686ef020c00080950d56161c11f860905f23b4a134d84d2aa63d4a121c48f092219ec31a8f711f7902d605a862b0176390c19f42219e520e5210fc24f043106d606b813fa5b20172092cecb01e902d605a8125027e019c65a412588421aac1ad812510d604fe0da80bb0b0e02d46838697099e1bd47ba4125816a346c2c381250176469c82a82b3027e3f6a092c125036b02d46404125816a10847a983290c8a341a05ac0bb0bce20bc2108585024a07642ef80d7289a04ac05a8421063a0aec11395892a224cac91b412b8b5e4edc03a81f0816b161c09281d90176) (ReplayFast.packedGroup 6 0x12b2326c0c51259191650f88f714c1190e37781a1094209340228c668c3b44d485f857b053a17bc1ff861f304618f4aab81e8827324b409c8089134e0cf405f4615a6fe0682308c6130cc252b222ec09d011a024c22e460d82f64f62303c22103424adc14e45218a42299a2fac38d026e02c412c842487cf3c041f38e6081a3144c28c80d111bd17c689a85efa1660a722f3c6851671179600081e318cd173e2668a268b9701b425745c7863e04b418b45af85860cfa2d6c45530ed169e22c9258837f14d429881be8a8f14ec266978687a7103c02e43b387a60eca157c3d3055d0ef61e983bc858717bc16144fb8bea0b0a1f1c3e305850f661ec82c289ab135416143b7876e0b0a266c4cd0585126627d84988a2f13ec8b7413989f604e202ec51700b9146628c805c881f103c02e441388260172093c12700b91446288805c8a17142c02e4415882a017224bc54700b904c6098805c825b04b402e4495892a0172222c49700b9075e31881d6814f111405345998bfa2de22a7c5750a9d01ae02a806a8b1f1c3c71445818c66307a2a4c4c50a9109fe02b827e8823160420845878daa2a8a2c1d74f0585148e2918d5e8ae3648c6d1411d8a4604722b4c0f11b75153e31889f087770a341dd440b857e102a2a6c581223915262918f5e8a5b1a94a4845218b0a259228ad3710fd10a5e31c82968a07140c3fb87f50f3a2154bae45098a4214543f585088a43088c29682208a2b017429082208a13037c29582208a0f352c5998b8914de2d2227cd8dd09e60aaa1d4c3a9058513b607881b1143a22747c444e98cf66192213d0090d8e4072211c42705850fce1f9882b058510860ad8f28836f462c71d4177998613ca0b7c1770382108c0b78421036e18ac2cc44e595660b0a26dc851228d00060008d648527000414944d780025a02264c0010a99129e0008a9e89430004495448f80024402240c0010e4d11260008d68884700046b64421800231fa1eac0012d910efe0008dca8747000463e4395800265021c4c00132290dfe0008e3486ef0004653436780021e7a1afc0011a590d6e00093fc868300045114335800260ca198c0012b150c6600089348573000450342b58002264a157c00109d90a760008d4e84bb000463a424d8002333211fc00117b9088e0008d1884430004592421b80022e7a109c001179d07d60008cd083d300046b741c1800234720dfc0011aa506de0008d3c835700045df41a18002328a0cdc00112cd05de0008c6a82df0004593416380022dea095c00117e503a60008b8c81c700045d740df800234e205dc0e1298502d60008c0481470c34a6d40998a2a017203cd6f300b901b6247805c809b0aec07a40098a4a3442000c0bb016a01b403c8f0503ce076431a80df013200042d38fda800301b431a807901323e1405a86ab0002037c2ea8f0503ce173c9b880a30012444c640895d1942323c6a6883710061c540718525009a1914968908306b6236c13e816f03420cd42b440e380da01e435580b526e217547de96188133037c2c38099014602d478281d91fb6321a06fc0b51e0a076400080a3194a46843c98839013202d403680791e0a079c31a800100120cfc6a6981f0b4e34da04cc5e7105e1e2c2c3849b016a01e403685d51e0a07640518099017658e42e840b581be01b400080a300f2002405a86ab12f2359c64d84e518cd020e1928077174a01f4a2681f1007204ac224407d8c6a160c0bc822507124432036c08300fa0004051807900124dc431885751e0a07fc5ae80e31682102493a80e906460efc992844900da474c1a0941b013645bc0b1961e81d3002478292750002028c0718b4100ba01e42ba863100fa179c41b880301d2004401c80372c6208b4235809b22de07cc0b081930ad606dcb1740e980123c1493a800101c618c42ba81ff0d564744023941b0522086a071c0a300023c140ec807d0b0e17c404cc001014664c405d8fdb318901f600080a300f20024355807d0026020c2ba8f052ffa06ec12e407d80fa020e07180ba80fb01e42f3882f0f16161c00080a300121aac31885751e0a07fc0dd81d922e249d412e91d10a9e123c023969d013218f4881809b00fa020c1f085d12c3e13a41bf94ed01ae03a484195b31876163a074c5e7105e1e2c05180bb183a323a041c6310d5600042ba8f05001249d40ff96d880031aac000808301d21a9c0bb80bf0c6215d4782837722e24744b058ec282ef03a400086ab017e020c051807906ee5ff45be40e98d5603a427b807901d202d4000832511ba05dca7a80090d560be489241778c6a08bc3558575044503a62f3882f0f161a9c03c83250106000446e86ab012a3ef407485751e0a03d40ec817681d3000406fc6ab05f2161c00486031da5028e0518c5b00f2028c00080090d5602fc31885751e0a570461540a38d5601e40518631063e019c11040a380f20c7c00480670576231407480df014503a635580671f3d037e658822700d64b24ac4984d025263bc3e091f7249a1834acd99428147019c7d040798012037c051807918b6066a03cc0bb0bce20bc3c580a30b8e02ec03c80e903b2179c417878b0596036c2e840a9924a321a03cc0a30aea4dc405d80df0c6a00240548f052c9a02540ec85e30fd2020c03c805d1a9a20bc3c591a10b96120464340a98012))) (q (ReplayFast.packedGroup 6 0x27ac8a787d908d644d428083ff0c4a474c21e40338a62121419a87ff0fb61fc46f185010066100c3e483b2866b15942b080ab30921f543e987b70f8e0ecc1c9803313290bee29884850fcd0ba614e853109d615d436e862909e259340b986090c3a1ff42b0846b055508962ea93710c52037c28a82210342319c2ba95c72f2a1cdc3c4840f2322189410a8225250e045c24a8519088a009a0ccc29d01be13d40f984eb094e0ba407884a727de1f6c3ff82e901c2135c11081990a5e3e249b481b085d3500434581a0807b0efc01e425184a202d20dad73d0a31017e28d88668093012436b81ef0446319c247868905664e9440481d90fba017c06f829d09d64d6c782800080bf017c6338049091e07bc36b82b3036a44fa02fcc670092123c0f786d7056644fc06b8689107e44d414e97bd0442020419a8587098613ac12184ae80930ba40d0822300ce1a2c02482a7016a319c19f82210d120774865805f2a7e3772024c29500920d9a174cc5b0341085e08b852f0b2907be15c8389072a15d40f7821703424ca49b984150c19085e1ca8629042e319c1ad82fb05d2037a17dc2fb06d607bc1c48575072a0ae4036934f06a61a04930849486d7319c159835b058e1e44401824d04461b7414e84a709a2068c954842905f2401a1adc0d718ce19cc1a9c389072a0ae467b4337882a009a0f7c3370f221f840f780df18ce58ec2534337866e07bc06f86a7072a0e24633822118920d6c34197d703410cde633868b03420acc34681ef84460e241ca8c6703de068415983372d7a0b1219bc29d0a6215d415c86dd0c521e243c89135100617bc1ff841f0c4a158411284c30c9d07be2ba932903de0ffc18dc5f10f110ba601e829c80a34964028880e84f317e42fe86a122b21c4c36382e92f163a4499a8ee703da09e41c1831b0b4e01b416b84e28637456436385fd05d25e2c99a8ee70d421c4c2fc81ed04f24d141c6831b06460d4c059838306524d642d48337012e48149a680d709560b5c74a970b0e1a2cac6718b2886a73a4423f845524ba0b9e72a859484f33b9cbc58e9131ae39eca5880b7280a5fc40498457070a0d4c173836b04f10ba68ac86c71d9a0ba42fe915909921b1c0c2847911421d8c21d84ab0a26139c27fc14f1ca9139e8838cc2887717f426482e90bf24564363818508f222842e48b5709623a045b6843b220e090c0f644c98bfa456436388a10ec61724174843d17a6101c258443badd23b442c584258dea39fa209cceb067d0ba617485fd22b21b1c35088a116ae1724b7b84128323064492c4413884a2b12174c5fd22b21b1c38980850116022404688a116ae1d8c1e48cc3004a0c8c49b807f05d23d5c2fa8165262a6102174c08d0112022c04291ff00fe0e1a16bc2df09cd08ce74083c8843361ec19f417db1a639c41a18e6e82df4f140e298a682731d8c080843a826334048f2410182fa11da07dc67d0cf2176423282a481a718ec69240cb84660aec96480d32c6a032c06280390261032e069984d044e0c74ac4963503b23d4c15d92c92a2618d427f80010466142406582d723ee23d4080815b009a15ec4bc8c67289a04e4794840f02de0e2436988248197034cc268227063a562463380cb23721322065c0d32c6a0764c2682bb25920c7411395131ea618d427f80010466142406582e9125a2ab426d8389001a15ec30189791bee2092069c2bb2592089c18e95892a263d4c31a80910466034c0078069125a50b41248b3d082619ec28940d3846603ec15d92c9044e0c74ac48635012204c406980cb043e343cc77413185764b24113831d2b12544c31a80911ae21ad4c778101043d03ee15d92c9044e0c74ac48635012208cc07d800f004604c410c807b011a195210cc635012203ec01182bb2592034c0078f53044e08cc037942d0812188c31e86350122086419484490a06129a07dc22704660c7432d80fb22425ed232dc2bb044e3d4c16b8635001a35c401b85368a07088412681e9032e4ce227fc51502e9136e207843a86333bc427f8ef683370c6443894c303350c0e28d85350a060c0c32d84da80bf017c15383670d2502061ca82230d1202d4247868f017e0cfc15383670c6207749bf81a1062a0884040805f0d2736b4865468f891e0e5405a833f03ba019c30a468d81be4994253468b851218c418a46838aea0034a938f048d031a9ca1d80f48ce7037c07084a68ce3262410d431580ce0c5208dc6d50d121b7cb62811a8cdf1a24633466d91ae319a334c05b0a310a2611982888cc71184c3b45e791ae127c2f3465d80da12b232ad87711e914f6081833e862b0c5438a82c089fb170c27141a98cf619f460d851880ff06a403f4495892a105428c43b1846602d219cc31f202e04b40368519023e4a9c20a9602862b0c7cae6834f062a608ca4083b0862b0c7c353834f0ae108ce62d8233025a0c7c11398db083a0c5402d8413136a1c52119c1e90da651c40008685063e0ce4119822725920c5433e832925260e2431e87be84670ce407e8715057208ca19dc095331d0ce6a38800106720cec0f486d30a361a14ada433b822e07a486983ff0c6a019c29e433980ae0ce411180fd012a1c54526822b331d0ce615d805703d2088c07e8715067213f406f851b27c204d2119c077046618ec19d96f51c9a4f94a01464fa546) (q (ReplayFast.packedGroup 6 0xf614480bf003e07d43218289003e097415980bf03ea00cc66082b5012a00f400082130c5a079425382c509aa1e3c3c488110fca5fec03692a7096203ac07482c9232903a60748000807b02fc01e801f00fa1c5420e413585120682088c3a90a4a055a074c4490bd64c12068c03323421e2485f82b3065a51dc5b4811701d21a6c8a3852f0a82165201ec01f017e01f4065803d0a120e240cd8c67044206840008685017e0ddc36f8809225e42dc338403d80fa00f401980950bed00f601e81bb0222007c05f80cb006602540a88c670566180411081bf00da15ec09a840f0d22034407a41bfa47a0a720ddc03d017e007c2504111803e02fc0658111034100f605f803c8223066c088832d02a302fc0f44111876a05442248033012a1aa40dd922b05a604420ddc01f05f241da0a8c033012a054205fc0330092025405f844902a202fc0198049012a18042f5807d0c765b0c0dd8a71214506ee2f680328337007c12640bf80660784024407d817e007e00f804900660e2c04a807d12221304305416381764cca02fc06d00bd019e32480de803f019c19f801f02c618dc31c848f06ee18a463386890dbe1e4c0d097210169058e00f86290336319c2478162833718cc00f416382c6185202fc22516a630b200fc01f00bd058e2f2833e803f06fc0dd8389003e146ca73837700fa187441f401f8376319c1d181bf07120ddc03e86a9006601b409f80d7033615ec07a82b1003e4dd4284913e803f105400f405f837606fc019805f00da5e7c0dd81bf0712539c0e185e501d2058c10d85251f4d070e63381bf03760e240d0848f26fd017e1c494e706ee146c02f85e50c2a319a02fc0e92092017a0dfc1bb00fa4ed423b85730b3e13dcc7682aa837700cc04a8139037506f6036837d027d06ee019809509ee29c425682ab00da3a4492b81bf1df506be036946281bf01b42078c2d00ff103c112407d80fe01f406f81bb035e153c9ca407f80fa06ec01980df18ce15e4190807f26e24a8c78281d90962035c0de817b09a610541ff831b059506f60198c67035e15e49b892a3095a130c25380d71e0a076431e80950c7211243a080eb018a2a9c30d82cb0a3206fc149407f80fa06ec019937119ee06ec019807d01be319c0d7857525261f3c0de81bf1e0a011c8e9821503b24dc481681c301d605ec208807f127a045ca4581a08387035c30341bd80663c140ec857926e24a8c09f8415095a035c0bd84a7098603ac0628595059614bc3c8907b044106be31c84490c1216bcaf6811d035d06ee019807d0376025406f81bd0c7a18c42ba8f05008e1f3c8b891d1038e4f3c09f9877013e019c11641bd837601f401980df037a3c148b881d90c62440c04a81c303d6474488881c908c2198c19e813f06ee035c24783950cd9070e01981bb012a037c03e8f0522e215d431893cf027e198c0338b5c837b01f40de8f0523a6011a0dec1c300fa06f4782422580da144a0dec1bb01be01f42cd859d22e200cc04a80470f9e47449e7813f037e203c2d690af213e3dac21581bc83874e5403e41bd8066025411141bb80fa18242d184490b5e18248b883cd02a23bba0d7c477074642840a8c3b70539047601984f725e9037e03e803300921c4431b81bb012a19ac33d867507564fc203ec97900fa01241c581c318ce1124000856f00920e2c1bf8593102a1e4c8d081bc80fb07a403e85090da611244bc860318ce00042b78033053a0cfc29d86590bca542c1118629012a5b0c1db90472102429413980bb26823a6a03ec6d3089225e430180df18ce0c84000803305720cfc32c822300ee01f419d40df800215bc0e181ed06fe319c6f585932a16205428487930d1646840d040bb8136456a019c225017604740f781f301be1a1c01986d310821f8414e83411bc5047663381a101be047411086d700664d5a08ec1a10dae07cc05d80df0d0e00cc36f87930f3a04740d78c66823b047400081a103e600cc63383d526fd047601980df0d0e02ec0d081f30baa1b5c63386df0f26094205dc33f046208bc06f82230a521a1c019804903d21b4c36f879318ce05441d881a10176047414e415198ce037c0a882212f2a06f2118cc6701be088c2948687006601240f486d30dbe1e4c0a880b52e4206f603381a082a3319c0de8151044209342848033077e530cad681a1019654bca1e41bd98ce02fc0a883bf01be142401996bd09d618420a8c033049a06f40f4804903e6319c0f781a1046205420f7c6330629054663381f300664dfc6338151016906f6633824d0dde037c01981ef034212840de82230a5202ec25341bd834201140de80b483df1b4c1d88315063e0aec31982230a5214f20ccc40f0c660f4c28c867b176504d6319840f0af63c74312863d042a0c02019c033072a00cc1c48175034204d40ec8c6705660b143c887e1100600cc11181ef03d2037c36e829d09d627ac29d9636826b00cc7828388807b0ba40d04033833200cc1bf81e905d20684019837f053a037c36e84eb007a04d4207977485d3019c065428b8c520c540d04235a42608d4860403d81be00f4633422583d206660cc8c6680670894314803301cf103c3e785750c4a0a2c2d284db08824cb418a8dc2806713ac06f829d090a15d42c284190dba18a429882e92bb6570c224869d05f6039c25e83b90066) (ReplayFast.packedGroup 6 0x2c465e819d041e1eac3ff8361065202c400081b101e232f40ce86a31a4256e4540817309a2459c67f8f890a5e34ec3628708841f02c465e8c430eb61e2cadc98df22a60b1ca1e8c870562045c96441c9816232f40ce83650f5a1d2c0588cbd033a3484adc8a8109a204520e0c0b131bd05ce05895b902e506fe9bf8c868163000417b80b1038256e40e080b101e238b20c2c1df101502c60008185016104be34c869b1a9502c600092c1046202c400081c103e606fc36993a70bc6083c11a8cfd025e34bc32c833e825f0004bc2812e8163000411893a70162064c87180010bc607040f9820f045a17fcc8781c8845b000453c81c1150207cc107868922b2130cc938cf329ee15ac31487ff0fb608b2118caa1194a07040f98d3b0002083c36b86890e2603848a983e1225e5e6a0dfc0010da6083c8ac84c30e2603840df8612825f000409781c1016207cc0c9820f22b2130c76681bb2caa33f20e4c33f0da63c2454b412f8002456411883f1274d02c600081c9000202c419187130bea24f2058c0012dee00041918713070e0e3414193a9016204bc18697d1025a203c110c1ed1cfe088476840b180021c4c1918387071a0a0c08b8329041e5e1405882a9048a095c12c823e848b53ac00040b180021c4c1918387071a5e1408b8329041e0a8c05881ed047f05a406b8db3006639fa11ad0e30001083e11a8c37041e0704122823f188509160009785046108fe62e8001189e121452781c103e64564261862b26b61f643ed87e50ffe31a434d853b097e15940838522841f0f7c0008231041e07046218687046208fc191823532fe093211fc0010462313c8ac84c3038208fc24282f72f0a15a4ab68244846b00048718234849b313c00081c103e64564261871305ee083c93e8c68848b000452781c1189630fc56d835d041e318211fc1c1188508d600081c10462293c6278c4315ba0d741078c6884630724000422d8002456426181c10e2612a41f095b88437297421c847683f716bc63141c983f60706000821b027e070413c91590d8e0724277822d101e08c44508763079e0f3404e8023125a3952118c00122b20704363821b04f2334c0009159038213bc10d82790e26181423b97a531c108b60c28000843700048ac81c10d8e13bc13c81c92b760f34450800122b212ac0e08279039213bc389860508ee159c335821a8447461411242218a6a1c9210dc0390b8907be0f78e8e842757cc23b41f59f26053c77b41ef9d060f6474241c9800207249d341eb87b23ba20f4c0fd08ed07961f381e103ca0c6472e41e587c611ea0f0cef707c63b920e4c00106464564277871304f207242828476839300048ac84ef06461c4c363827911421d8c1e7922f079a089474081c9071a47e4c3a86048393000427788a10ec613fa0e1d0e9245e22820e0d3a7000106fe31483e0833704b449341738362297c71e41538002178c0a986e30159054e00085e3222a05cc0a9819b0bd2490c0d041bb81c208ec36d41538002178c876817303e6445427985fb034200042f186a10d961b9487684c3222a06ec6278c2318d2068c6f392ff02a6305a0ddc0010bc61a8436586e521da130c88a81e30376354469086d301c252cc2c49440837706ec65e80e1280252140a98c728377068c9cb8d3b1bce4bfc0a98c86834334bc6a28cc918ba4fe46b341738002178c88a81a103361a8487686cb09de1b8c37284fb03564a346a28cc91ace379c34d8173193506aea118000834300042f185af09de557a0cdc001222a35ac6658d4b0a76379c34d8ca10d4602b437281739b460ca4bf2915082a3000440f91c2829f14d4b7f412b829e06c208ecaa101d31344298902481c70b4416780e281cf00048ac84772152309c65a40e38002456415380d1867e032e000915903622af205fc001028611da05ac21d05550206298853518a5012674882aa807b21147054033867e078c64d401f8fc60006040801f000200cc01e80490dde0a5a040c01f007a012437780e8809300cc024809501690126000803d0066020402488d326424a8cb0c404980920702040c419016900f60cd803d0102319a05ac04903d101f602b8668807b00f4000863701cd00f601e8629072a01f40f4800100660254b458173003e0d9c30482a70a5a191c2c194c51d22169a03ec001007a02d478281d90aea319c36e86290daa0a7411a828b044201f4a2b863d0c3e0ffca7f87f3225e0cc4165407d90a21d6c2ad84a6807b146c633803d053a012403e854103d101f624586d50d1214e485f804921aa01f4a2b81e880fb0ffcc1b8000807b02d401e81ef00fa1d5405f8c670d1200cc14e848b0a12000431b8095003e5f7c1b382a703b2160c1228dc3042a11041ff8fa531ea07a205fc03300020254304811c80fb1b540f7850925d2319a01ec51b007a07a40248c6703421b541598001006644fcc5d937e807b00f40d0829d0cde57ba01ec6ef003e000401985090a3e00f4095823f03561204071869b0a82610c8a382b303b2574a01ec1a10a3e1424000803318ce03440ec98430445000601e838900fa00f4247801f017e032c0d0819b02a2000434286d3107e42fcbc9829c826b1a1436f883f16b21e742c8403d803e02fc01e807d01d3032c1af403d807a319a03fc07f01be119c2c0403d80fa04d401e824b02a1))))) (q (q (q (ReplayFast.packedGroup 6 0x164e59780008b2300040588cde8b1700040588c4c8b1302c4ba44587816250822c1c0b12eb515ae058965e8ad302c4c1645678162621a2b0c0b1241d156e0588b468a9f02c4c584547816247da29ed76b000114e605898a08a5b02c471c4527816246ea291c0b1181d1456bd480008a1302c4c2b4505a3860002281c0b1290913fe058937c89ef30bc00044f581625f3a278c0b126c113be058920289d702c448144e7816251ca26dc0b11111135e058992c89a7637400044c981622872260c0b12ef912fead78000897b02c4b73414382860002257d855000112a6058981a894f02c439944a181625c7a24ac0b1130d123e058895085ff02c417f448b81621f02240cd7f000111ee05889a088f302c443d4467816225f222cc0b111011126425800081f302c407c401581620052222c0b12e3510eeb7c8000885f02c46554429acee0002213d6630001107e0589610882b02c480b4411816257d2201d3b300010f9eabf800087c3520c00043dfa9ca00021ecc0b1231d0f5605891b8878f445400043bf8efa00021dcc0b127b90ed6058924c876702c488743b1a25600021d5c0b122b90ea62178000874743b4000432781620c9a1cac6d100010e4e3648000871b1b0c000438b8e1e00021c4c6bf00010e1e35e8000870b1ae400043838d4600021bfc6a100010df634f800086ef13bc000436d816232f21b5c0b119690d9e0588afa86b302c41ac435f81623322156c0b1055906b605881ac836302c40d8435b816229621a9c0b114290d060588a62867b02c4610433b8162331a19cc0b119950cd62fc8000866317f400042a781620a9a197c5ff00010c8e363800086431b3c000431b8d9a000218ac0b117950c060588a3685f702c45e642f98162333a17bc6c100010aa6362800084c702c46394255800207145128e891d7e083477c85fd055228949a5825f04c6057c07841c5800217fc12a82f9038a472c31c8ef91b6a0bda17cc0b100023be4744820d1d7e0a04153920f2aba168451d4255800217fc12a824d1d11095600080b10bfe0954153820a84ab000417c85ff04aa082e77c8e9f04163afa17cc001028603c212ac00104aa0c9417d82f91b9d0bee00081430162621cbb742f989de0ff217bd3b505720fda12cc259026d0ba67c298fe8573087404f8204856b0aac04f82da855302c4a1081e3287e2542151c0b114bd05a6192833302d204dc0389310853b14d46a8429783922c42145c1c916190a26144828a8527072450c428b81620a2c19481f3197a2d3cc948a7c85172a04058828903e632f4c9492a9065a201c3d89633067e02c4c6f8f53190d0a2654084d11a4109e6058991a84e70aec493811726aa04b212ec4dd09a230f212bc0b11981094e3a7856a825702c409542518162496a126ce9f04123be2123c0011d9a3be43638ef4848b072456a42418132146422f932e847f000405882bf00421a8c10282f12e1a5be2118c001064a599c277865c8323000438786a116ae16643828707078e0642116c1a31ce1017e06f96fb08ee37f4116880f00bd08b6b7d8dfd21525a4402f41fb8162054c769405f80be07ea111c4fb1acd085e04e808d013e116411141fb80da12b400080b109de06c443d813f2b7607543b192270449075600084c32952108a03fd4a9000101f60588af10481017e09f800100da03b4075807f0cba13bc02f86c10d8e1aecc1e83330c0a5e2c45087630b92089439c8c2c80bf0004076806d0cba0c94075807d067e107437186b70d8a5a4c05886e300da10840fd81d513ce03bc9a5841500bd07ee371806d08424d1c0eac0b12422099c05d8ce1013101fe06b81d503f6293c5ce8a45225e01fc53d852515dd07ee06b81fb041f02c40d18cce83f7000419f81fb012a050c39280b114a6085c1078c25196e149446b421797822ec45ef94c2841f45143d5878b059630ec0578c6083f7037c08a87490e9a1e2c3d781fb228a02c463b8c2483f72f048a98bb083ab02c419c41ab822e45ac096419d816207b43928af1054e37720ccc75f1006336cbc38865042d037e13b84cd151d019e0338c69016200045278235032e1c3c0d8852701be44ac52598d300021c3c89585e3033218a40d5891114d90666000870f2256066423b96e91ba63744129419980021c3c895891081bf0004527819909de02540a18a6d0002065c6278c5d09a21a1406f8dd52ca660220ccca4f032e292c6278c6303f60004c6e83b70461037e34288f70daa1972033cc4f0162149c377822d0832083c34d853b099a08d40ce85472d1a1ffc3fe832f0eb61fc485f95570c7a019c0fd8633047e1f3c311861f0c0a07549a5867b0cfa19d479491ed01be06648fb836d022e40145a88ff5230e4a0211fc3ff2b52103a033c63d0a76149c3778f1d2cea019a11ac0b1184508c6213901e845b00043779585045a04bc10786d308ee5ba40fd8c4f0a7613342e792fb0ac218f41948803046a3e8ccbf8841046237fc70087710d8e091c527423581621554611422d8e320004058820f045a1a842fc96e908ee56142b98c4f0a761334513863d0362529c2ec900d2042489c167826e8463561423b96e9189e13346e0422d841e02c4536958508ee5ba40d88a1314963744a7b420f800213bc256800109de01b405886ef101e293c0d88a1301d2313a0e4c33f0392) (q (ReplayFast.packedGroup 6 0x12e4ac7824d210e058c22f83cb0aa2000c0c78fae8973424c842860f0c2e186c886449b88920184182828f013602ec84990850c2e4b841c183e18656587a147c44907c202ec147909287c30c149a58205002200841c1831b06421b8c15a98e6873f11247678061060a3b241ca827d067e0e7c1f08e9509720d0c24d81a4897302ec146907487c316d46a584d115390e7e03083051d9a0e7c1e5833f08920ca424d81a5067235ac1f0832d19420e0ca2d449b80c20c14766839f079611242d585b51d2a0f8413c8443a1220cbc0f6858722fa41021f0c061060a17c41a143cb8892403c80580bb08be0b0699782c10aa10e7e2af8ece84fb41ac836845f2b1e4c0c0b1824d265e15447668fff20de41a40c7827d00063ea21cacecf068a41ac2ab8ecd08aa63642ac8ffe868b01841828ec91d9e12d46a585f5068a155c7664345860a112490e97dd06863a542da8ed486874d2c9a08383314e0c6a182c331074508ae804827920fd018603083051d9e26bc11540619d9e0dfc18d86e300c23b34080822a860b018476642db8c46189c371867506350b060c784f6856b11249a58feb051e0e0c0e8910d0dc60c6a157c3830641093605d92f080c33b3c0308ec684573b241828ec683d70bc417582bb0979050604e892c823f3b6476d83431dad0076012801d0022195a05cc897116e0d0c0a0402b811a0224012802103d60f2c01580b904561b8c375811f0cba24b40f482aa845700ac1158011003a00846b880b9004a49dc04681eb0112022cc77837d071603d403692592a35079e75c824d06c5071e010801d002235c41158620817302e40f586050172023401281eb0796008400e8011254a0aac0e385a5055e11da0e3c1eb0172023401283cb055616740108011038e15e400e92a5011611dc10998ef081e0df424c844681ff1a1c344824480030a8c00040fb86863b2207cc3930b120e52079c33f2cae1eca05cc1eb017100ae0f5802b0173009471d402b8022008407c80f303d6181407f8089020a595c19f80fb017202cc23b841903ce12e47a78fab200200ac7c741e783ce097c0e689ca81f30e0c0f580250042007407c8605305206f407c81eb0c0a023431b8025079660a40e381d926420a9c008801d00424a942f180ff0112022c92c98ef08920f7c16a824f075a17d426a8dbc849f293c19f8a550b46296a0f5c1eb01f303e454c41eb8c6608040088025003a50ec044802103d6041484441eb84020094046801d00420044a2283e101f65dfc1bf943b03d603d405980ff0112101c1d0838d049e12640798b8b04261444483424f80222fec1608481088909361828eba8003178c000406780ce2b72116c2a709c507ae0468025079215fa085cef71dda0d0c77d40ff816e03ee15580f9811a3852063c1c9161d006600c80f9018e08b407f8ecd0b120e4c15585c90b8212b45b682db013a5f8c1dc806d056a3bd477b8e711c8a042c0a740e9834603a2063cecd003203e47178589045a0c8c25581eb049e03fc164867d018e081caef80fb1986013c744824d067d013e0278f2884ab081c5b1424f8ec6093c1ba80f5244e024c04e82252e2e19340f240f9803213cc07c4207859e0dba07cc33f1c5e3b3400c8589045a03fc1c985ed055616f418385c91b9e02d477085211d123a7c1038ebf01f20952116c0191c5e0d1411682aa868b3b34717801906460d1491783cd25da008c009839b073203cc1e783e7044a027428b81e4868b3b3419181eb9dc207ac77c431997fa0ccc68842db85560b6c25642b5856a12b216dc46305a319fc1ba42b5b16612442cc42af8c6e181212ad6651dc2110c290422db166535c1e640ff80323b341c682a907c902d613b8ef480330cfc717801901fe02d20e2c463041503fe04a822d1c8a071407f8e70845b3b3406182d1108a3f048ef8589013a39742ca8319073e61da07fc3771dea126c08580ff045a221c105846308ca3bdc1128403029d08b61bb833107f9082e9e8821c81ff3bd40858ee9096e0abc3f6874301fd071674f8377038a3b341dc85890ace501c1058ebf0662081c16d8e8910760d1a05ac0191c5e3a7c0e28dcf29ae3a2412682071d7e3b342a38331064602d20a9c6033209006671781c51d9a28947448153045a3afc1068ef9070e0e341988ecd059e0ddc15a8ecd05a60b649a583771c5e08141a28025133a0064036883b305e17bc10e88871dee02741dc8319029e39c4bbb88fe845b054c1bb8ef5038a3b345128e8905020b6472283d51ce2042c6754153838a09540a98281144a3a24078822d1d9a0cc41fe860b85521072116d6cd320a08b42474153850258ac10240b18162054a0d0c0b1034105f6058887e800305f400044f989f20002304c0b10c8913b605884ec810702c4041460796e2000229bc0b10a6d16c605885b0897302c425c41a581620692056c0ad0001180e0588b2c853f02c414f454b8a960002300c0b1115917fe333800086c70d8c00043db87b600020fec1fd0001138627080008bfb02c4bfb44a5894a00022fcc0b122d917de05891b28beb02c4c5140a38162028a2f8c0b1291d17be419800081df02c407745998b3200022f6c7fb000117ae0588b6b0001163e2c780008bcb294400045d98162284a2e2c0b115e116be05888848b4702c455d45a1816228422cdc8730001) (ReplayFast.packedGroup 6 0x1c0618407019b172445040c38186000c25884f28187001c45085c9080e00fe0018335114216f42e482f71d9a0e0c1a382e1045a0cccc7d803f2e1502ee23b8e091d2203f41ac408b87060bc4177828d0979001e1c18003034216140ff837703e6001c04580bb03b207b4a269177264a0aeca058a4f14aa4dfcc87808302e502ee0ff81a1000e022c05d8425149d02ee0018377070602ec1f88ecd07de343c89d940b1d8e3b2409e83072cca27bc70b40bbb0223b4a045c3830be2001c0f581ff0362000c1bb8d0f040a4d2c0108025057a0bbc07a85830932171a003c38303fe001c2f883b9094247640c0802100460e8427a821d07ee1ef419f82052e15001e7e08259070607fc0d08585067e022c082808f031a149c00384072e16030c1a38160800f022c082809b017607fc00183771f82096418580ad07e20e0c0d09341000e08140128499046245f481f40c3870605bcb8582ed006e50ea045c1ff00060ddc7e08259061602b41c1833f019a033c06180f502c208fc045877f050610ea045cfc104b207fc19f80c302c208fc045801b013e028405d807904ce0b94762847b0a623b4211fc021040a158413340bb84b2203c05d91df23c6154c11f430b8dca2b9ca3e425983fe0906001822b86ee05ca0ffc1a10b0a07fc3028ace83ff000c2798e091d2206842c2838304e2181427b8d0f015a0d6437182bb03fe0bc20e1c8d3070662dcc2185d5268245c43e5930f1ef5068618581a10636070c17c8259034618dcb6182c083870c6c18582410a76070c1db833903460c5a0e1c2410a760c6c001830b09e606841c181c3017e3b34613836b1bce068ca5582bb07a208aa18dc003061613cc12081a1153a2a840c583b70a76070e31b96c320fe563c0e1430b83420cbc05686e32e860e0c2ba81ff074d09060d08d511a96000c120837704ae2a2c0d1830b063618f43188575151a07fc38e431b825e095c00184c3260e4bbc0368595191e0f9c7e08d0e8483000c25784f283430904001837703422a5a185c2791cd5090600184f307060c6c40780bb00da001cb7583ab04820c2c7e0837a8637000c279831b1da20c845c482c30c0a3b4a190c3b70a6208949768ec88637352c19d8d63152a068c29d83179cd609e476843058ec60b6e0f2805c84eb09d41e742c1800622842b481d484eb023404e8274856b293cca68e2084fb249c0cd8117150509ee23b88a084b311dcb7d8ecc807f0a9c192822f0ace3b34c93827d03f63904735803f02da02ac4508ec70b92170474a8ed5089609ec2cb872924be096470b42af89c21754b18919a853b02c419f427d80060bdc0fd426d834606ea132c08d0492023400183772ebe0f240d882a303a9092600181b106ee56ec41483c911420754284970b0929071e0f699050b4640ca0d4c573066a59320c5c00306ee11dc0c540fb8c0a0f1a03ec0f1036211c424a8f8080c313cc001c0610892000c07d8ecf055e0cbc1f681ed067e01f40d2903d096e12d47208c4520810696be98e96810f069419f4003800609941d140038006018203ec0fb03da0a9c5f785f52065000e07d838306360c84371832f00066304c7f8087078201f40d484ac80fb118c1c1831b0dc6221c03e8513035319ec22e407d83e6270407d81ed07060c842f1831b0dc60a9c03e86d3312a11749a5867d05da5c2c19494fb0a0d021e1c1831b0dc61124136400381f60e0c19085e3054e3b3400180870352110c83641a9889202ec16040878aae3b3a001c0fb07060c84153800305760d0c04382b5074e0aec1c18321056a0bc418d86e50c323f0418b40878576027c1c1831b0dca1b8c22481c7040a0bb4234861f05b6203c05181a88007027c1c1831b0dc603ec1538249010e16041ff8002849311242fc838306361b8c19080fb056a11844dc9181070103ee030827d01f6116c23283f481f70e0c18d827d00c20c1437180fb08e663020b1c541053903ee124852f04fa151c76780fb1d2a0e54001834507fe41bc0b18468872b09f403083c1060a0e0c18d86e301f61124c4a845d044e17e48c0424984fa09242318ed084930e54224827d0bf209f404682491da10e561c1831b04fa151c37180fb2302187c1a1c3ff0812000a147c2eb050310ec082427d87060c84030827d07da3b2407d8ecf00c20c141c1832104fa0fb4140828f1da212d438e8d4a85030184182844909160a02147c0fb08925bf2140c38306420184197830506361b9437180fb0892485c26f89b9086509f61c18061060a0c6c3718449055609b65a5821c84cf5c2c3fc832f289905be3fc970b065e2b8a07dc0fb02de149c2a391fc82df099c1c1831b0dca1b8c190826d02dd099e1c18267064103ee1c1831b06423b3c37186e501f6099e9a582658662018207dc4f104ce09942938547050247ec9a493df1d9a0cc407d424daa163c242b78c6280fb0abc13e8305089235ac13e8449065e178c767833f18d2359c6a881e3098a34ec04a807d186a09341c8427d9d9e13342248d5084db0cbc030407d88923b342758477243a0c14bee826d00fa0d0c15783ed0e3a35aa0b1c477060a3b242da8163096a352a136c32f055d01f622481ed0e4a01f2126c55d1d9d058e2248162800711241ca800302c74c0c768400388923b3c03083051d920e5413e8ecd073e0a3c74a826d0936))) (q (ReplayFast.packedGroup 6 0xfc421e804d07760d541ab832f01a60a9c029404d80020f1c007800307e20cc41bb867b073a001c24c80d8807f01441ef400f80020f1c1c1803f001e07f41ef848d075100fe030805700b61134173400f80020d5c030800f020a0d3c1c5803b00ba2284026847726c600fc07d98e12b8605ec193403f8002018402e88a106ae0f1c01f867f00da10dc2d3840280bb018400083c709a61664248803e809b0184000835507160b04450819308ee0ccc02681c301f50136030800106ae003c082838b0006141401f97cd00e100fe000838b0a0a01841ab800f078e0e0c16b803f002616640988653254e099201fc001001e0b24013803f174611da01fc00f00020d3c03083c7114206443b1813f007e06d2007c0610002006c007802309261a0401d9229096100ee00083c7273e343a006c45b0805001e010838306561d5c20540058cca2a5a000c00300020ddc006400180020e0c00380050cf60e8404e8e91012d001e2038005800e00140d88383000613cc19f8e6b099217640f184211cfd001e00383350ae600040268072801b00140b94001800a06c4003838300020034175954f2a9a5ecc2fc835900ba25dc148833506621784030944b04923b4401d8594801b0014003800d066a0cc42e48061011601f40c5408b8362000ca0588291cfe075426485d903c6125203ec007040200341988005066a01849b185c90b7e000c17b8001036201c42d8814d2aaa148cac08e7f03aa2004264400d800a0034030807d015a1b8c0d88003054604e40ea407d88ee062c76681fb31f500360028240800300140038003001a0004115804d813a00140018e9102ee0f72000c1b1066217247488000801b001c04e809b000a06c4175954f2a9a13040c48ed1001a0cd419880610b2a092401dd40b029d0036293809d00061fe4152807d06ee330a002c005000e003401d804d01163a4414080730b7e02b437284fe81170e0c001808b013a061c0c784f30b2a025c8c085e10ec6395204bc38305c60dd4450408b850201cc2df85cd07b901ce1c183a0809b00ec0068005000e0bac02685691d9a01ccc9382af1c9a01c2039c00700760014006804d0ad20bac06680c2809b5384175804d2816030c1c1800305ee0cd42e483471142075473f84770666180a026c2eb0006013417b83350b9201c4199827a80e30a9c0e3404d87060bbc1758203015a24a4371800309e61d8c080818b087e46743da8561038d00ee0068005000e0e0c00185fb06ee0cc40f980ad2d9e1b8c37282ff1b4601340398fc105d60bbc1018929078650ecacd803b00e20a9c1568d9f01ae022c5278a55321e530a045c0070662030a038c0ad0dca5e8406780711d5900ee08b80ad0dca1b8c2b385af025600ec0ec898b278a08540618a4f29162952039c007066202b4372800306ee0014039808b030213fa045c003000a0ddc0038331015a01cc13c800d009a0e0c17f86e329c20bbc04c8929078650ecacd8ac70f4501ce37283832cce0c2c15f82ee809b0cc4001838307d624a417784a11f82028a006c005000e0e0c001804d08b6028400680bb0bf60ddc19880ad053e1b8c2bd864b00e6102c2b5933d08fa599c1d080b329c23de4bb781c7061e3b4c76280970162129a039c003009a028405d800708b6001423a90a7066202b437183eb053e0ddc006841508d60e0c261864b024e599c250808b08ce604c1e9854d287601ccb81844130d60ffc9f692bd012e2fc2093c007009a028405d8331015a1b8c23a8a430c960a7c2fd841508b600141c1827f030e25cc09390c905de1534a1d97a130d6088205dc007000a003422d838308fe11dc74885690af602cc319840b02ca145c207844081430284003404d800e0134050c6e5064a02b428282a703da13f2026c0050706013417682bd087626e48c082eb014210547668007000647641d08527014613cc0a88421254e5c2c0138bd731f5028e001837706620c2c056404d809a001a050c007000a02840c382eb009b170c02640a1800e00141c180a10b76170c1f040a1800a0a3c003804d8ba60fdc1ee400d8706368a002c007000a0cc405686e5001a013427f805d2a9e02842e983f68143001c0028331015a1b9402684ff00ba553c100834b05fe1b8c2fd80a10772159c05d80a3019e1634b8181f0819f071c061c29d1da502ee37190568143001c0028331015a1b8c05080a320ad02860038003000a0cc405686e5009a13fc02e954f001a0ddcb3390c502de0fda02ec0ad06b20ecc10198392a9901360038005066202b417f86e500060ddc0c181892cce5c1415f90c5043d00360038005066202b437285fb001a17e42228583075611f402681892c1e05946e389c304420172026c331015a000c1ac83b30406176a006c005000e0cc405682ff06960d349f283d924ae15ec00382bb00060cc405686e506ee17ec1c1804d218a599c00681a0800b001c00180c31c123a4405d83590dc60bdc0c6867b0142040400240a18186001c0678509040202ec17f86e51c123a441ac84770ad2116c0508533016626340b2977f09c20686110812c831b15ec1f340cf800e030c05d86e51c123a441ac818d2a9d030e00380c3015a0f74372944b019e05bc0c6954d2a9e60e42fb8304831b063427f416f85be0dba067c0c3015a1b8c1ee8007080e174c3b187a28187) (q (ReplayFast.packedGroup 6 0x10a41e7805311be0ea40d8802507161bbc1c1922d0c6204dc0848327009200fccb5805b081e01a423b99270172047c83281211fcd0126197804880a30f7c0128021001a477ca154007801a01bc03884290042164c028820b110e23e40034051804201bc038859305620f7c8ef8e0b001a014c46f81b1004a01442e5851903e603fc030840f021201d45ce82c51002227203ac05314aa1b5cc8790fe80a301ec010806f00e2164c15883df23be00341df860500a6237c29781b1004a0e2c1c180510a4e021c04a924703e601841ff809700ea097c0ec82c502121e241499135121d025e007957914565264280408787be0e0c1c58051001a0efc302933d07e901ee000802100de01c42c982bd07be477c705805311be00341c5838303e2016c028808f0112149c013912100f6097c071405b8a32016c19b4071800200841c182bf05ba0bd2037c3a900a600841c1867b0cfa0bd4934806f0c2e1462030c1b1004a00343778a4f048a176426e8ffd1f123efc80a80dd0179014e010838305760d3c2cd83a905ea18648b14025804a03c425f800d00e2109c1c585e500c20cfc0298a4f175a318c62e8b430469014e030802503e600340388427067e069406b85df0f56021cc7b84d7326a068c0298364810f4dfc46b8c9b0cbe0f6a030c02500c203c2038c02529ae03c4010800d077e178c1c58039000a142423b81e7066610d42d18277173500e600683bf07160e0c2cc982e8057044c1094025801a19740008025108a00341df838b070600fc0388491010e100c2408059012e494c04c8237007208f420e94cf297a07b40a1802a813300341df86d50042178c1c58f05003e02542b5833f30f6252c5278a750cb22a2204bc00d077e100c02c82aa810f169c2f782aa80e300342564025801a00841c5838331220d5c70584ac8043000400683bf07160e0c169842907523fac2e18a2f039e021c010962b00da3c1401f801f011220ec04a847c804300041c1800d077e0b4c1d48feb039e0f7c03884bf0a1a07440e680250042022c24c850b092e18943758410811700342594071800200341df82d307523fac4ce84b300020b4c16c8383001a0efc1d48feb039e0f7c3ba81b102d626740e881cd037200940108499001e142c3128635054e16845158f731efa3dfc7b78f8301820bf4135812280df00041c5838305aa624401f402d8ace181c2b08160801b01bc006800100e207b2006c00106460cfc016806f054e00341fb8087128101be03082a300c200b41bb80f1036201ba043c00105a628a41d4406187161072027ca4f10462952006c001005a0ddc19f8323071617ac1f5804f001a03c4043832500c22504c1e8dce80c3000407884bf05a601841ef80c90a1a599a043c0012c56013c19188211282392428a400d8002013c01685eb07160034169806108520f7c33d8087097e14340b080b306d211f486d8439050e1892043c02d06ee0a8c2f5806fab723892027c6070769003600085eb06460ddc19f8941122a076400682a300020c8c19f89410bd60e0c25f84ef009e10a403781611f820bd4bb7846f0dd6262a037c383016600dc23e853d088d013e000838302b6076419482cd05aa03d44648a4f14aa208c08b8161006e03540f8400d922a0e0c33d867f0b36152c1d088c91c16293c52a832906aa208c08b82a309de05849f280b308fa224c006402d80020cfc191838b070613cc01685eb08ee14247488271009e04fcbaf84b1285200fc2d392210cf60b4c201977b1282116c0f6847f045e0ccc0378144809f000428484770bd613cc19f832307160e0c2558061128224542278577068e0ccc91081a908b23a6c1db8600805b0004279833f06460e2c1c180050ec6134cc18807d07920dd40128023071e12441cd82cd059e021c06b95bb0032013c4a082a70a4e1584117803f0f7200b40538e871d3a08247794087800a134c119807d8ca2118c201403f871600fa039c00100e30c8c9ca406180020b4c20d83a880a705240268c0707160df415985a32a0e2f9c29c80611596014c1bb83b1028602541df80870b0e0694c7f85e3050a0e42030c4d10346036c0cc982680a700040a488fd0b46068c1c5837d2a0e2f9c29c84d100a60c8c03881b308ee01845ed407183da161c0d284fb1d1d01861c5837d184e1494123981d041a266a029ce730362162c015998c809b168c6f38538807705245de400f801e56e411780f1067e0a640d882a705463dfa007c00f068100c60188256801f0cfcadc823503ba0b2c3c887e106da095c9bb8366800f000407882a7059e07b45cc400580020aac191884280070004155832307ed0006001800107160f1c0078377065e001c0388005066605ca003c053009a00041e3800f0662000c1bb80610076502c003966480c3013400083c7001e0cc40fe835506ae041411f833e80a7013400083c7001e0cc40fe835506ae0ee4939404d80020f1c0078331000607f41a78329065e0ddc4e081f309860134029800503460d843d580610fb6201436b8661190e55bc60b40618002000c007837702e60f1c197838b00bb1074c7f400580020f1c0078331000607f41a7832f06ee295454086d7321e07cc2f184c328920012029c341046a000c007837706da095c00083c7066207f41a781f32802098a026c001078e003c198800303fa) (ReplayFast.packedGroup 6 0x17a40f190b120a213a421040ab87060e4c37285a906da07cc1a080e10706095c2819401065215c4131404b8682130c1bb825706da07cc9f7940106ba012c3ec826306ce0ca489a8272809708a44ff92ff25f202ac0b68107009502a62658bf0814f04bc37940018bfe0002051c4a50001028667c800081370e3400040998712000204bc3870001022e1c28000810f0c8c000407585aa0002038c2cd000100961548000802f14c4085400b8002002c1918025002e12b4155849100e10096012800b0662595a012c001004a002c1918ee2804b002c19a833100ea009203cc1c9158501d6000800b06460cc400b82ab0b821d8c78e407180160cc41dc83c8802f002c198801708ed01866f88ee2804b5a6c6888cf31a5d005e00583310c9252c2005c00106fe064c01284c30552018400585eb07b2119c0d8817f00e203f42bd841d0c6664842fe83d302ba15a40f683eb04b615fc22080f531d60ffc241801680e315ac005c00b00a1005e9a185350a620bcc5fa400b800217c403a909b00c207b45b181b1001601d418f86eb050e174c82b400b80020094154813700020dfc0058017059e09bc028c3f70009005e2be8007004a0ee41bf85dd0f420f0c1cc839709e612c403882248017002c000807500c207b42f8909b16c5002e00082cf05a601d42f881b106fe022c00583110626021c0cd857b061e04a42c88498801700041008629004a06c420a85f100ea426c03084c30326005c013800b138207cc0f68007012e4e6c29780790a6a17143928e7c801708040d88415002e022c005401780020b3c01283b906fe01441bb801680a301d40458629036201840c981f31382025c028809703da62bc04c848f046a5a1c15a4099800e572401d85c5009a0cfa028c36d00a2572204bc0070131022e100802500ea06c403084c30326022c07780ed09e600044e081f301ae18a400383f7040e120c04b80998da6067204bc80525661eac024408b86fe15ec183408782b216bc20f407b8a6a342203ac001004a182c0d8407182560792037c36d18861e3469d406180e60092016d84d044e54549394025804a0dfc1c986e50dc613c40d885f1005a01bc03084e70baa01dc7268dcf02ce05fc9f2406180c201be1bf856907e60ee416880010ad200b42b383f3040e03ca016c1b1004a00b42b48e4d00d3090c256402d804a0dfc1c986e50dc613c40d893d3012a501c12180f4804b00b4012809500c315ac1fe4025804a00b202dc5cb02561652029c117293a04b2028c36d009f05245f3403985122a12016c2a70072595c760802d0b4501261b68be702920d9201cc3f906fe0e4c1dc81b105fe17c41fe856b016e482c128897306fe0e4c37193b5007219fc7058927080a648201fc4d109ba348201cc00103da0a9c12a402d8ad209dc05a8efd07c63b8a012c00707721e842b484b3025616541f9876303c900867188e2b1be2070200bc3750009003669d80078042001cc378001001a001c1df83830b32170413782cd0751001e00b8007004a0e2c153856702d1005e00b8053001a0efc2f1803903b2093c00b8a4f00a6295401c81d9234200b4003800d077e14f401f832f08ee13e201fc02d03e6005c527868900e900e601681f3002e293c0298a550d12001c00680390a7a00fc21380750826468201fc00d00420cfc4e5802d2cad00e619f8021001a272c01683bf00720cbcb2b4039805a07cc029801714aa293cc7b842c802f009400684b3002e162c05b85670042003401c833f007e09740f983bf0bc6272c6cb8ef503b25ba42138a6d049a317201fc007002e0cfc2c58567004200341df838b066600fc4e581ed0b3a588a01fc017032600e419f800d09b213745f38427187e0db4ab58c4080730cfc00380170326159c2c580b7007214f40f98053004200341c58383007e03841b68049139660740ec80a8809303840f98277084e34bc0f19959037d00fe00380170326159c2c580b7007214f40f98025004200341df85e31706076401f84271c6213746979959072234d201fc2771c6100e60128021001a00fc070833f170645c401c82aa807f00040f98025001a0efc2f1836d067e070401f836505aa1eac3d783df100614bc2b2827717ce109cbe28d2e807f07045c94017800e005c01f402d804a022a00bc007004a008400681091f8200b400b810d067d00fe19f8025004200340848fc1005a399c00bc00105aa0f7c1c58383312200341df91df0f7a0e82003c001000e0b5400681b1004a04240038a4f00a629541598329004a003401f81d9058a1e248c88a2126da172c00080070652293c0298a55056600fc0ec82c50f124644510936d0f221f840278117059a163c1aa8357001a07cc149801701ca146424184a327c20aac213804926be4f9200bc293149e014c52a82b3007e07641628789226a0e2c1c183ff00a2005c4878531143501460008007059a07cc527805314aa0acc01f81d9058a163c00682ab081e01265278689001a0efc03a832f08ed00fe0008007059a163c19f835505aa008400680cb076a0aaa003c05300420ea41ef80070c32186c03888df23be382c28c83df0752001c30c807123be06c4012800d02120ea4003861900e20144029838b0706293c1498a55002e2882003c06f00e200842c982bd07be477c705800d077e001c19780512cae)))) (q (q (ReplayFast.packedGroup 6 0x9497a8027067e2a2c00084fb1a89000613b8000804f0094004809501364bd41c5802701be0cfc1118efc804f00dc00480950dc6026c01292f5071612b409c806d004e108c40781ed02a600ba01bc025096500be2a08e8c804f0024371809526b200949e8809b25ea1b94045867b092606dc09c95df0bae15fc1558a252eaa51d4013400981360e2c012803b009600240178037052a149c2a3933b0aa2018c023854100b613441fe80e680c70e2c0128d1b18d2359c17c8c350a4a1a240d184d11baa572201bc009005e00da004c38b04ae313c0048d50806f012c01b804707160094031820f0239018e0258037008e00942a0826080b7012c01280e880970e2c527834100122a82023c0250cb900de19f803b01360e2c0458025101e01b42e5842123c60eb4725820d069100be1c583b9008d0026377802f006e012c34d803b152e4a3400486f30346134497e404b804a2a2c6a28d07028602fc13b8c271de900de017863d003e00ec6b08d45152e00dc6f398ff0ac6326a01dc09b004a050c05f83e4806f1a2437786d3152e4a340049684805f0cfc344808b004a1b4c2c281e3009600bc00f803701260ee402d803b14f2068c2688a351fe2146c031405b8136022c3718caf32c100be369833f03c6012c34d8585011600bc8a1809300b61b74c7f995701220dcc031cae3289a06f202dc6d3067e078c025869b00b629e40d1955709a2214c98381ae80b71b4c19f81e30075012e0128d070c5602aa017c33f03c61bbc01780478136009400587a131b2082c02d83fb002d00de369801f006e18ac01d40379a2e29e40058de7006d00ee01280aa805f1a6c8a180370c5600ba01bc6e5004a1bbc53c8c810346134429d82bb06a100be01286d30155007e01b803b00ce00bc04d80870b5218f4153801f008e1f3c9a592ed009613542fa93f51d25012e15385e30b46079a017c03b006e178c197833f005e293c520834110ee2a5a017c03b006e019c31f833f065e06940f682a7010e178c73e8587010607dc02583ed1d123a0c0178e0f00c6389c8bf855f1ccd018e06b849f09660702017c0a50b0e00bc21598490fa61cac0328063053218b409e84a900e9020e10894511bd21da45d698ff0bbe038404a8be680eb06942c39305102a1e4c165943f0469019e01d8037010e019c197833f03da06947454067806e026c04385e30b5218f400f80470f9e4d2c9768ea10b6a028a020c1c915c900ee01b809b0c7a00ec527834115160fa452a832d0082011c10a843080832954527833f0b522a5c0f195ab0106643a01dc63d006e010401d8c17046a379c627403b8c7a00dc19f80870d3216a401d806703c60d7c19787cf25da095c1db84d51dd5019e31e804104c60cfc04385e30b52468437f87890b6616d4bd8806706be0cbc3e792ed1dd6135412b406789060acc14284ad06da500412b404182f218d40438f5330764a4c1a5831d044e024403a81cb016100ee19f863d02f218d411780370136021c2f1863f0076035c07080db00ce01040568f5330760d2c18e822700ea02c69e283d5021102b66438f8515d5019e01d80d7067e00dc04381e30966038404d95b9307a34ba01dc33f045e18fc320863d007607640f181db00ce02447828032812318d4113853680cf0cb44718ce3032a067c10a9199008e27a201dc635067e08bc01b809b012e021c2f1863f00820b2c3c787910f161db43a687ab042207dc01d8f8505422bac0cb810f06c203dc194940705e900ee165878b0f5618fc01b85e3067e08bc020803b190e0a5c035826880770b2c3c587ab03e600ea025ce790b6a3a12020d0c124261e3437f829b032a010201bd395006d00ee01d8068806f0cfc01b85e900cd00de01b804b1a5e317454b81f303461374034823b0de24c6a033c33f00961b4c01b81f3159a18f40338a4f175a310c0d184dd15b25a54194832d1f46305a033c33f00961b4c01b81f3159a1a642d486ef0c7a078c78486290122019cc7b990f0106089c05686230a6a103a041c6ef14aa020c151878c815b1bbc0488f5302960ca42a28a2080cf068c3c6806700d22f9c14b8c871ea60ca42a24069834613740d3888e80cf1bc429d91511a4214fc3d5403b8de2454201bc04b0c7a00ec01b838306ee0e4c3718143067e1a642d486ef02f201a403385e91cda35149468b211bce052c64d4067828601a40d882a300ce0ddc04a833f009a02b481384d11a8901a61bb809500d102b619f8143012a01341bb833f03c60e0c1c986e50dc61b4c0d186590f1a341c64084d1044e562481383d5278901363698a97149e196453c4037807616a431e93950b6200dc31a8275067e0b0c0268c4f1a8a078c747404d867e0b0c1db8eee806f0cfc2d4817915c60f34a26822f03e249c401b84b3000a00942b484771c123a442848333268204140a2403b80961b4c056833f058602c42618073067e0b0c1c185a9034a156c02685f500760edc15d83d1014502c619f83e508ee4bd40f681a51d1d02b619f8143012a0ddcc7f80ad18ba2a5c5fe80090d12552a056c33f034a07b4c7f85a90bd209342ad9051314a134429640ab896612b406b806d0a3e235a025c33f068216a402582c304ae0edc26a853b014648bc780404b8c7e1904377863d070608d41a0804b07261b8c0558143012a095c1af853b09a2) (q (ReplayFast.packedGroup 6 0x40f981a30012001c26e914d04764fe43d59151065211ec15d819b01e206c471240158002068c47181f3007e00543c587f1058e0ac46908c87052e4bfc0d599a8802b00040f987ff0aca14ec6904013800209dc0f981bb022a094c14b874d08d659543d780491c9a33f2008c4fb0309002600080071a7600240038d51000207cc265826c8013001c17c400580020a4a001c2970003005400c8001000600441d880050012004c00d94e919c2560400e80510846008c013864d000e495c00b8224804f000c00080110762007474880508047000c00c801b003a014404e864d042d007600d800100220ec400c95bb0ec60f249138225013a193200dc001000600441d880190036330c002802a80370064000800300220ec4add800500364884015401b800200441d88019000656ec028876300fa489c0f280268033004c15d801106fe004c18f841500120492008c0130032004404c801b05760f4200dc00300a20064009800103d20014001802a8033000c1bb800101f1005e23b814d081a1684184983f05e5005600484b0800b004c000800b036200441bb83b903d20f3c0024011895a00260018013000219dc33f839306ee002400581b107a207a402840098002000c33b839306ee0024017800900da000c33b8007101e00041c98377092619fc028876306ea050416d400980da000c33b8007101e00041c984ab06ee004c18f80fd03d2136c0fa99272df6058c0044003810e12cc001801700020ec40a18087002612b400891b7063e03b49b780a119ae00542a7911b03da3384c26401599ae15b40094011810e12b424991eb0022005c04a899d05564cf404382ab002e025400083b104e213ac90e820501a1004604384ad00da1b54248867f0006025c00b809500020ec40a1858f043a071402c809d0a8e09c40089271002a0ae410c82f5149e053cc878aa106521a24781801f0c1100464ce8011010e12b42488001002e0ec410e800300b202540368ac7092619ec009801d00320c343134019863e02340498e5f2771000e00b80010762021c25684910032000c1dc821c8033005c04a856a802b004c00a8998802f006400b801b016e001200dc0870032005c04480070bc6004c0008033108a563c0118005095a07a4284849323d6079c23b814d3052168c2fa8277069214c430190248033021c259801b0026021cc5982bb078a124c04b8375013a04142a3800b082e00042f6826f0b9216f406b88290276006401a82191c1a649a00dc0873166172400982bb078a124c04b8375013a04148448329000e105c0368001003646dc18f803301fa18a406b899900be006455796e922361a2408b8542802f004c000801703d2001200bc0050066267400d801719ae00d423b8633280500ce04384b28037004c003808700ae006c02a8085011e00540828401035a04244a1885e8027001c0098377095a00f401b803b01ae004c04a80010762050c03686d5008a00cc28d8081182e011c342880510a231a4631801f014d011e630833d1bce312a019c51b29861b5401988d6808b000431482e8807b004c000838306ee0e4c04a8143067e178c0268aa08077004c1bb84b2806f004c1bb84b3006e2674add801306ee00041d884ad0006087415c809d0bf200f201bc0010706004c1bb8393012a0ec456b921d267a19fc25997e306b20bd44ce8204805f08e4015c2a30845009e0368763005e0892011c06d002f021c2564013804e004c0438017101e008c015803b054600da01dc5310a6a053c12b8c9318a6243458c4037a04240a41f1901a805700ac23580370472075201bc51b08b2176423c86890b9e139431e801f0c521e8c300402b8ec6021c028876307fe130c23581d5257a1162011c0170026021c013803700461d8c0ea802b007611543b18001017e61dc571841d008d00ee3b181b31b8e012a015c03b005612c201dc76303aa021c00084910b5a01cc86d804a804700dc00b8023005612c47489776805703ac01d40238002009c01b8013008a0c943758023010e00ac0ea84b10cf6167c025c1ed008f054c0f7402b8002009c01b804502be00aa022c21b026d00ae013803714ba110423b4023806e005c01384572442008c015803b9d22145a01bc013002e203c04380370076035c00c82db184e338421e807b03c23c0201dc03b006e004c00b880f010e3a041e683c9013a17e40f28fc10a2e0dc415f90888077004c0438050806f004c043803a802f004c0438017006e089401dc76300a100de0098017010e01b4028802f88c61d8c6164017afd6165409f80c5002e3a440994017844a16540008155081a11da009c0270026197440780171ce63bec0d1853104ad005e407814f1df5004e0098277099a292c06f8a55067e095c159832d16d228f432e83030232286c02284768027009c009865d01be09dc52a84cd04ae0cb41c1880f029e404c08580710bf20dd2009c00107060e4c0138013013e023404e85f9067e197401785ed002e0ab42e485bd13960e847058420802719740008383072600bc00b85c916ae0dd41e48b6d057e004c9f18e80802f203c00b810b04ae5a840a7402f901e62cc00b810b04ae053c0d1807e804f002c1dc83cf004e15a415540278ad2021c00583b9079e0142004c1e114d1000604d802500120254000856907c9000600480950136) (ReplayFast.packedGroup 6 0xb407880032b72006a016c4af0012021c2ea84771dfe4cc41554029800207cc0d181bb1a75009e018983d14410086000813d01e2002404381c9002a00640108a9709ba13b2010c001027a07240728020802f37c400b4021895e002404393e11c61006e004808703620a8c9f08f88801f0cfc000801b001e0bec00d8acb00020084257801b00f2002404382a700320394078802714723e3a013c52d0152005a010c0010036006400a8ac9062a161c15380f1147e06c446a401b800e006c603801900360cfc00385c503ba000400485e3005246ac165401b867e00c4013801f0dde1b4c2d48019004200b400484af0bc6021c019874506520cb400d8a552bb20c7c15d8453329a14740818a40803737c400d4033803214b407096bd006500b600a8587005900de00a8a96805b0a9c0f681a51cf900860168027003e0064010803581c20d02010c0010012021c15384af0b52006401a81d903ba0c046f880211dfe272cb159714806b0d04019c0010012021c15384af1be20084745962b24ea4daca07402d802a0d7a013c33f000200b40138c87006203f2016c00106da0064196973317cd009e00c801d005a009c0009962805b0004bb88018804f00041b6801f0d32450c369804f0e8a0ca46438be7063e0aec081851f033500760008cfc802b000400c8585003a0db401386d30d32007c01a833f0bd2078c8a1802d19f600cc78482850562005401b8cfc805b000400e836d004e007c00c8699067e078c8a185e9006a16a401681c900822c041c1831d014218ac38b85f2805b000400e836d004e007c00c8699067e078c8a18035005a18ac63d8f5300d6613419482950e8900b600c833f03c617a401640378c56007c1c885f30a3e133a01ac33f0062007401a8333000500d60188001003a0db4013801f00321a640f19143006603f400a4033800217a41b688771769009e018801d0032000c19f8027004603f4003800117d64914645402780320074013833e805b00040f98390804f00040f185e903e665641c840238062107200ec03100320cfc011800701c20074a51802d148a009c1998a7a804f006419f81e30bd214a4013402d8062078c2f4862d28a656ac40a8a550f2603f41628b0714f5007601880190046038419f85e90da600b400e80fd20e229e200ec01d003e1a6400c802301c20cfc0f18a550ba2450c3c7957106010076018802d0666007c34c80190046038419f81e30bd2007452a85d122861e3c1ad88112b79007601682bb003e3d4c9648329003900c604d8008805b006401180e501c22882013c62b0721008e00c833f0046001c0f18ded006217a40f185df0ade1b64c38801105960e941d787890f221f84550885110321a6400f86f30b6e009c01684852601009e34482b709121c82011c019067e00c42f481e30bbe15bc34480070046009c265803303a660ac36c83a5075e127416587891aa21a640a3802c806700646e4833e8063078c1eb4027804617a40f185df0ade009cc1583a5075e4ef416587910fc24fbc25184891aa200b64288819003e1bcc2db85b908a2010c0fc846d0779009e40988150fc21e4caa240238bd215bc0ef957280330cfc00c800900460cd4631401b86c6122c77f4019803200b42d48027046a1bbc34c801f149e068c98392ef182e075c00d8cf12bc5006e0008009010e009c15d819b01e206c40eb801b1f1100b601685a9005f1814004402d895e008a013c0090046000419784d8804731740008027004629dc153858503da08d467880090136021c2f181a5206e37740f9824d0bca4f82011c0010032002404d802f0c7a007c6318031005a305c01183331581008e000863b1886002404d823520ae1e8c199821507fe103c0118adc806300046218009010e026c00f8c630bca077c11a86d30bc616145368c370a5218d40168135182d00be00c80090136021c01785e50002310c0ef800118861524627402f803200bc60b823518c61a6467692ee805f002404d83e8805b18f400f856318c5009e0008c42804b0cc40044023890e24ea00ec117025a4d5429a87f510aa1be2004d3950002001c0048a4f15422a0454b8801003a29e4a24852902ad00760008009152e293c003801d1542200419f86d306822a044e780230b460a9cc7b81ed0ab643047368a55001607cc07e90dd0bce0094aff4023800200245278007003a2a841a0824b14aa0aec0118dcf327d008e31d8077064a22e40b385f10772588c4b9401d8012293c002801d01ca000407881b10546389200ec009144100360008d3a8013000400686d3003a0024070836d03e60cfc0118be7015e4e54697402380020024adc801d01c20db40d1800d000e035c0118d2f0baa05d4643850f00dd008e000833f03e61b4c1b6868903c61e3464382bb0046213c19489270336045c29a811a8047000419299591172159c2f883b900590036000801d00120384006401d80020024adc8235000e007401180270652068c0158c690aaa0072015c2bb04f9009e000832918a6095c61e832d0346304402982bb124d008e000825c803b0004004800703e631a462184dd189e27fc08392fe803700040078a2a8033001c6344009800200240038c69188608d40d188c1189d0026000800906da0cfc9ca835f03c600c200bc52b032e06ea00ac001001e01e2004c009002a))) (q (ReplayFast.packedGroup 4 0x344200ec02d0496326a00dc41919e600c45c2401780120cfc043800d034a07b415390371be22a5a008c009067e021c006800f000a14a468880331a8a00a414c84c7054e3b02005c0010032003c006802f00120cfc003800b0bc60044784862f01ae038400b98f70012178c014804c802f30d445c8c06801b001c006801b00320cfc00781e30da600242f180010976044400e8029002d00c6018805c806700c418c4001800207ca016c03106f100a60188332804f00041b640218002031a00fc0011a69005e0008be6802b0004642400f8002003c145800500322c8400b8a96801f00040f9833f00020a5c00080192b720042002c01906be001419f800f0012000401881e306da178c19881df101a0d9c07e8263282e107426b400f80060ce2002c00106be0db400c836b067e00d40b84003802a000c1af800100060db4257800f000a17541b58cf30012021c0308340800b001400a800306bd001600280010032000c1b680e50012021c25780f11c62000421740058002002404384af00060db41a9817d01e237c471840038002006400a8003000a07cc69784dd04d9006e0008d2e800b00dc001c001000e008400784af0006006c00285d5324e4f8401c4005a312001200dc003095e09da001c001095e00640078021004e001c2d48029003e) (q (ReplayFast.packedGroup 2 0x640348004801f134400080270042068c6f392ff002a0ca4015400d80062a72003c003000e35aa005c4af0013002c00483350032000c19c801f153a03840d180128017003c003800b0da6008c0ce400b801a0064005801101c22a5a008c00b0022001c006800f000a00646b3801b2f5e005a00dc01d0036) (ReplayFast.packedGroup 0 0x9004a000c0038001001a352c007800b0a76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39868 : (runProg 6 (evenMask 217) (s39868,get4 s39868 0) p39868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h48 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39868 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3760,Z7440,(R u1 Z10 1)⟩,⟨(R u91 Z958 91),Z4708,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1893,Z5302,Z1893,Z1893⟩,⟨(R Z2713 u120 120),Z6681,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z298,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7752 u28 28),Z298⟩,⟨(R u71 Z1161 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5539 u56 56) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6797 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),Z4251,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1469 u30 30),Z5002,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,Z5716,Z2316,Z2316⟩,⟨Z3254,(R (R Z6881 u4 4) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z736 71),Z4439,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,(R Z5151 u84 84),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5974 u4 4) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7480,(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5346 u90 90),Z1928,Z1928⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6731 u4 4) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,Z7825,(R u71 Z333 71)⟩,⟨Z1210,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1210,Z1210⟩,⟨Z2157,(R (R Z5578 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u121 Z3046 121),(R (R Z6814 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z623,(R Z4283 u90 90),Z623,Z623⟩,⟨(R u126 Z1541 126),(R (R Z5044 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,Z6931,Z3327,Z3327⟩⟩,⟨⟨(R u48 Z776 48),Z4510,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1706 u98 98),(R Z5194 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2608,Z6041,Z2608,Z2608⟩,⟨Z3609,Z7179,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R Z7528 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,(R (R (R Z4781 u56 56) u76 76) u120 120),Z1095,Z1095⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5377 u90 90),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2843,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z398 1),(R Z4138 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4926,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2213,Z2213⟩,⟨Z3114,(R (R Z6835 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨Z654,Z4372,Z654,Z654⟩,⟨(R u91 Z1584 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2413,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2413,Z2413⟩,⟨Z3415,Z6976,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z4582,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z5234,Z1792,Z1792⟩,⟨Z2645,Z6150,Z2645,Z2645⟩,⟨Z3649,Z7308,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z268,(R (R Z3978 u76 76) u84 84),(R Z7647 u28 28),Z268⟩,⟨Z1124,(R Z4833 u76 76),Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R Z5407 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R (R Z6777 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z456,(R Z4187 u84 84),Z456,Z456⟩,⟨(R u91 Z1379 91),(R Z4951 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2257,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2257,Z2257⟩,⟨(R u126 Z3200 126),(R (R (R Z6858 u4 4) u68 68) u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4411 u56 56) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5109 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z5854 u56 56) u120 120),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3458,Z7021,Z3458,Z3458⟩⟩,⟨⟨Z878,(R (R Z4640 u56 56) u120 120),Z878,Z878⟩,⟨Z1829,(R Z5268 u107 107),Z1829,Z1829⟩,⟨Z2665,Z6366,Z2665,Z2665⟩,⟨Z3713,Z7384,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7446 u28 28),(R u1 Z18 1)⟩,⟨Z974,(R (R Z4726 u56 56) u120 120),Z974,Z974⟩,⟨(R u117 Z1900 117),Z5312,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6713 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4046 u76 76),(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z4870 u76 76) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),Z5549,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6801 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z550,(R Z4262 u90 90),Z550,Z550⟩,⟨Z1481,Z5011,Z1481,Z1481⟩,⟨Z2321,(R Z5724 u107 107),Z2321,Z2321⟩,⟨(R Z3260 u125 125),Z6897,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4450,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,(R (R Z5159 u84 84) u107 107),Z1656,Z1656⟩,⟨Z2572,(R (R (R Z5989 u4 4) u28 28) u68 68),Z2572,Z2572⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3841,Z7486,Z35⟩,⟨(R u117 Z1064 117),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1936,(R Z5353 u90 90),Z1936,Z1936⟩,⟨Z2772,(R (R Z6735 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),Z4097,Z7843,(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4908 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2162,Z5587,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6818 u4 4) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z631,(R Z4296 u90 90),Z631,Z631⟩,⟨Z1553,(R (R Z5057 u84 84) u90 90),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R (R Z5765 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z6941,Z3372,Z3372⟩⟩,⟨⟨Z787,Z4531,Z787,Z787⟩,⟨Z1724,(R (R Z5199 u90 90) u107 107),Z1724,Z1724⟩,⟨Z2613,Z6055,Z2613,Z2613⟩,⟨Z3614,(R Z7238 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,Z7555,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4789 u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),(R (R Z6761 u4 4) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),Z4931,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2245,(R (R Z5640 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3118,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R Z676 u30 30),Z4383,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1589,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1589,Z1589⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5806 u107 107),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3433,Z6981,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z845 65),(R Z4597 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),(R Z5238 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2649,Z6162,Z2649,Z2649⟩,⟨Z3665,Z7332,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z285,(R Z3994 u76 76),(R Z7688 u28 28),Z285⟩,⟨Z1128,(R Z4839 u76 76),Z1128,Z1128⟩,⟨Z2024,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R (R Z6782 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4199,Z462,Z462⟩,⟨(R u91 Z1386 91),Z4973,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2261 48),Z5686,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u126 Z3206 126),(R (R Z6864 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z704 u110 110),Z4418,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1635,(R Z5121 u84 84),Z1635,Z1635⟩,⟨(R (R u48 Z2479 48) u64 64),(R (R Z5866 u56 56) u120 120),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3509,Z7032,Z3509,Z3509⟩⟩,⟨⟨Z909,(R (R Z4681 u56 56) u120 120),Z909,Z909⟩,⟨(R Z1844 u4 4),Z5275,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩,⟨Z3719,Z7393,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7451 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4734 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u117 Z1909 117),(R (R Z5331 u90 90) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R (R Z6718 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u90 90),(R Z7766 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5557 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R (R Z6806 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z569 u28 28),(R Z4268 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1495 u125 125),(R (R Z5018 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,(R (R Z5740 u56 56) u120 120),Z2339,Z2339⟩,⟨(R u126 Z3294 126),Z6920,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4462,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R (R Z6002 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3569,(R Z7132 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7510,(R u1 Z43 1)⟩,⟨Z1077,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z1077,Z1077⟩,⟨Z1949,(R (R Z5364 u90 90) u107 107),Z1949,Z1949⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6744 u4 4) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4118,Z7849,(R u71 Z363 71)⟩,⟨Z1235,(R Z4915 u84 84),Z1235,Z1235⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5595 u56 56) u120 120),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6823 u4 4) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z644,(R (R (R Z4304 u56 56) u90 90) u120 120),Z644,Z644⟩,⟨Z1563,(R Z5063 u84 84),Z1563,Z1563⟩,⟨(R u48 Z2402 48),Z5777,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4551,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1734,(R Z5207 u90 90),Z1734,Z1734⟩,⟨Z2625,Z6106,Z2625,Z2625⟩,⟨Z3619,Z7288,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,Z7562,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R Z4797 u76 76) u90 90),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,(R (R Z6766 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z430 65),(R Z4159 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),(R Z4940 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u48 Z2249 48),Z5652,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3123,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3123,Z3123⟩⟩,⟨⟨Z680,(R Z4388 u107 107),Z680,Z680⟩,⟨Z1594,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1594,Z1594⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R (R Z5815 u56 56) u107 107) u120 120),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3443,Z6990,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5249 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2657,Z6329,Z2657,Z2657⟩,⟨Z3689,Z7342,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z290,(R Z4000 u76 76),Z7730,Z290⟩,⟨(R u7 Z1139 7),(R Z4847 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),Z5515,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2952 121),(R (R Z6788 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4219 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1391 91),Z4980,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z5699 u56 56) u120 120),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3231,(R (R Z6869 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),Z4427,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1640,Z1640⟩,⟨(R Z2530 u53 53),Z5939,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3522,Z7046,Z3522,Z3522⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4688,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1861,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1861,Z1861⟩,⟨Z2680,(R Z6495 u28 28),Z2680,Z2680⟩,⟨Z3735,Z7407,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R Z7464 u98 98),(R u65 Z26 65)⟩,⟨(R Z1046 u53 53),(R Z4741 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1924,(R Z5339 u90 90),Z1924,Z1924⟩,⟨(R u117 Z2758 117),(R (R Z6722 u4 4) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4071,(R Z7808 u98 98),(R u71 Z329 71)⟩,⟨Z1193,(R Z4892 u76 76),Z1193,Z1193⟩,⟨(R Z2131 u107 107),Z5564,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),(R (R (R Z6810 u4 4) u68 68) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z609,(R Z4276 u90 90),Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5028 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5750 u56 56) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R u48 Z771 48),(R Z4478 u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u65 Z1700 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2586,(R (R Z6018 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3593,Z7159,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7519,(R u65 Z69 65)⟩,⟨Z1083,(R Z4772 u76 76),Z1083,Z1083⟩,⟨Z1966,(R Z5371 u90 90),Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R (R Z6749 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4126 u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),(R Z4921 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2204,(R Z5608 u107 107),Z2204,Z2204⟩,⟨Z3104,(R (R (R Z6831 u4 4) u68 68) u98 98),Z3104,Z3104⟩⟩,⟨⟨Z650,(R Z4311 u90 90),Z650,Z650⟩,⟨(R u91 Z1580 91),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u48 Z2406 48),(R (R Z5786 u56 56) u120 120),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3386,Z6970,Z3386,Z3386⟩⟩,⟨⟨Z811,Z4566,Z811,Z811⟩,⟨Z1779,Z5227,Z1779,Z1779⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩,⟨Z3641,Z7300,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3899,Z7630,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z4827 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z5395 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R (R Z6772 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R (R (R Z4179 u56 56) u84 84) u120 120),Z450,Z450⟩,⟨(R u91 Z1375 91),(R Z4944 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2253 48),Z5666,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u62 Z3181 62),(R (R Z6851 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z689,Z4402,Z689,Z689⟩,⟨Z1603,(R Z5103 u84 84),Z1603,Z1603⟩,⟨(R u48 Z2461 48),(R (R Z5829 u56 56) u120 120),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R Z6998 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z864,Z4627,Z864,Z864⟩,⟨Z1821,Z5260,Z1821,Z1821⟩,⟨Z2661,Z6354,Z2661,Z2661⟩,⟨Z3707,(R Z7356 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z294,(R (R Z4014 u76 76) u107 107),(R (R Z7742 u28 28) u98 98),Z294⟩,⟨(R u7 Z1146 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u112 112),(R (R Z5529 u56 56) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2957 121),(R (R Z6793 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z497,(R (R Z4241 u56 56) u120 120),Z497,Z497⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z4986,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5709,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R Z3235 u64 64),(R (R Z6876 u4 4) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4434 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R (R Z5962 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7063,Z3530,Z3530⟩⟩,⟨⟨Z921,Z4692,Z921,Z921⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5289 u56 56) u120 120),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2694,Z6589,Z2694,Z2694⟩,⟨Z3753,Z7421,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7441,(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R (R Z4722 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1894 u53 53),(R (R Z5304 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6694,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7754 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z4866 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6798 u4 4) u68 68) u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4258 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1470 u30 30),Z5006,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,(R Z5717 u107 107),Z2318,Z2318⟩,⟨Z3257,(R (R Z6882 u4 4) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z739 71),Z4446,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1653,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1653,Z1653⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5978 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7481,(R u65 Z32 65)⟩,⟨Z1054,(R Z4749 u76 76),Z1054,Z1054⟩,⟨Z1930,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1930,Z1930⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6732 u4 4) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4086 u107 107),Z7828,(R u7 Z336 7)⟩,⟨Z1222,(R Z4903 u76 76),Z1222,Z1222⟩,⟨Z2159,(R (R Z5584 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6815 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z625,(R Z4291 u90 90),Z625,Z625⟩,⟨(R u126 Z1542 126),Z5046,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z5759 u107 107),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3333,Z6934,Z3333,Z3333⟩⟩,⟨⟨(R u48 Z777 48),Z4515,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1717,(R Z5195 u90 90),Z1717,Z1717⟩,⟨(R Z2610 u98 98),Z6043,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3610,Z7193,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R Z7529 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4782 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6757 u4 4) u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4139 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z4927,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5623 u107 107),Z2242,Z2242⟩,⟨Z3115,(R (R Z6837 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z657,Z4374,Z657,Z657⟩,⟨(R u91 Z1585 91),(R (R Z5076 u84 84) u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,(R Z5794 u107 107),Z2427,Z2427⟩,⟨Z3422,Z6978,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),Z4586,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z5235,Z1794,Z1794⟩,⟨Z2646,Z6154,Z2646,Z2646⟩,⟨Z3653,Z7314,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z269,(R (R Z3979 u76 76) u84 84),(R Z7649 u28 28),Z269⟩,⟨Z1125,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R (R Z6778 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z457,(R Z4188 u84 84),Z457,Z457⟩,⟨(R u91 Z1381 91),Z4968,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2258,(R Z5678 u107 107),Z2258,Z2258⟩,⟨(R u126 Z3201 126),(R (R (R Z6859 u4 4) u68 68) u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4412 u56 56) u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u48 Z2476 48),Z5856,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨Z3471,Z7024,Z3471,Z3471⟩⟩,⟨⟨Z879,Z4646,Z879,Z879⟩,⟨Z1830,Z5269,Z1830,Z1830⟩,⟨Z2666,Z6379,Z2666,Z2666⟩,⟨Z3715,Z7385,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z7447 u28 28),(R u65 Z19 65)⟩,⟨Z977,(R (R Z4727 u56 56) u120 120),Z977,Z977⟩,⟨Z1902,(R Z5327 u90 90),Z1902,Z1902⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6715 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4055,(R Z7761 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z5550,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6802 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,(R Z4263 u90 90),Z553,Z553⟩,⟨Z1485,Z5013,Z1485,Z1485⟩,⟨Z2332,Z5726,Z2332,Z2332⟩,⟨(R Z3261 u125 125),Z6905,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),Z4452,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1657,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1657,Z1657⟩,⟨Z2573,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2573,Z2573⟩,⟨Z3564,Z7079,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7502 u28 28),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R (R Z4755 u76 76) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R (R Z5354 u90 90) u107 107),Z1937,Z1937⟩,⟨(R u62 Z2789 62),(R (R Z6737 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4099,Z7844,(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),(R Z4910 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2166,Z5588,Z2166,Z2166⟩,⟨Z3071,(R (R (R Z6819 u4 4) u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z632,(R (R (R Z4301 u56 56) u90 90) u120 120),Z632,Z632⟩,⟨Z1555,(R Z5059 u84 84),Z1555,Z1555⟩,⟨(R u62 Z2367 62),Z5766,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z6942,Z3373,Z3373⟩⟩,⟨⟨Z798,(R (R Z4541 u56 56) u120 120),Z798,Z798⟩,⟨Z1726,(R Z5200 u90 90),Z1726,Z1726⟩,⟨Z2619,Z6058,Z2619,Z2619⟩,⟨Z3615,Z7244,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7558,Z194⟩,⟨Z1105,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),(R (R Z6762 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4151 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4934 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2246,(R (R Z5644 u56 56) u120 120),Z2246,Z2246⟩,⟨Z3119,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R Z677 u30 30),Z4384,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1590 91),(R (R Z5080 u84 84) u90 90),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3434,(R Z6982 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z847 65),(R Z4598 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5241,Z1814,Z1814⟩,⟨Z2652,Z6166,Z2652,Z2652⟩,⟨Z3670,Z7334,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z287,(R Z3996 u76 76),(R Z7691 u28 28),Z287⟩,⟨(R u7 Z1132 7),(R (R Z4840 u76 76) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5417 u90 90),Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z473,Z4211,Z473,Z473⟩,⟨(R u91 Z1388 91),(R (R Z4976 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2262,Z5693,Z2262,Z2262⟩,⟨(R u126 Z3208 126),(R (R Z6865 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4419,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1637,Z1637⟩,⟨(R (R u48 Z2480 48) u64 64),(R (R Z5867 u56 56) u120 120),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3510,Z7035,Z3510,Z3510⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4682 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1849,Z5276,Z1849,Z1849⟩,⟨Z2674,Z6395,Z2674,Z2674⟩,⟨Z3722,Z7398,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7456,(R u65 Z23 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4735 u76 76) u90 90),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u117 Z1911 117),(R Z5332 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),(R (R Z6719 u4 4) u68 68),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4060 u90 90),(R Z7767 u28 28),(R u71 Z326 71)⟩,⟨Z1177,(R Z4882 u76 76),Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R Z5558 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R (R Z6807 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4271 u90 90),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1496 u125 125),Z5019,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5741,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u126 Z3303 126),(R Z6922 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z758,Z4464,Z758,Z758⟩,⟨(R u1 Z1666 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,(R (R Z6010 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z4766 u76 76) u84 84),Z1079,Z1079⟩,⟨Z1953,(R Z5365 u90 90),Z1953,Z1953⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6745 u4 4) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4119,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2188 u98 98) u110 110),Z5598,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6825 u4 4) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z646,(R Z4306 u90 90),Z646,Z646⟩,⟨Z1569,(R (R Z5064 u84 84) u107 107),Z1569,Z1569⟩,⟨(R u48 Z2403 48),Z5778,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3382,Z6964,Z3382,Z3382⟩⟩,⟨⟨(R Z808 u112 112),(R Z4554 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1735,Z5224,Z1735,Z1735⟩,⟨Z2626,Z6107,Z2626,Z2626⟩,⟨Z3620,Z7295,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,Z7564,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R (R Z4798 u76 76) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1997 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,(R (R Z6767 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),(R Z4168 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1372 91),(R Z4941 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2250,Z5653,Z2250,Z2250⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z683,Z4391,Z683,Z683⟩,⟨Z1595,(R (R Z5086 u84 84) u90 90),Z1595,Z1595⟩,⟨(R Z2453 u107 107),(R Z5816 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3445,(R (R Z6993 u28 28) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),(R Z4614 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5255 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2658,Z6331,Z2658,Z2658⟩,⟨Z3690,(R Z7343 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z291,(R Z4002 u76 76),(R Z7735 u28 28),Z291⟩,⟨(R u7 Z1141 7),(R Z4849 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R (R Z5518 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2953 121),(R (R Z6789 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4223,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1392 91),Z4981,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5705 u56 56) u120 120),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨(R Z3232 u64 64),(R (R Z6872 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4430,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5138 u84 84),Z1642,Z1642⟩,⟨(R u121 Z2535 121),(R (R Z5954 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z7053,Z3525,Z3525⟩⟩,⟨⟨(R Z915 u90 90),Z4689,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1865 u98 98),(R Z5283 u107 107),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2681,(R Z6554 u28 28),Z2681,Z2681⟩,⟨Z3737,Z7408,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7465 u98 98),(R u65 Z28 65)⟩,⟨(R Z1047 u53 53),(R (R Z4742 u76 76) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1925,(R Z5340 u90 90),Z1925,Z1925⟩,⟨(R u117 Z2761 117),(R (R Z6724 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4079,(R Z7812 u98 98),(R u71 Z330 71)⟩,⟨Z1199,(R Z4893 u76 76),Z1199,Z1199⟩,⟨Z2136,(R (R Z5574 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R (R Z6811 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z615,(R (R Z4278 u90 90) u107 107),Z615,Z615⟩,⟨(R u126 Z1530 126),Z5030,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R (R Z5751 u56 56) u120 120),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩,⟨⟨Z772,Z4494,Z772,Z772⟩,⟨(R u65 Z1701 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2590,(R (R Z6022 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3595,Z7167,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3866,Z7520,(R (R Z87 u68 68) u98 98)⟩,⟨Z1088,(R Z4774 u76 76),Z1088,Z1088⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5372 u90 90),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u126 Z2818 126),(R (R Z6750 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4127 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4923,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,Z5609,Z2207,Z2207⟩,⟨Z3105,(R (R Z6832 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z651,(R Z4312 u90 90),Z651,Z651⟩,⟨Z1581,(R Z5071 u84 84),Z1581,Z1581⟩,⟨(R u48 Z2407 48),(R (R Z5787 u56 56) u120 120),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),Z4567,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5229,Z1782,Z1782⟩,⟨Z2640,(R Z6131 u28 28),Z2640,Z2640⟩,⟨Z3644,Z7301,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3919,(R Z7633 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z4828 u76 76),Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z5396 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R (R Z6773 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z452,(R (R (R Z4180 u56 56) u84 84) u120 120),Z452,Z452⟩,⟨(R u91 Z1376 91),(R Z4946 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u48 Z2254 48),(R (R Z5669 u56 56) u120 120),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u62 Z3182 62),(R (R Z6852 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z690,Z4404,Z690,Z690⟩,⟨Z1606,(R Z5105 u84 84),Z1606,Z1606⟩,⟨(R u48 Z2463 48),(R (R Z5835 u56 56) u120 120),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨Z866,(R (R Z4637 u56 56) u120 120),Z866,Z866⟩,⟨Z1823,(R (R Z5265 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2662,Z6358,Z2662,Z2662⟩,⟨Z3708,(R Z7359 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z295,(R Z4026 u76 76),(R (R Z7743 u28 28) u98 98),Z295⟩,⟨(R u7 Z1148 7),(R Z4858 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),Z5532,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2961 121),(R (R Z6794 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4243 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1447,(R (R Z4988 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2295,Z5711,Z2295,Z2295⟩,⟨Z3242,(R (R Z6878 u4 4) u68 68),Z3242,Z3242⟩⟩,⟨⟨(R u7 Z723 7),(R Z4435 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R Z5146 u84 84),Z1649,Z1649⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5966 u4 4) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7064,Z3531,Z3531⟩⟩,⟨⟨Z924,(R (R Z4699 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1869 u68 68),Z5291,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2695,Z6673,Z2695,Z2695⟩,⟨Z3756,(R Z7424 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7442,(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z4723 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R (R Z5310 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6695,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7756 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z4867 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z5546,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6799 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4259 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5009 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,(R Z5719 u107 107),Z2319,Z2319⟩,⟨(R Z3258 u125 125),Z6889,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),Z4447,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1654,(R Z5155 u84 84),Z1654,Z1654⟩,⟨Z2560,(R (R Z5982 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3547,Z7075,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7483,(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z4750 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R Z5351 u90 90),Z1931,Z1931⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6733 u4 4) u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4087 u107 107),Z7830,(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z4904 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2160,(R (R Z5585 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u121 Z3055 121),(R (R Z6816 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z628,(R Z4292 u90 90),Z628,Z628⟩,⟨(R u126 Z1546 126),(R (R Z5054 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z5762,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨(R u48 Z778 48),Z4523,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1720,(R Z5197 u90 90),Z1720,Z1720⟩,⟨(R Z2611 u98 98),Z6046,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3611,Z7198,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R Z7544 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4783 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5380 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6759 u4 4) u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4140 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4928 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u48 Z2243 48),(R (R Z5629 u56 56) u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3116,(R (R (R Z6839 u4 4) u28 28) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z663,Z4379,Z663,Z663⟩,⟨(R u91 Z1586 91),(R (R Z5077 u84 84) u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2441,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2441,Z2441⟩,⟨Z3425,Z6979,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4587,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5236,Z1797,Z1797⟩,⟨Z2647,Z6155,Z2647,Z2647⟩,⟨Z3661,Z7320,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z270,(R (R Z3986 u76 76) u90 90),Z7678,Z270⟩,⟨Z1126,(R Z4837 u76 76),Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R Z5410 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R (R Z6779 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,(R Z4190 u90 90),Z459,Z459⟩,⟨(R u91 Z1384 91),Z4969,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2259 48),(R Z5679 u107 107),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 Z3203 126),(R (R (R Z6860 u4 4) u68 68) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z702 u110 110),Z4414,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5116 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u48 Z2477 48) u64 64),(R (R Z5860 u56 56) u120 120),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3500,Z7025,Z3500,Z3500⟩⟩,⟨⟨Z882,Z4647,Z882,Z882⟩,⟨Z1832,Z5271,Z1832,Z1832⟩,⟨Z2668,Z6386,Z2668,Z2668⟩,⟨Z3716,Z7386,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7448 u28 28),(R u65 Z20 65)⟩,⟨Z983,Z4730,Z983,Z983⟩,⟨(R u117 Z1903 117),(R Z5329 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2746 117),(R (R Z6716 u4 4) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4057 u90 90),(R Z7763 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z4874 u76 76) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R Z5553 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6803 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z559,(R Z4264 u90 90),Z559,Z559⟩,⟨Z1487,Z5015,Z1487,Z1487⟩,⟨Z2334,(R (R Z5729 u56 56) u120 120),Z2334,Z2334⟩,⟨(R Z3263 u125 125),Z6911,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4458 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1658,(R (R Z5163 u84 84) u107 107),Z1658,Z1658⟩,⟨Z2576,(R (R Z5994 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3566,(R Z7085 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,Z7506,(R u1 Z41 1)⟩,⟨Z1070,(R (R Z4758 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1940,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1940,Z1940⟩,⟨(R u62 Z2790 62),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4110 u56 56) u120 120),Z7846,(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4911 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z5589 u107 107),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R Z3092 u64 64),(R (R Z6820 u4 4) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z635,(R (R (R Z4302 u56 56) u90 90) u120 120),Z635,Z635⟩,⟨Z1557,(R Z5060 u84 84),Z1557,Z1557⟩,⟨(R u62 Z2368 62),Z5774,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,(R Z6949 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4543 u56 56) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1729,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1729,Z1729⟩,⟨Z2620,Z6059,Z2620,Z2620⟩,⟨Z3616,(R Z7254 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,Z7559,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R (R Z4793 u76 76) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2865 117),(R (R Z6764 u4 4) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4154 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1368 91),(R Z4938 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u48 Z2247 48),(R (R Z5650 u56 56) u120 120),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3120,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R Z678 u30 30),(R Z4386 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u91 Z1591 91),(R (R Z5082 u84 84) u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z5810 u107 107),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3437,Z6986,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),(R Z4599 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R (R Z5244 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2655,(R Z6309 u28 28),Z2655,Z2655⟩,⟨Z3672,Z7336,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z288,(R Z3998 u76 76),(R Z7694 u28 28),Z288⟩,⟨(R u7 Z1135 7),(R Z4843 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2041 48),Z5510,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2949 121),(R (R (R Z6785 u4 4) u68 68) u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,Z4214,Z484,Z484⟩,⟨(R u91 Z1389 91),Z4978,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2266,(R (R Z5695 u56 56) u120 120),Z2266,Z2266⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z6866 u4 4) u68 68),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4420,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5125 u84 84),Z1638,Z1638⟩,⟨Z2507,Z5868,Z2507,Z2507⟩,⟨Z3512,Z7036,Z3512,Z3512⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4683 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1850,(R Z5277 u107 107),Z1850,Z1850⟩,⟨Z2675,Z6398,Z2675,Z2675⟩,⟨Z3725,Z7400,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,Z7457,(R u65 Z24 65)⟩,⟨Z1023,(R Z4738 u76 76),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z5334 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2755 117),(R (R Z6720 u4 4) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4067,Z7788,(R u71 Z327 71)⟩,⟨Z1182,(R Z4889 u76 76),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5560,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4274 u90 90),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1497 u125 125),Z5020,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5742,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3315 u112 112) u120 120),Z6923,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z764,Z4466,Z764,Z764⟩,⟨(R u1 Z1672 1),(R Z5181 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R (R Z6014 u4 4) u68 68),Z2584,Z2584⟩,⟨Z3589,Z7141,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,Z7515,(R u65 Z66 65)⟩,⟨Z1080,(R (R Z4768 u76 76) u90 90),Z1080,Z1080⟩,⟨Z1954,(R Z5367 u90 90),Z1954,Z1954⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6746 u4 4) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4123 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R Z4919 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,(R (R Z5605 u56 56) u120 120),Z2194,Z2194⟩,⟨Z3102,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3102,Z3102⟩⟩,⟨⟨Z647,(R Z4308 u90 90),Z647,Z647⟩,⟨(R Z1574 u27 27),(R Z5065 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u48 Z2404 48),(R (R Z5780 u56 56) u120 120),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,Z6965,Z3384,Z3384⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4555 u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1765,Z5225,Z1765,Z1765⟩,⟨Z2632,Z6111,Z2632,Z2632⟩,⟨Z3632,(R Z7297 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R Z7594 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z5391 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u120 120),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z436,(R Z4172 u84 84),Z436,Z436⟩,⟨(R u91 Z1373 91),(R Z4942 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2251,(R (R Z5660 u56 56) u120 120),Z2251,Z2251⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z684,Z4399,Z684,Z684⟩,⟨(R u91 Z1597 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 Z2458 48),(R (R Z5825 u56 56) u120 120),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3446,(R Z6995 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),(R Z4618 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5258,Z1819,Z1819⟩,⟨Z2659,Z6335,Z2659,Z2659⟩,⟨Z3691,Z7347,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z292,(R Z4010 u76 76),(R Z7738 u28 28),Z292⟩,⟨(R u7 Z1143 7),(R (R Z4850 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z5519,Z2069,Z2069⟩,⟨(R u121 Z2955 121),(R (R Z6790 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4232,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1393 91),(R Z4982 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5706 u56 56) u120 120),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨(R Z3233 u64 64),(R (R Z6874 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R Z5140 u84 84),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5955 u4 4) u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,Z7056,Z3527,Z3527⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4690,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5284 u107 107),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2682,(R Z6562 u28 28),Z2682,Z2682⟩,⟨Z3739,Z7409,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,Z7470,(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),(R Z4745 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1926,(R Z5341 u90 90),Z1926,Z1926⟩,⟨(R u117 Z2764 117),(R (R Z6725 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4082,(R Z7813 u98 98),(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2138,Z5575,Z2138,Z2138⟩,⟨(R u57 Z3032 57),(R (R Z6812 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z618,(R (R Z4279 u90 90) u107 107),Z618,Z618⟩,⟨(R u126 Z1535 126),(R (R Z5033 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),Z5752,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z6928,Z3321,Z3321⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z4504 u56 56) u120 120),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1703 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,(R (R Z6026 u4 4) u68 68),Z2599,Z2599⟩,⟨Z3596,Z7168,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7524 u28 28),Z88⟩,⟨Z1089,(R (R Z4775 u76 76) u107 107),Z1089,Z1089⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5373 u90 90) u107 107),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2825,(R (R Z6751 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4128 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4924,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,(R (R Z5614 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3106,(R (R Z6833 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z652,Z4370,Z652,Z652⟩,⟨Z1582,(R Z5072 u84 84),Z1582,Z1582⟩,⟨(R u48 Z2408 48),Z5788,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),Z4570,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5232 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2642,Z6134,Z2642,Z2642⟩,⟨Z3645,Z7302,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,(R Z3975 u76 76),Z7641,Z247⟩,⟨Z1121,(R (R Z4829 u76 76) u107 107),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R (R Z6774 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z453,(R Z4184 u84 84),Z453,Z453⟩,⟨(R u91 Z1377 91),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2255 48),Z5671,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u62 Z3191 62),(R (R (R Z6856 u4 4) u68 68) u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z692,(R (R Z4409 u56 56) u120 120),Z692,Z692⟩,⟨Z1614,(R (R Z5106 u84 84) u107 107),Z1614,Z1614⟩,⟨(R u48 Z2465 48),(R (R Z5836 u56 56) u120 120),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩,⟨⟨Z875,(R (R Z4638 u56 56) u120 120),Z875,Z875⟩,⟨Z1824,Z5266,Z1824,Z1824⟩,⟨Z2663,Z6359,Z2663,Z2663⟩,⟨Z3710,Z7364,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z296,(R Z4030 u76 76),(R (R Z7746 u28 28) u98 98),Z296⟩,⟨(R u7 Z1149 7),(R (R Z4859 u76 76) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5534,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2962 121),(R (R Z6795 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R (R Z4244 u56 56) u120 120),Z515,Z515⟩,⟨Z1461,Z4990,Z1461,Z1461⟩,⟨Z2308,(R (R Z5714 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3245,(R (R Z6879 u4 4) u68 68),Z3245,Z3245⟩⟩,⟨⟨(R u7 Z725 7),(R Z4436 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,(R (R Z5148 u84 84) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R (R Z5970 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3533,Z7070,Z3533,Z3533⟩⟩,⟨⟨(R Z943 u27 27),Z4704,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z5300 u56 56) u120 120),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2700,Z6675,Z2700,Z2700⟩,⟨Z3758,Z7430,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R (R Z7445 u28 28) u98 98),(R u1 Z16 1)⟩,⟨Z971,(R (R Z4724 u56 56) u120 120),Z971,Z971⟩,⟨Z1899,(R (R Z5311 u56 56) u120 120),Z1899,Z1899⟩,⟨(R Z2716 u84 84),Z6702,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4042 u76 76),(R Z7758 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z4868 u76 76) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R Z5548 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6800 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z547,(R Z4260 u90 90),Z547,Z547⟩,⟨(R Z1472 u30 30),Z5010,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2320,Z2320⟩,⟨(R Z3259 u125 125),Z6894,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4448,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1655,(R Z5156 u84 84),Z1655,Z1655⟩,⟨Z2564,(R (R Z5986 u4 4) u68 68),Z2564,Z2564⟩,⟨Z3550,Z7077,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7484,(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R Z4751 u76 76) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1934,(R Z5352 u90 90),Z1934,Z1934⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6734 u4 4) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4091,Z7838,(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4905 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2161,Z5586,Z2161,Z2161⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6817 u4 4) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z629,(R Z4294 u90 90),Z629,Z629⟩,⟨(R Z1547 u90 90),Z5056,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z5763,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3341,Z6940,Z3341,Z3341⟩⟩,⟨⟨Z779,Z4524,Z779,Z779⟩,⟨Z1723,(R Z5198 u90 90),Z1723,Z1723⟩,⟨(R Z2612 u98 98),Z6054,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,Z7550,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4787 u76 76) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5381 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2862 117),(R (R Z6760 u4 4) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4147 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4929,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2244,Z5638,Z2244,Z2244⟩,⟨Z3117,(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98),Z3117,Z3117⟩⟩,⟨⟨(R Z675 u30 30),Z4382,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1588,(R (R Z5078 u84 84) u90 90),Z1588,Z1588⟩,⟨Z2443,(R Z5805 u107 107),Z2443,Z2443⟩,⟨Z3427,Z6980,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R Z4590 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z5237,Z1803,Z1803⟩,⟨Z2648,Z6158,Z2648,Z2648⟩,⟨Z3663,Z7326,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z284,(R (R Z3988 u76 76) u90 90),Z7683,Z284⟩,⟨Z1127,(R Z4838 u76 76),Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R (R Z6780 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,(R Z4191 u90 90),Z461,Z461⟩,⟨(R u91 Z1385 91),Z4971,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u48 Z2260 48),(R (R Z5684 u56 56) u120 120),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u126 Z3204 126),(R (R (R Z6861 u4 4) u68 68) u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4416,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1633,(R Z5117 u84 84),Z1633,Z1633⟩,⟨(R (R u48 Z2478 48) u64 64),(R (R Z5861 u56 56) u120 120),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3501,Z7026,Z3501,Z3501⟩⟩,⟨⟨Z897,Z4676,Z897,Z897⟩,⟨Z1835,(R (R Z5274 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2669,Z6390,Z2669,Z2669⟩,⟨Z3718,Z7388,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7450 u28 28),(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R (R Z4733 u76 76) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1905 117),(R Z5330 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R (R Z6717 u4 4) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4058 u90 90),(R Z7764 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z4875 u76 76) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6804 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4266 u90 90),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1490,Z5016,Z1490,Z1490⟩,⟨Z2336,Z5730,Z2336,Z2336⟩,⟨(R u126 Z3291 126),Z6919,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4459 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R Z5166 u84 84),Z1659,Z1659⟩,⟨Z2579,(R (R (R Z5998 u4 4) u68 68) u98 98),Z2579,Z2579⟩,⟨Z3568,Z7124,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7509,(R u1 Z42 1)⟩,⟨Z1076,(R (R Z4762 u76 76) u84 84),Z1076,Z1076⟩,⟨Z1948,(R Z5363 u90 90),Z1948,Z1948⟩,⟨(R u62 Z2792 62),(R (R Z6743 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4111 u56 56) u120 120),Z7847,(R u71 Z362 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4913 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2186 u98 98),Z5592,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6822 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z641,(R (R (R Z4303 u56 56) u90 90) u120 120),Z641,Z641⟩,⟨Z1562,(R Z5062 u84 84),Z1562,Z1562⟩,⟨Z2401,(R (R Z5776 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3378,Z6957,Z3378,Z3378⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4546,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1732,(R Z5206 u90 90),Z1732,Z1732⟩,⟨Z2623,Z6079,Z2623,Z2623⟩,⟨Z3618,(R Z7256 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,Z7561,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2866 117),(R (R Z6765 u4 4) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4155 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),(R Z4939 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2248 48),(R (R Z5651 u56 56) u120 120),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R (R (R Z6844 u4 4) u28 28) u68 68),Z3121,Z3121⟩⟩,⟨⟨Z679,(R Z4387 u107 107),Z679,Z679⟩,⟨(R u91 Z1592 91),(R (R Z5083 u84 84) u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2451 u112 112),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3439,Z6988,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),Z5245,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2656,(R Z6311 u28 28),Z2656,Z2656⟩,⟨Z3677,Z7337,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z289,(R Z3999 u76 76),(R Z7696 u28 28),Z289⟩,⟨(R u7 Z1137 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2048 48),Z5511,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2951 121),(R (R Z6786 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4215,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1390 91),Z4979,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2282,Z5696,Z2282,Z2282⟩,⟨Z3211,(R (R Z6867 u4 4) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z713 7),Z4422,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R Z5132 u84 84),Z1639,Z1639⟩,⟨(R u57 Z2509 57),(R (R Z5872 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4684 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,(R Z5279 u107 107),Z1852,Z1852⟩,⟨Z2676,Z6450,Z2676,Z2676⟩,⟨Z3733,(R Z7401 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,Z7458,(R u65 Z25 65)⟩,⟨Z1044,(R Z4739 u76 76),Z1044,Z1044⟩,⟨Z1919,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1919,Z1919⟩,⟨(R u117 Z2757 117),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4068,Z7792,(R u71 Z328 71)⟩,⟨Z1187,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1187,Z1187⟩,⟨(R u121 Z2128 121),(R (R Z5563 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),(R (R Z6809 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R Z4275 u90 90),Z599,Z599⟩,⟨(R Z1498 u125 125),(R Z5027 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5744 u56 56) u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩,⟨⟨Z770,Z4467,Z770,Z770⟩,⟨(R u65 Z1698 65),(R Z5182 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R (R Z6015 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3591,Z7154,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z7518,(R u65 Z67 65)⟩,⟨Z1082,(R Z4771 u76 76),Z1082,Z1082⟩,⟨Z1960,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1960,Z1960⟩,⟨(R u126 Z2815 126),(R (R Z6748 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4124 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z4920 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z5607,Z2198,Z2198⟩,⟨Z3103,(R (R Z6830 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨Z649,(R Z4310 u90 90),Z649,Z649⟩,⟨(R Z1579 u27 27),(R Z5067 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u48 Z2405 48),Z5782,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,Z6969,Z3385,Z3385⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4559,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1773,(R Z5226 u107 107),Z1773,Z1773⟩,⟨Z2634,Z6114,Z2634,Z2634⟩,⟨Z3635,Z7298,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z4826 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),(R (R (R Z6771 u4 4) u68 68) u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z440,(R (R (R Z4178 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨(R u91 Z1374 91),(R (R Z4943 u90 90) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2252,(R Z5663 u107 107),Z2252,Z2252⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6849 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z686,Z4400,Z686,Z686⟩,⟨(R u91 Z1598 91),(R Z5102 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 Z2459 48),Z5827,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3447,(R Z6996 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z859,(R Z4619 u107 107),Z859,Z859⟩,⟨Z1820,(R Z5259 u107 107),Z1820,Z1820⟩,⟨Z2660,Z6343,Z2660,Z2660⟩,⟨Z3696,(R Z7353 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z293,(R Z4012 u76 76),(R Z7739 u28 28),Z293⟩,⟨(R u7 Z1145 7),(R Z4853 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5520,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2956 121),(R (R Z6791 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4236,Z493,Z493⟩,⟨(R u91 Z1427 91),Z4985,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5707,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨(R Z3234 u64 64),(R (R Z6875 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4432,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,(R Z5142 u84 84),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R (R Z5958 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z7061,Z3528,Z3528⟩⟩,⟨⟨Z917,Z4691,Z917,Z917⟩,⟨(R (R Z1867 u68 68) u98 98),Z5286,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2686,(R Z6563 u28 28),Z2686,Z2686⟩,⟨Z3741,Z7412,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3824,Z7472,(R u65 Z30 65)⟩,⟨Z1051,(R Z4746 u76 76),Z1051,Z1051⟩,⟨Z1927,(R (R Z5343 u90 90) u107 107),Z1927,Z1927⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6729 u4 4) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4083,(R Z7816 u98 98),(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z5576,Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R (R Z6813 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z620,(R (R Z4280 u90 90) u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),Z5034,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),(R Z5755 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨Z775,Z4508,Z775,Z775⟩,⟨(R u65 Z1704 65),(R Z5192 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u98 98),Z6031,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3608,Z7173,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R Z7526 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,(R Z4778 u76 76),Z1092,Z1092⟩,⟨(R Z1974 u110 110),(R Z5376 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2842,(R (R Z6753 u4 4) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z395 1),(R Z4136 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4925,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,(R Z5619 u107 107),Z2212,Z2212⟩,⟨Z3107,(R (R Z6834 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z653,Z4371,Z653,Z653⟩,⟨Z1583,(R (R Z5074 u84 84) u90 90),Z1583,Z1583⟩,⟨(R u48 Z2409 48),(R Z5790 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3412,Z6975,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4579 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,Z5233,Z1788,Z1788⟩,⟨Z2643,Z6146,Z2643,Z2643⟩,⟨Z3647,Z7303,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z267,(R Z3976 u76 76),(R Z7646 u28 28),Z267⟩,⟨Z1123,(R Z4832 u76 76),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5406 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R (R Z6775 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z454,(R Z4186 u84 84),Z454,Z454⟩,⟨(R u91 Z1378 91),(R Z4950 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2256,(R Z5672 u107 107),Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z6857 u4 4) u68 68) u98 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z695,(R (R Z4410 u56 56) u120 120),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5107 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2472 48),Z5837,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3456,Z7020,Z3456,Z3456⟩⟩,⟨⟨Z877,(R (R Z4639 u56 56) u120 120),Z877,Z877⟩,⟨Z1826,Z5267,Z1826,Z1826⟩,⟨Z2664,(R Z6362 u28 28),Z2664,Z2664⟩,⟨Z3712,Z7377,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z297,(R (R (R Z4037 u56 56) u76 76) u120 120),(R Z7751 u28 28),Z297⟩,⟨(R u71 Z1158 71),(R Z4862 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2081 u112 112) u120 120),Z5536,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2963 121),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4250,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1464,(R (R Z4999 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2310,Z5715,Z2310,Z2310⟩,⟨Z3246,(R (R Z6880 u4 4) u68 68),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z733 71),Z4438,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1651,(R Z5149 u84 84),Z1651,Z1651⟩,⟨(R u121 Z2548 121),(R (R Z5971 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩,⟨⟨(R u91 Z954 91),Z4706,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨Z2706,Z6677,Z2706,Z2706⟩,⟨Z3759,(R Z7434 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39868 ok39868)
