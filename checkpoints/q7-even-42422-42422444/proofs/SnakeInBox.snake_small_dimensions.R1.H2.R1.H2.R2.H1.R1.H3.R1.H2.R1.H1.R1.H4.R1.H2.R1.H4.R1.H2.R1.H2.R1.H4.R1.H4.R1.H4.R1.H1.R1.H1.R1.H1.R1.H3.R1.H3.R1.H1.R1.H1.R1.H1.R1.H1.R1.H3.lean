import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870164020) (lf 57349) (lf 57349)) (node (lf 126455045701766) (lf 134701315244070) (lf 126455045701766) (lf 126455045701766)) (lf 66526426865737) (lf 3424633)) (node (node (lf 352267) (lf 1144046255204073524) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 891787499318853640) (lf 101717107957927) (lf 101717107957927)) (lf 1108016365720846502) (lf 123159530496084)) (node (node (lf 10537312403) (lf 1117015865776078912) (lf 10537312403) (lf 10537312403)) (node (lf 125907571876035) (lf 90170691190816) (lf 125907571876035) (lf 125907571876035)) (lf 16712130743) (lf 1026943870812586012)) (node (node (lf 6375612447) (lf 1103463281961631756) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 14496284760) (lf 44535388872717) (lf 44535388872717)) (lf 3244315) (lf 131948912394280))) (node (node (node (lf 1335435) (lf 105560230330420) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 2007224) (lf 26941055131685) (lf 26941055131685)) (lf 16711950553) (lf 963856091224653852)) (node (node (lf 7526974222789667537028) (lf 1080969471201902650) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228341803) (lf 96766418878476) (lf 4228341803) (lf 4228341803)) (lf 140203907735759) (lf 774704901304713244)) (node (node (lf 7896026205551422750854) (lf 1008923978502946900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 47833655337027) (lf 111061680865316) (lf 47833655337027) (lf 47833655337027)) (lf 1121531563521802424) (lf 123156845396008)) (node (node (lf 10625612834976808796176) (lf 1103472078591655956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7449862223) (lf 3391797) (lf 8412535047308448284716))) (node (node (node (lf 4630814725) (lf 1026932871938015284) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 2007120) (lf 4228259887) (lf 4228259887)) (lf 1576312102153994270) (lf 109960223064116)) (node (node (lf 1187857) (lf 123159664312378) (lf 1187857) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 107762072190996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 974947) (lf 123155771719708)) (node (node (lf 14563942537) (lf 1117024664016584816) (lf 14563942537) (lf 14563942537)) (node (lf 8486466157489704943750) (lf 111062486171696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3285391) (lf 7113965608)) (node (node (lf 1335331) (lf 1103490770423824406) (lf 1335331) (lf 1335331)) (lf 14430134419) (lf 3211601) (lf 1008916279237083180))) (node (node (node (lf 1122439) (lf 126458870415412) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 87970057289736) (lf 3691421747) (lf 3691421747)) (lf 195719848542276) (lf 109960223064122)) (node (node (lf 1543675923) (lf 1008916280579260480) (lf 1543675923) (lf 1543675923)) (node (lf 106115624206496) (lf 101165136855062) (lf 106115624206496) (lf 106115624206496)) (lf 1108019663920054450) (lf 1026906483658801180)) (node (node (lf 18143888236565) (lf 1103463281693196296) (lf 18143888236565) (lf 18143888236565)) (node (lf 110514274869385) (lf 108864402407486) (lf 110514274869385) (lf 110514274869385)) (lf 3326221) (lf 1026932871938015272)) (node (node (lf 55528894341157) (lf 1103492970118201376) (lf 55528894341157) (lf 55528894341157)) (lf 1761367) (lf 3506533) (lf 9371981911925203976236)))) (node (node (node (node (lf 548875) (lf 126450682773556) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 16443064362) (lf 22542605918217) (lf 22542605918217)) (lf 123709622509769) (lf 3539321)) (node (node (lf 1400971) (lf 123157516599350) (lf 1400971) (lf 1400971)) (node (lf 100617327796375) (lf 972852292208951304) (lf 100617327796375) (lf 100617327796375)) (lf 61030076801067) (lf 1035945571099918422)) (node (node (lf 954848892909928580) (lf 1008923977697640520) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377215173) (lf 108862389141536) (lf 125908377215173) (lf 125908377215173)) (lf 16577781975) (lf 9371972895929856196636)) (node (node (lf 4228112407) (lf 1103472078054785036) (lf 4228112407) (lf 4228112407)) (lf 121509793800333) (lf 3277089) (lf 94561892728876))) (node (node (node (lf 1597603) (lf 918844280247222324) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 134703328395332) (lf 26941055082509) (lf 26941055082509)) (lf 14765670554) (lf 112155286634507)) (node (node (lf 385055) (lf 954873077803057210) (lf 385055) (lf 385055)) (node (lf 483373) (lf 891789697402585100) (lf 483373) (lf 483373)) (lf 139654084813006) (lf 7527046286976412385308)) (node (node (lf 10805764233) (lf 1117015867118256212) (lf 10805764233) (lf 10805764233)) (node (lf 98531217785703672605851654) (lf 12349390886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2089087) (lf 1080958476085461032)) (node (node (lf 12953329823) (lf 1103486372243030036) (lf 12953329823) (lf 12953329823)) (lf 62127843418185) (lf 3309887) (lf 918828887084318764))) (node (node (node (lf 13221568645) (lf 1144026463994478644) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 16443621486) (lf 7449468971) (lf 7449468971)) (lf 15101296800) (lf 15032811531)) (node (node (lf 5435957261) (lf 131956428636218) (lf 5435957261) (lf 5435957261)) (node (lf 140200551833759) (lf 111060607123476) (lf 140200551833759) (lf 140200551833759)) (lf 811059) (lf 1080949679992504348)) (node (node (lf 972865490509791368) (lf 9371981942711529554020) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 40136939708425) (lf 972886383511928902) (lf 40136939708425) (lf 40136939708425)) (lf 3547567) (lf 1026920777309929512)) (node (node (lf 11208532131) (lf 1103469879971020826) (lf 11208532131) (lf 11208532131)) (lf 48933972254741) (lf 3473749) (lf 9371864818334892130348))) (node (node (node (lf 1122313) (lf 139653010145332) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 96766150443016) (lf 12282388643) (lf 12282388643)) (lf 134155788370084) (lf 15032860683)) (node (node (lf 12013707411) (lf 1008918479602548800) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 891795194960723990) (lf 5033730115) (lf 5033730115)) (lf 2023543) (lf 1144000075715264540)) (node (node (lf 88521223397525) (lf 1103472077786349576) (lf 88521223397525) (lf 88521223397525)) (node (lf 110514207752328) (lf 108864805060676) (lf 110514207752328) (lf 110514207752328)) (lf 3260687) (lf 1026937269984591912)) (node (node (lf 94569074278532) (lf 16442982432) (lf 94569074278532) (lf 94569074278532)) (lf 65427317907479) (lf 3391851) (lf 864791188308672564)))) (node (node (node (node (lf 1138821) (lf 139646432919604) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 16443113520) (lf 1400875) (lf 1400875)) (lf 16711885015) (lf 3359103)) (node (node (lf 81000833945388945089052676) (lf 9371909859828724056118) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076626847213796245654) (lf 81373255860236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630361895557480490) (lf 774704900767809564)) (node (node (lf 10256777044238822162438) (lf 1144024264971468872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182341) (lf 10738188320) (lf 125908377182341) (lf 125908377182341)) (lf 206716307161176) (lf 1080949679992946716)) (node (node (lf 10805829783) (lf 1103490769752735756) (lf 10805829783) (lf 10805829783)) (lf 120960037978252) (lf 3211559) (lf 954857684640104492))) (node (node (node (lf 1409359877) (lf 1026930672914726964) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 134703462613062) (lf 97318390243469) (lf 97318390243469)) (lf 1810637) (lf 94567328596012)) (node (node (lf 1187975) (lf 1117002666804314170) (lf 1187975) (lf 1187975)) (node (lf 532509) (lf 118756651761676) (lf 532509) (lf 532509)) (lf 202317723713616) (lf 9371720694350722990108)) (node (node (lf 14563860617) (lf 9371981933915436531796) (lf 14563860617) (lf 14563860617)) (node (lf 127007486189767) (lf 828759099868315690) (lf 127007486189767) (lf 127007486189767)) (lf 17114775790) (lf 3892740136)) (node (node (lf 15100813469) (lf 134700107169812) (lf 15100813469) (lf 15100813469)) (lf 12396716465226405969936) (lf 3227975) (lf 1035922479140782124))) (node (node (node (lf 11074183301) (lf 116555346772020) (lf 11074183301) (lf 11074183301)) (node (lf 91880723694654925561987088) (lf 666607517010395144) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7181475939) (lf 9329000500)) (node (node (lf 5436088337) (lf 1080989262411497530) (lf 5436088337) (lf 5436088337)) (node (lf 139650796011678) (lf 9932881940) (lf 139650796011678) (lf 139650796011678)) (lf 2007251) (lf 7896026204447548293148)) (node (node (lf 972878685320413320) (lf 1117019159479009382) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 48933703852101) (lf 118759604551760) (lf 48933703852101) (lf 48933703852101)) (lf 3260681) (lf 131948912001064)) (node (node (lf 11476983971) (lf 1103500666297057306) (lf 11476983971) (lf 11476983971)) (lf 1531272257522401300) (lf 3162463) (lf 1008923975818592300))) (node (node (node (lf 9740205152082650513412) (lf 1144039658134208564) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 101164197330952) (lf 1499191) (lf 1499191)) (lf 13208400242012121219110) (lf 9329000506)) (node (node (lf 12013756563) (lf 9371864829330008408128) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 118757322850326) (lf 14161584323) (lf 14161584323)) (lf 8121147447) (lf 8486367050803601473564)) (node (node (lf 990879889489084564) (lf 134702523547656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175202411205714526218) (lf 111063962566726) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3277077) (lf 117654858416168)) (node (node (lf 125355869642884) (lf 134701180911652) (lf 125355869642884) (lf 125355869642884)) (lf 1108004270019068054) (lf 3408241) (lf 123157516566580)))) (node (node (node (node (lf 1204359) (lf 963875879145439284) (lf 1204359) (lf 1204359)) (node (lf 11544125578) (lf 134703731900490) (lf 11544125578) (lf 11544125578)) (lf 14564368585) (lf 85765396856839)) (node (node (lf 112710479126669) (lf 123158187737146) (lf 112710479126669) (lf 112710479126669)) (node (lf 136902151184567) (lf 90169349013516) (lf 136902151184567) (lf 136902151184567)) (lf 69826572574823) (lf 123155771621404)) (node (node (lf 14429642899) (lf 9371981929517390020684) (lf 14429642899) (lf 14429642899)) (node (lf 8412670170696942895236) (lf 96768029491236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905775325369) (lf 94561892663336)) (node (node (lf 12819095703) (lf 16442818572) (lf 12819095703) (lf 12819095703)) (lf 6376005711) (lf 3195179) (lf 1035922479140732972))) (node (node (node (lf 2483134469) (lf 1144024264971190324) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 1103500669518282826) (lf 95119165653132) (lf 95119165653132)) (lf 15101304989) (lf 100059182432267)) (node (node (lf 1695883) (lf 1144026463994478650) (lf 1695883) (lf 1695883)) (node (lf 1564735) (lf 87970862596116) (lf 1564735) (lf 1564735)) (lf 16175186096) (lf 900805692213329948)) (node (node (lf 12416360585) (lf 1026943874704900182) (lf 12416360585) (lf 12416360585)) (node (lf 7896134315035445444742) (lf 108863060230186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3162371) (lf 116553870114856)) (node (node (lf 15100813457) (lf 1103472078725873686) (lf 15100813457) (lf 15100813457)) (lf 14295916739) (lf 3490121) (lf 7896071249239915102252))) (node (node (node (lf 73735) (lf 1026938369496236084) (lf 73735) (lf 73735)) (node (lf 132504104607889) (lf 82472499068936) (lf 132504104607889) (lf 132504104607889)) (lf 15369789603) (lf 963870384875814966)) (node (node (lf 10805715081) (lf 1144050653250650170) (lf 10805715081) (lf 10805715081)) (node (lf 106115691323553) (lf 84672461881366) (lf 106115691323553) (lf 106115691323553)) (lf 2023603) (lf 918820090991296540)) (node (node (lf 10671595675) (lf 1117024657037197418) (lf 10671595675) (lf 10671595675)) (node (lf 12101460473106039095364) (lf 14497022040) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3195149) (lf 918844280247222312)) (node (node (lf 1351717) (lf 1103475377931894816) (lf 1351717) (lf 1351717)) (lf 9003002018649834406084) (lf 3375461) (lf 9150611975841031946284))) (node (node (node (lf 900799099506311300) (lf 131948912394292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578662) (lf 7969876220142187741192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 135805726941351) (lf 123158188318784)) (node (node (lf 46732801187861) (lf 9371900858127027437632) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 855768597904474138) (lf 46734412161093) (lf 46734412161093)) (lf 7986798647) (lf 1008916278163341340)) (node (node (lf 1302559) (lf 134699301863432) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 13288325190) (lf 1679437) (lf 1679437)) (lf 3277079) (lf 1117018059967332392)) (node (node (lf 88858040197222780681601030) (lf 134702523793446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1777753) (lf 3359091) (lf 1144014369366392884))))) (node (node (node (node (node (lf 155653) (lf 117653516009524) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 16443031590) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1549287205854937160) (lf 3449251)) (node (node (lf 614411) (lf 1144050653250650164) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 108860778528776) (lf 105015777091751) (lf 105015777091751)) (lf 1071983720075411622) (lf 123159530528852)) (node (node (lf 14295408787) (lf 9371972915721065496640) (lf 14295408787) (lf 14295408787)) (node (lf 125907840311491) (lf 96767761055776) (lf 125907840311491) (lf 125907840311491)) (lf 17114783975) (lf 1035951070067343388)) (node (node (lf 2080595991) (lf 1103464381473275916) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920055308) (lf 130856380121176) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3178785) (lf 139646433312808))) (node (node (node (lf 1597579) (lf 1080969471201902644) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1103500668712976446) (lf 26941055131661) (lf 26941055131661)) (lf 16711885001) (lf 123155772399644)) (node (node (lf 7527046280383705464964) (lf 1116998268757737530) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576050203) (lf 12349177868) (lf 34638576050203) (lf 34638576050203)) (lf 140203773452495) (lf 774704901707366428)) (node (node (lf 10805764245) (lf 1026943874570682452) (lf 10805764245) (lf 10805764245)) (node (lf 47834058006599) (lf 11006509092) (lf 47834058006599) (lf 47834058006599)) (lf 136905573990584) (lf 1026915279751708712)) (node (node (lf 1297071879269629968) (lf 1103473178103300116) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 13893198023) (lf 3473717) (lf 9371765739143089799212))) (node (node (node (lf 9463472261) (lf 1035940071326974004) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 134704670687320) (lf 7449485359) (lf 7449485359)) (lf 1576329145188204574) (lf 117656804573236)) (node (node (lf 1140957193) (lf 125359358771258) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372703) (lf 891794095449096212) (lf 106115691372703) (lf 106115691372703)) (lf 974931) (lf 1026906483658752028)) (node (node (lf 14564139169) (lf 1144050659827368056) (lf 14564139169) (lf 14564139169)) (node (lf 1646665) (lf 12752191550) (lf 1646665) (lf 1646665)) (lf 3318163) (lf 131948911951912)) (node (node (lf 2617548835) (lf 134700241387542) (lf 2617548835) (lf 2617548835)) (lf 1728707) (lf 3244369) (lf 9371846803936382615596))) (node (node (node (lf 1237127) (lf 15033253940) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 90169080578056) (lf 3959873587) (lf 3959873587)) (lf 195719848542244) (lf 109960491499578)) (node (node (lf 1812111379) (lf 8412616123096857378880) (lf 1812111379) (lf 1812111379)) (node (lf 106115221553312) (lf 12349259798) (lf 106115221553312) (lf 106115221553312)) (lf 2040053) (lf 85769020981276)) (node (node (lf 18143888236557) (lf 1103464381204840456) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502125705) (lf 118760007204926) (lf 119310502125705) (lf 119310502125705)) (lf 3162383) (lf 112157300195368)) (node (node (lf 88255274378863047984037892) (lf 134700912476192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 52232775720983) (lf 3359079) (lf 9372026947921477763116)))) (node (node (node (node (lf 548883) (lf 7114014772) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1103489672657010736) (lf 26940786663433) (lf 26940786663433)) (lf 15101272279) (lf 3187075)) (node (node (lf 1663115) (lf 1008918478931460150) (lf 1663115) (lf 1663115)) (node (lf 105015642742935) (lf 9127460872) (lf 105015642742935) (lf 105015642742935)) (lf 61030076604459) (lf 1117010364392734806)) (node (node (lf 1237015) (lf 123158724952136) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 111061412429856) (lf 125907571875973) (lf 125907571875973)) (lf 16577781943) (lf 1035913683316555804)) (node (node (lf 6375596055) (lf 1103473177566429196) (lf 6375596055) (lf 6375596055)) (lf 120960038027460) (lf 3326241) (lf 864785690750517292))) (node (node (node (lf 7158066364012550996100) (lf 954873077803057204) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1103500669115629636) (lf 97318390292645) (lf 97318390292645)) (lf 14765605018) (lf 117656804573224)) (node (node (lf 647215) (lf 123158724673594) (lf 647215) (lf 647215)) (node (lf 483357) (lf 108861046964236) (lf 483357) (lf 483357)) (lf 139654017630414) (lf 7822194192156302082076)) (node (node (lf 12416458903) (lf 1144037464882528340) (lf 12416458903) (lf 12416458903)) (node (lf 98531217821735768226848774) (lf 891803991053746214) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1720444884563640414) (lf 1116987273641295912)) (node (node (lf 15100813471) (lf 1103489670777962516) (lf 15100813471) (lf 15100813471)) (lf 12396576851988690042896) (lf 3350935) (lf 954857684640153644))) (node (node (node (lf 10000375941) (lf 963886874261880884) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 5903588682303826657288) (lf 7449600047) (lf 7449600047)) (lf 15101264032) (lf 15033524276)) (node (node (lf 2214731785) (lf 136354475212858) (lf 2214731785) (lf 2214731785)) (node (lf 105565935550622) (lf 972858889278717972) (lf 105565935550622) (lf 105565935550622)) (lf 1666396739890462770) (lf 1116978477548339228)) (node (node (lf 972878685320429716) (lf 1080989262411546724) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 48933703852103) (lf 108863999950918) (lf 48933703852103) (lf 48933703852103)) (lf 3178761) (lf 109955995090984)) (node (node (lf 11476967587) (lf 1103473178505953306) (lf 11476967587) (lf 11476967587)) (lf 1531272257522516036) (lf 3490133) (lf 1008922876306948140))) (node (node (node (lf 9740061023700435124228) (lf 125351439925300) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 891813890416492552) (lf 12282388627) (lf 12282388627)) (lf 1099004218327990436) (lf 15033524282)) (node (node (lf 14161191059) (lf 8412634137495366893632) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 108861718052886) (lf 5033746499) (lf 5033746499)) (lf 8523817079) (lf 7379562406379015110684)) (node (node (lf 88521223397517) (lf 1103473177297993736) (lf 88521223397517) (lf 88521223397517)) (node (lf 972888033719779464) (lf 972885277557784644) (lf 972888033719779464) (lf 972888033719779464)) (lf 3293455) (lf 116555346772008)) (node (node (lf 125355869642914) (lf 134702523777060) (lf 125355869642914) (lf 125355869642914)) (lf 103367511405016791359471638) (lf 3441003) (lf 900819985864507444)))) (node (node (node (node (lf 1204357) (lf 900825483422728244) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 134702926594110) (lf 58827831877675) (lf 58827831877675)) (lf 123709622493385) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 900825483422728250) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 82472767504396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1957999) (lf 85765396955164)) (node (node (lf 10256777044239291965446) (lf 1117015866581385292) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8412670172896167502018) (lf 91270471270436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 25233924214) (lf 1144000075715657756)) (node (node (lf 12819112095) (lf 134699570298892) (lf 12819112095) (lf 12819112095)) (lf 1695823) (lf 3227943) (lf 963864884029063212))) (node (node (node (lf 2483101701) (lf 109958276907060) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 1103500669249847366) (lf 792728653582860428) (lf 792728653582860428)) (lf 1810589) (lf 1035922481624170540)) (node (node (lf 1302673) (lf 1144024264971190330) (lf 1302673) (lf 1302673)) (node (lf 434221) (lf 9396011020) (lf 434221) (lf 434221)) (lf 202317723713584) (lf 819740897712701468)) (node (node (lf 14564139159) (lf 1080980466318524500) (lf 14564139159) (lf 14564139159)) (node (lf 127008023060679) (lf 96768432144426) (lf 127008023060679) (lf 127008023060679)) (lf 140204243271870) (lf 105557411659816)) (node (node (lf 106113677893777) (lf 1103500665894404116) (lf 106113677893777) (lf 106113677893777)) (lf 5839167571) (lf 3260743) (lf 94565114003500))) (node (node (node (lf 13221666949) (lf 1080980466318344244) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 7969660047360073564168) (lf 106114751766673) (lf 106114751766673)) (lf 7181492323) (lf 136347495333899)) (node (node (lf 5436219409) (lf 1144039658134208570) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 130851816718356) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 1008906382558543900)) (node (node (lf 85231410240267290920763402) (lf 1144040757645885542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120437257) (lf 12348801104) (lf 44535120437257) (lf 44535120437257)) (lf 3293449) (lf 954868679756480552)) (node (node (lf 12013854883) (lf 16442933274) (lf 12013854883) (lf 12013854883)) (lf 121510599237829) (lf 3318163) (lf 1026943871886327852))) (node (node (node (lf 9740205152083120300038) (lf 126450951569460) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239992635415) (lf 12349145096) (lf 30239992635415) (lf 30239992635415)) (lf 13208400238163494748198) (lf 136347495383051)) (node (node (lf 14161240211) (lf 7896161332227578953792) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 10067099670) (lf 13624729795) (lf 13624729795)) (lf 8523800679) (lf 864776897476165660)) (node (node (lf 990879889489084556) (lf 1103486371437723656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13893214411) (lf 972886377069412422) (lf 13893214411) (lf 13893214411)) (lf 3162391) (lf 125359358771240)) (node (node (lf 1368103) (lf 1103500666968145956) (lf 1368103) (lf 1368103)) (lf 9076770979996205891734) (lf 3441009) (lf 1026920777309929524)))) (node (node (node (node (lf 1335431) (lf 123158187737140) (lf 1335431) (lf 1335431)) (node (lf 94569476931722) (lf 16443179088) (lf 94569476931722) (lf 94569476931722)) (lf 16711885013) (lf 85771235524636)) (node (node (lf 95118293049477) (lf 1026926274868150330) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 828755799320117260) (lf 16711622839) (lf 16711622839)) (lf 69826438324327) (lf 1026906483658653724)) (node (node (lf 12282224791) (lf 1080976068272013388) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172895966150788) (lf 12349374500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905708437720) (lf 864785690750451752)) (node (node (lf 1318945) (lf 1103464382010146836) (lf 1318945) (lf 1318945)) (lf 7449747535) (lf 3309867) (lf 1116987273641361452))) (node (node (node (lf 4630618117) (lf 954875276826345524) (lf 4630618117) (lf 4630618117)) (node (lf 96768634421388) (lf 16443326538) (lf 96768634421388) (lf 96768634421388)) (lf 14832804045) (lf 3892740107)) (node (node (lf 1302663) (lf 123159530078266) (lf 1302663) (lf 1302663)) (node (lf 69823350956087) (lf 90169885884436) (lf 69823350956087) (lf 69823350956087)) (lf 16175186096) (lf 918820090991247388)) (node (node (lf 14563844233) (lf 1117015867252473942) (lf 14563844233) (lf 14563844233)) (node (lf 8486430125394151096454) (lf 12349472816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3195139) (lf 15032811560)) (node (node (lf 15101075617) (lf 1103473178237517846) (lf 15101075617) (lf 15101075617)) (lf 14295916691) (lf 3195211) (lf 8412580083304722071596))) (node (node (node (lf 188423) (lf 117654858416180) (lf 188423) (lf 188423)) (node (lf 105564995944592) (lf 7305604282303086018568) (lf 105564995944592) (lf 105564995944592)) (lf 15504007363) (lf 123157517230134)) (node (node (lf 11879456905) (lf 7527172407557188288576) (lf 11879456905) (lf 11879456905)) (node (lf 106115288670369) (lf 90170020102166) (lf 106115288670369) (lf 106115288670369)) (lf 1859795) (lf 954848888547131420)) (node (node (lf 10537361555) (lf 1144050653250650218) (lf 10537361555) (lf 10537361555)) (node (lf 12101460469257547055112) (lf 1507422) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3244301) (lf 954873077803057192)) (node (node (lf 29140078370853) (lf 134702523744288) (lf 29140078370853) (lf 29140078370853)) (lf 9003002018649834406036) (lf 3391845) (lf 9371972904725949218860))) (node (node (node (lf 1138699) (lf 136347495776308) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 107761266884616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143297191) (lf 123158725189704)) (node (node (lf 46732801122309) (lf 1008923977160769600) (lf 46732801122309) (lf 46732801122309)) (node (lf 55530505183301) (lf 891797393983979546) (lf 55530505183301) (lf 55530505183301)) (lf 17114800375) (lf 9371864809538799108124)) (node (node (lf 2214846491) (lf 1103500665089097736) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 13556645962) (lf 44535388921925) (lf 44535388921925)) (lf 3293463) (lf 1144039658134208552)) (node (node (lf 88859811084653856798556166) (lf 1103489671985922086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48934106603593) (lf 3252619) (lf 105557411708980))))) (node (node (node (node (node (lf 548869) (lf 15032860724) (lf 548869) (lf 548869)) (node (lf 126456052375686) (lf 134702523826218) (lf 126456052375686) (lf 126456052375686)) (lf 123709622509781) (lf 3473785)) (node (node (lf 1155211) (lf 864791188308705334) (lf 1155211) (lf 1155211)) (node (lf 105015777091735) (lf 909801896888844296) (lf 105015777091735) (lf 105015777091735)) (lf 1108012517094375590) (lf 123159664713814)) (node (node (lf 10537312389) (lf 1144019866924957760) (lf 10537312389) (lf 10537312389)) (node (lf 125908377182403) (lf 12349341728) (lf 125908377182403) (lf 125908377182403)) (lf 17114783959) (lf 123155772162076)) (node (node (lf 4228112411) (lf 1103466580496564236) (lf 4228112411) (lf 4228112411)) (lf 121509793849541) (lf 3211553) (lf 1144046255204073512))) (node (node (node (lf 1335443) (lf 1116998268757737524) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 16443228222) (lf 3020251173) (lf 3020251173)) (lf 9150593986187843240136) (lf 1116978478555529244)) (node (node (lf 253969) (lf 1144019866924613690) (lf 253969) (lf 253969)) (node (lf 532539) (lf 104463000387596) (lf 532539) (lf 532539)) (lf 139654084813030) (lf 7084324429206577840156)) (node (node (lf 10134659209) (lf 1035951073825439828) (lf 10134659209) (lf 10134659209)) (node (lf 56630687899719) (lf 96768163708966) (lf 56630687899719) (lf 56630687899719)) (lf 2007261) (lf 1035922479140667432)) (node (node (lf 10805829789) (lf 1103475377126588436) (lf 10805829789) (lf 10805829789)) (lf 16040714443) (lf 3359031) (lf 864785690750566444))) (node (node (node (lf 10000343173) (lf 112157300195380) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 16443441240) (lf 3154468903) (lf 3154468903)) (lf 15101296856) (lf 15032811527)) (node (node (lf 2214731789) (lf 126458870415418) (lf 2214731789) (lf 2214731789)) (node (lf 140200686117047) (lf 7969885233938512265236) (lf 140200686117047) (lf 140200686117047)) (lf 974899) (lf 1035913683047710748)) (node (node (lf 14564139145) (lf 1035953265735155812) (lf 14564139145) (lf 14564139145)) (node (lf 44535120453701) (lf 13154844740) (lf 44535120453701) (lf 44535120453701)) (lf 3482023) (lf 136347495333928)) (node (node (lf 2885984291) (lf 1103500666028621846) (lf 2885984291) (lf 2885984291)) (lf 1728659) (lf 3342673) (lf 7822338316140471222316))) (node (node (node (lf 1368199) (lf 131956428636212) (lf 1368199) (lf 1368199)) (node (lf 3691405347) (lf 747672310303211528) (lf 3691405347) (lf 3691405347)) (lf 195719848296484) (lf 15032860679)) (node (node (lf 1812127763) (lf 7822338327135587500096) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 855766398881218582) (lf 1597507) (lf 1597507)) (lf 2007269) (lf 1080949679992553500)) (node (node (lf 15944730714125) (lf 1103466580228128776) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502109321) (lf 891820483728162884) (lf 119310502109321) (lf 119310502109321)) (lf 3211535) (lf 1080976068271767592)) (node (node (lf 125905692565667) (lf 1103500666699710496) (lf 125905692565667) (lf 125905692565667)) (lf 48934106488855) (lf 3457383) (lf 9372062976718496792620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912001076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 134701986218032) (lf 26940786647049) (lf 26940786647049)) (lf 136903762043081) (lf 3219847)) (node (node (lf 1155085) (lf 1008922876978036790) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 118756383326216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1630363545429098570) (lf 126458870685798)) (node (node (lf 10256632915856606773254) (lf 1117015866312949832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377247941) (lf 10738073632) (lf 125908377247941) (lf 125908377247941)) (lf 16577650871) (lf 8855473069064303984668)) (node (node (lf 6375858207) (lf 1103478675124649996) (lf 6375858207) (lf 6375858207)) (lf 120960038027404) (lf 3309861) (lf 900814488306352172))) (node (node (node (lf 1089541) (lf 963880277192015924) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 134703328510020) (lf 97318390292621) (lf 97318390292621)) (lf 1843421) (lf 15033491496)) (node (node (lf 81605370723245044590002182) (lf 1026930672914726970) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532533) (lf 111060070252556) (lf 532533) (lf 532533)) (lf 1974385) (lf 1008900885000323100)) (node (node (lf 14563942551) (lf 1035944469642133588) (lf 14563942551) (lf 14563942551)) (node (lf 118210990497987) (lf 108862791794726) (lf 118210990497987) (lf 118210990497987)) (lf 1720444884563640382) (lf 1144008871808172072)) (node (node (lf 10805813393) (lf 1103490770289606676) (lf 10805813393) (lf 10805813393)) (lf 101553901283135817486237712) (lf 3162439) (lf 123156845510700))) (node (node (node (lf 11074117765) (lf 123159530078260) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 630578719991365640) (lf 1450033) (lf 1450033)) (lf 123709823844512) (lf 125351036878859)) (node (node (lf 3288473609) (lf 139653010145338) (lf 3288473609) (lf 3288473609)) (node (lf 139650863194270) (lf 9932767252) (lf 139650863194270) (lf 139650863194270)) (lf 2023669) (lf 1144000075715215388)) (node (node (lf 972878684649324680) (lf 1144039658134257764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 44535120453641) (lf 13289062470) (lf 44535120453641) (lf 44535120453641)) (lf 3211529) (lf 15032860712)) (node (node (lf 12013838499) (lf 134702523695130) (lf 12013838499) (lf 12013838499)) (lf 1531272257522515988) (lf 3359063) (lf 8412670155297269645356))) (node (node (node (lf 9740205138888510980100) (lf 1080989262411497524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557072917) (lf 101164197216264) (lf 3557072917) (lf 3557072917)) (lf 134155788124324) (lf 125351036928011)) (node (node (lf 10403111059) (lf 918839884214009920) (lf 10403111059) (lf 10403111059)) (node (lf 13356277955) (lf 111060741341206) (lf 13356277955) (lf 13356277955)) (lf 8121147495) (lf 7822284264148849655836)) (node (node (lf 86322065875085) (lf 1103475376321282056) (lf 86322065875085) (lf 86322065875085)) (node (lf 118760746303624) (lf 13153992772) (lf 118760746303624) (lf 118760746303624)) (lf 3178773) (lf 1080980466318344232)) (node (node (lf 125355399856260) (lf 1103489671851704356) (lf 125355399856260) (lf 125355399856260)) (lf 1108004270019068102) (lf 3457387) (lf 918834384642424884)))) (node (node (node (node (lf 1335429) (lf 918839882200645684) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 134703329247300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101272277) (lf 3441023)) (node (node (lf 81000834017453136398098442) (lf 918839882200645690) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653868811560468630) (lf 84671790792716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129856929895) (lf 85765799608348)) (node (node (lf 10671546515) (lf 1035940071595622476) (lf 10671546515) (lf 10671546515)) (node (lf 7822338331541218279556) (lf 828755800930730020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 206716307161176) (lf 94561490010152)) (node (node (lf 10671579287) (lf 1103500665357533196) (lf 10671579287) (lf 10671579287)) (lf 5436465227) (lf 3309863) (lf 123156845461548))) (node (node (node (lf 4630585349) (lf 1080973869248479284) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470564) (lf 16443293766) (lf 96768634470564) (lf 96768634470564)) (lf 15101305045) (lf 94567328989228)) (node (node (lf 1695889) (lf 123158993141818) (lf 1695889) (lf 1695889)) (node (lf 434205) (lf 82473304375316) (lf 434205) (lf 434205)) (lf 202317723467824) (lf 85765799706652)) (node (node (lf 10805747849) (lf 1144030862041235540) (lf 10805747849) (lf 10805747849)) (node (lf 127008023044291) (lf 12349423658) (lf 127008023044291) (lf 127008023044291)) (lf 17114775742) (lf 109955995041832)) (node (node (lf 123705863938193) (lf 16442884116) (lf 123705863938193) (lf 123705863938193)) (lf 14430150867) (lf 3342663) (lf 1116987273641410604))) (node (node (node (lf 13221798021) (lf 1144030862041055284) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 81372987424776) (lf 132504104607917) (lf 132504104607917)) (lf 15504023779) (lf 139646432870411)) (node (node (lf 9731940489) (lf 136347495776314) (lf 9731940489) (lf 9731940489)) (node (lf 106115691389105) (lf 7010456384819777716246) (lf 106115691389105) (lf 106115691389105)) (lf 2023651) (lf 864776894657544220)) (node (node (lf 10404098780955983101962) (lf 9150666050922397696102) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 48933166948361) (lf 1507408) (lf 48933166948361) (lf 48933166948361)) (lf 3326217) (lf 963875879145439272)) (node (node (lf 15235080355) (lf 1103472079396962336) (lf 15235080355) (lf 15235080355)) (lf 119311307415701) (lf 3342687) (lf 1117015864433901612))) (node (node (node (lf 9731907717) (lf 1080990361923141684) (lf 9731907717) (lf 9731907717)) (node (lf 34638307581975) (lf 7305793433487435923464) (lf 34638307581975) (lf 34638307581975)) (lf 131407143526567) (lf 139646432919563)) (node (node (lf 7748434236364146507923) (lf 1008922877649125440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 87971265249306) (lf 1613893) (lf 1613893)) (lf 8523800663) (lf 9371810766343270563868)) (node (node (lf 990878240020267148) (lf 1103489669972656136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893198019) (lf 13288210502) (lf 13893198019) (lf 13893198019)) (lf 3211543) (lf 136354475212840)) (node (node (lf 56628540153895) (lf 134701181026340) (lf 56628540153895) (lf 56628540153895)) (lf 1108004270018969750) (lf 3457393) (lf 1035927976698888244)))) (node (node (node (node (lf 1597575) (lf 1026926274868150324) (lf 1597575) (lf 1597575)) (node (lf 11476942986) (lf 134704671424600) (lf 11476942986) (lf 11476942986)) (lf 136904298930377) (lf 85771235573788)) (node (node (lf 112711552835717) (lf 1035933474257109050) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711688377) (lf 93467883945996) (lf 16711688377) (lf 16711688377)) (lf 140203907735783) (lf 85769020833820)) (node (node (lf 14429708439) (lf 1144026463994724428) (lf 14429708439) (lf 14429708439)) (node (lf 8412670172896167501956) (lf 7305766427282834440228) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 136905708437688) (lf 918828887084204072)) (node (node (lf 10625612834976808796176) (lf 1103466581033435156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5302214727) (lf 3178801) (lf 1144008871808237612))) (node (node (node (lf 2483200005) (lf 963882476215304244) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 134704670638160) (lf 3288719403) (lf 3288719403)) (lf 14832803997) (lf 9328607284)) (node (node (lf 1695903) (lf 116555346772026) (lf 1695903) (lf 1695903)) (node (lf 69823216705591) (lf 12349243412) (lf 69823216705591) (lf 69823216705591)) (lf 16175186096) (lf 954848888547082268)) (node (node (lf 14564139157) (lf 1117018066946818148) (lf 14564139157) (lf 14564139157)) (node (lf 8486466154191170060422) (lf 104465416306736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3227907) (lf 125351036878888)) (node (node (lf 123708011454609) (lf 134702523662358) (lf 123708011454609) (lf 123708011454609)) (lf 1761491) (lf 3391821) (lf 7527172396562072010796))) (node (node (node (lf 319495) (lf 1080981565829988404) (lf 319495) (lf 319495)) (node (lf 131953275011216) (lf 7305631303900850290696) (lf 131953275011216) (lf 131953275011216)) (lf 15504007331) (lf 105557411708939)) (node (node (lf 11879587985) (lf 7822320312737077985344) (lf 11879587985) (lf 11879587985)) (node (lf 869299194036617376) (lf 93468555034646) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859763) (lf 963856087936090140)) (node (node (lf 711654513434574986) (lf 9372063014101892137072) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12101460473106039095304) (lf 15973417070) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 3260685) (lf 1026930672914726952)) (node (node (lf 55528357437477) (lf 1103486373048336416) (lf 55528357437477) (lf 55528357437477)) (lf 9002984002601856041108) (lf 3424613) (lf 1035922479409578028))) (node (node (node (lf 106507) (lf 139646433312820) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 891787498379329544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 135805189808295) (lf 1117004867103031372)) (node (node (lf 10182836931262867980292) (lf 8412679173491640680512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042054213) (lf 108861986488346) (lf 55531042054213) (lf 55531042054213)) (lf 16712130791) (lf 1008922875233206300)) (node (node (lf 2214846487) (lf 134699301978120) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 118760812511306) (lf 44535388921869) (lf 44535388921869)) (lf 3326231) (lf 126450951569448)) (node (node (lf 127005875298467) (lf 134701315129382) (lf 127005875298467) (lf 127005875298467)) (lf 66526426882133) (lf 3375481) (lf 109955995090996))))) (node (node (node (node (node (lf 155659) (lf 125351036928052) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 1103500667370799146) (lf 26940786663461) (lf 26940786663461)) (lf 14564384981) (lf 3506553)) (node (node (lf 1269899) (lf 900819985864540214) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 111059801817096) (lf 101717107859607) (lf 101717107859607)) (lf 1108016365720617126) (lf 123159664746582)) (node (node (lf 14295474325) (lf 1008922878185996360) (lf 14295474325) (lf 14295474325)) (node (lf 125907840344261) (lf 107762877497376) (lf 125907840344261) (lf 125907840344261)) (lf 17114783927) (lf 1117015863360159772)) (node (node (lf 6375596059) (lf 1103469879031496716) (lf 6375596059) (lf 6375596059)) (lf 112713566560397) (lf 3244321) (lf 819749693805723692))) (node (node (node (lf 1597587) (lf 1144019866924613684) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1103490773510832196) (lf 24741897609229) (lf 24741897609229)) (lf 14765670602) (lf 112155286634503)) (node (node (lf 385041) (lf 918844280247222330) (lf 385041) (lf 385041)) (node (lf 483381) (lf 107761535320076) (lf 483381) (lf 483381)) (lf 131957436235982) (lf 7379472334386467536924)) (node (node (lf 12416376981) (lf 123159530258516) (lf 12416376981) (lf 12416376981)) (node (lf 98530627489893313900199942) (lf 101166210596902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1999068) (lf 94565113888808)) (node (node (lf 123705863954589) (lf 134702523645972) (lf 123705863954589) (lf 123705863954589)) (lf 16040714439) (lf 3522871) (lf 900814488306401324))) (node (node (node (lf 11074084997) (lf 1080976068271767604) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 2007134) (lf 4228243499) (lf 4228243499)) (lf 123709823844512) (lf 15033491508)) (node (node (lf 3288473613) (lf 15033253946) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117023) (lf 108861583835156) (lf 140200686117023) (lf 140200686117023)) (lf 811091) (lf 85769020932124)) (node (node (lf 828750302433935496) (lf 8855473108646722584676) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 48933166964805) (lf 108863999836230) (lf 48933166964805) (lf 48933166964805)) (lf 3514795) (lf 139646432870440)) (node (node (lf 2886000675) (lf 16442900502) (lf 2886000675) (lf 2886000675)) (lf 1744981) (lf 3391829) (lf 918828889097732140))) (node (node (node (lf 1630343) (lf 136354475212852) (lf 1630343) (lf 1630343)) (node (lf 3691405331) (lf 91268592222216) (lf 3691405331) (lf 3691405331)) (lf 134155788370116) (lf 15033491514)) (node (node (lf 10403094675) (lf 7896125303430559924288) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 107762206408726) (lf 4765294659) (lf 4765294659)) (lf 2007253) (lf 1116978477548388380)) (node (node (lf 18143888187405) (lf 1103469878763061256) (lf 18143888187405) (lf 18143888187405)) (node (lf 118760746303684) (lf 7969885260326791331908) (lf 118760746303684) (lf 118760746303684)) (lf 3244303) (lf 123159530078248)) (node (node (lf 125905692565637) (lf 134700912590880) (lf 125905692565637) (lf 125905692565637)) (lf 52232641372183) (lf 3539303) (lf 100059450884148)))) (node (node (node (node (lf 1106053) (lf 136347495383092) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 1103500667773452336) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14564384969) (lf 3416479)) (node (node (lf 80999653353768227677749252) (lf 8486466144289054965814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 9127575560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1630363545429098538) (lf 136354475335800)) (node (node (lf 10256777031044682629126) (lf 1144037464077221960) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311429) (lf 118757993938976) (lf 125907840311429) (lf 125907840311429)) (lf 2039929) (lf 9371981903129110954012)) (node (node (lf 10805829787) (lf 134702523580428) (lf 10805829787) (lf 10805829787)) (lf 990904631520952460) (lf 3162407) (lf 918828887084269612))) (node (node (node (lf 872488965) (lf 123158724673588) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 16443277380) (lf 95119232770189) (lf 95119232770189)) (lf 1810645) (lf 94567328546860)) (node (node (lf 1187979) (lf 109958276907066) (lf 1187979) (lf 1187979)) (node (lf 532525) (lf 9395896332) (lf 532525) (lf 532525)) (lf 62129856716849) (lf 8412490002516081475612)) (node (node (lf 12416376969) (lf 8855473099850629562452) (lf 12416376969) (lf 12416376969)) (node (lf 118211393167559) (lf 130853024677926) (lf 118211393167559) (lf 118211393167559)) (lf 1720444884563509310) (lf 100059182432296)) (node (node (lf 12953329821) (lf 1103492969312894996) (lf 12953329821) (lf 12953329821)) (lf 12396716465226540187664) (lf 3211591) (lf 1026915279751823404))) (node (node (node (lf 13221601413) (lf 1026937269984591924) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446953) (lf 7305577260705321746440) (lf 62126769446953) (lf 62126769446953)) (lf 6913040483) (lf 9060565044)) (node (node (lf 5435957257) (lf 125351439925306) (lf 5435957257) (lf 5435957257)) (node (lf 1144019871287656606) (lf 118757188632596) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2007267) (lf 819740897981153308)) (node (node (lf 972878685320429704) (lf 9372026978707803340900) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 48933166964745) (lf 13557497930) (lf 48933166964745) (lf 48933166964745)) (lf 3227913) (lf 126450682773544)) (node (node (lf 15235063971) (lf 134700509823002) (lf 15235063971) (lf 15235063971)) (lf 1531270608053633044) (lf 3342681) (lf 9371900847131911159852))) (node (node (node (lf 79791760605864921497911300) (lf 1117018059967332404) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387137825643986964) (lf 972878683709308936) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1892455) (lf 7114014731)) (node (node (lf 14161207443) (lf 8855355995265201438784) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 10066984982) (lf 13624713411) (lf 13624713411)) (lf 8121147479) (lf 1008911880116764700)) (node (node (lf 720662262378037388) (lf 1103478674856214536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 118760409858116) (lf 1663051) (lf 1663051)) (lf 3227925) (lf 123159664312360)) (node (node (lf 1026915284114751620) (lf 1103490771363348516) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 972895731106496662) (lf 3285391) (lf 963870381587218484)))) (node (node (node (node (lf 1597573) (lf 954868679756480564) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 134703463465030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 136903762026697) (lf 3473791)) (node (node (lf 95118293082253) (lf 954868679756480570) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953526455) (lf 87970325725196) (lf 12953526455) (lf 12953526455)) (lf 69826572574827) (lf 864776894657396764)) (node (node (lf 12282159251) (lf 8855473095452583051340) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 93469494558756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 25233924184) (lf 819749693805658152)) (node (node (lf 12819095707) (lf 134699570413580) (lf 12819095707) (lf 12819095707)) (lf 5436465223) (lf 3408169) (lf 1026915279751774252))) (node (node (node (lf 1409392645) (lf 1117002666804314164) (lf 1409392645) (lf 1409392645)) (node (lf 96768634470540) (lf 134703731048522) (lf 96768634470540) (lf 96768634470540)) (lf 15101305037) (lf 1144008872681259052)) (node (node (lf 1302667) (lf 112157300195386) (lf 1302667) (lf 1302667)) (node (lf 368669) (lf 84672327663636) (lf 368669) (lf 368669)) (lf 1974510) (lf 864776894657495068)) (node (node (lf 12416458901) (lf 9372026969911710318676) (lf 12416458901) (lf 12416458901)) (node (lf 127008023109831) (lf 891806190077001770) (lf 127008023109831) (lf 127008023109831)) (lf 17114710206) (lf 112155286732840)) (node (node (lf 123708011454621) (lf 1103469879702585366) (lf 123708011454621) (lf 123708011454621)) (lf 1745107) (lf 3457353) (lf 1144008871808286764))) (node (node (node (lf 1105927) (lf 123159664312372) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 7305586267904576503816) (lf 132503030833297) (lf 132503030833297)) (lf 15369789635) (lf 100059450884107)) (node (node (lf 11879456909) (lf 1117024657037197370) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389089) (lf 693636812295585814) (lf 106115691389089) (lf 106115691389089)) (lf 2023635) (lf 900805692213379100)) (node (node (lf 87421711769747) (lf 9372063008604333998182) (lf 87421711769747) (lf 87421711769747)) (node (lf 48933703852041) (lf 118759604600920) (lf 48933703852041) (lf 48933703852041)) (lf 3178765) (lf 1026926274868150312)) (node (node (lf 8338730055520019054755) (lf 1103473178908606496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510330671253) (lf 3514795) (lf 1144037462198173740))) (node (node (node (lf 13490004101) (lf 1144040757645852724) (lf 13490004101) (lf 13490004101)) (node (lf 11437260579116744491030) (lf 882780299124572168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 127008828350631) (lf 963875882433953856)) (node (node (lf 1220629) (lf 8412670166292385923136) (lf 1220629) (lf 1220629)) (node (lf 55531042021443) (lf 12349292570) (lf 55531042021443) (lf 55531042021443)) (lf 8523800631) (lf 7822320292945868685340)) (node (node (lf 990879889489035404) (lf 1103490769484300296) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 927853687049044106) (lf 118760544075846) (lf 927853687049044106) (lf 927853687049044106)) (lf 3227927) (lf 125351439925288)) (node (node (lf 30239724199971) (lf 16443015204) (lf 30239724199971) (lf 30239724199971)) (lf 1108003719927611542) (lf 3482023) (lf 100062672109620)))) (node (node (node (node (lf 1204363) (lf 1035933474257109044) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 16443179102) (lf 1417261) (lf 1417261)) (lf 15101272265) (lf 954848891969896476)) (node (node (lf 112711552966797) (lf 105560230330426) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 792710505600253964) (lf 136352328261814) (lf 136352328261814)) (lf 132507192058063) (lf 1144000075715117084)) (node (node (lf 14429905047) (lf 9372026965513663807564) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 891802891542118436) (lf 1630279) (lf 1630279)) (lf 1121531563521802424) (lf 954857684640038952)) (node (node (lf 1297054836638056464) (lf 1103469879568367636) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 6375989319) (lf 3309873) (lf 819749694074175532))) (node (node (node (lf 4630683653) (lf 123158993141812) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 16442441808) (lf 3288719399) (lf 3288719399)) (lf 14832738461) (lf 105557411659787)) (node (node (lf 927828394321723526) (lf 1144030862041055290) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 69823216672815) (lf 104463537258516) (lf 69823216672815) (lf 69823216672815)) (lf 1974448) (lf 963856087936040988)) (node (node (lf 12416458889) (lf 1144040764222718054) (lf 12416458889) (lf 12416458889)) (node (lf 8486466157489772093574) (lf 108863462883376) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3260675) (lf 126450682724392)) (node (node (lf 8265006124671624773776) (lf 1103489670912180246) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14430134467) (lf 3178833) (lf 7822320301741961707564))) (node (node (node (lf 581639) (lf 125359358771252) (lf 581639) (lf 581639)) (node (lf 131954281685136) (lf 720650712538939400) (lf 131954281685136) (lf 131954281685136)) (lf 1876069) (lf 105562444922938)) (node (node (lf 1204243) (lf 7896107289032050409536) (lf 1204243) (lf 1204243)) (node (lf 106115624272032) (lf 96767089967126) (lf 106115624272032) (lf 106115624272032)) (lf 1728691) (lf 123155771768860)) (node (node (lf 1286173) (lf 1103458883646619656) (lf 1286173) (lf 1286173)) (node (lf 119310502125765) (lf 891817185193279550) (lf 119310502125765) (lf 119310502125765)) (lf 3293453) (lf 954875276826345512)) (node (node (lf 55528894308389) (lf 1103489671583268896) (lf 55528894308389) (lf 55528894308389)) (lf 9003002018649834291348) (lf 3457381) (lf 8855473077860397006892))) (node (node (node (lf 221195) (lf 1117024657037197364) (lf 221195) (lf 221195)) (node (lf 11437512784544503480342) (lf 7969885227341442498568) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1108016365720846534) (lf 963886877550231636)) (node (node (lf 10182981046450943836164) (lf 1026943873228505152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042086981) (lf 118757591285786) (lf 55531042086981) (lf 55531042086981)) (lf 16712130775) (lf 1008923974744850460)) (node (node (lf 4228128799) (lf 16442785800) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 14496235600) (lf 42336231399437) (lf 42336231399437)) (lf 3162395) (lf 1080990361923141672)) (node (node (lf 100066766635142) (lf 1103500667102363686) (lf 100066766635142) (lf 100066766635142)) (lf 66526426882121) (lf 3408249) (lf 112155286782004))))))
set_option maxRecDepth 524288 in
private def p17711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xef42134c2f883e112a616c08f0b0a067a10bc18904ea04320b4c0e7031e05a40ae41c7848a071c10b4c2b819200ec1c08092985305740798426984f10ec273852682eb02140ba4c2184121e12609c43d0a4d30362838530981710dc1c54c07894214c22c7c0dd05b2096a02ec1c31806163c02e4bf58a0a14d25e4c57317911f8629f819c8b0b15642c2461397ae067a2afc2270abd183e1c0809080d700bc035460d85da0c52305c4e30a4d166e1f1819f0b36043a2dfc5630b7d00362b8800c8c07153c03745fb874e0bb419d417b81ca05ec2ad855d0aee14fc086819d04e20b4c16545f985da0c622afc039038a085e047855f042d0a4e2828530851b0a3426c82928bef01f43f04215810208522f7c0cf182517b61cc83ae8bcb01f45fa45e382fa30822eec17d180d148e1cb8c0a83f301f4606400386ae000a0a9c4e30a4501be02c806e80d70164035407180b201c2036c05900d901ce02c807280ff01fc0a9405d80ba07e2049c07d0125085e040821682ab01fc0aa432980be0ca2047c07d011d0c9e02f83268657017c19541fb80ba07ea087c05b021d044602d81108227016c089410d80b604321b8c08306e1024603e8090812b01f404a45d78c0617722dec60f0b7914f62fd853c8adf17ec2b745638c16158a29cc60b0a71172e2eb85ca8b73175c2dc45df8bee17b22eac5f70bc916de2fb85b68ba717dc2ef44cb8c26132a2e7c6130bc516ae2d585d48b8b16ac2e7458d8b5617122c4c5d30b1914fe2f785888a77183429d44cb8bf2132a006c53f001914f629e800c8a7714ec00645398a7200325fcc0cb00b22fe23c2c05d0f092f46072805b17a1146e27e851a8a43138c29040a3810a028a234c4e508d107fe03281fe86ef022c1bb420380ca080a100c0650401081603282048437022410d43db89ce0f6a19dc06706750486031812081430214050446d89ca11b2235c4e508d50f7e27383de87bb139c1ee43d989ce0f6203cc06100f11476271851c8a3f138c28f415d810e057219ec06706790cfe033833e8673019c19c421d81120872612c4fd17552e7e1798b9e9847011c1fa4bf997f201aa5eac0cd17a92fc60c28bf10b3606725f8c18500ba09d45f8434180ce0d022d4c5d30b5115fe2ab860b0afd3086070810c981f036c6074c1f83be2e5260ec1c903d9306e19983f2983301840238078980301746004c17883e11323f0c7e1012515c62f78570978b06bc17145ad8b5a152a3c2c245178916ee30685ba8f03022405f456984ae02fa056c0ad0ad2043a3bfc77f0f02126c3c24c1580ca02fa609c3530755304605a825e981f12dc12f4c0d805e024a604c39500b20bac6044c0b80b230261a683288b7f16fc1d64c0780b2043a602c54f0b85158e2b180ac98070164104803300d53006072818301020a8c13a815317e216062bb858097f7072c5fd4bff839608da2dac5ab0b691b5e15386d68fc31f84056422f809a08bc0e581e88acb159405645e9811217a25fec0d704b52fee044822b04352fe65eb819c97ef07245e94bf580b2030c047806d17e7153c2ad4bf181ca043210ac2a3042922ce41c82a71165185e032861697c70ab43fe489f913e0ab4152880a913f2f8c44f4bef97de202a3d9c2a70f652fbe1528820920b0a944824bed80b2032c0be819d021a166e2bb85868ac317142d585608abf166c2e9855e97d7035c118825a8dc70a9c3714be9837611322a3c5470b952f9e0d8844c97cb13ac2894be3854e2082300c6030c0115ae2b580ac8b8f183c2e34be18816111a5dec19705a11846309861117792f7e0e481e897bb0a9c3514bdb85561eda5ecc2a70f39164e2fd859297af161c2a7c5fb0a9d2f5602e820b006201aa2acc60d0ab1166630685988fc3158c30585568e1f125c38747df8fc2125c3ef45678ace02b22d8c5fb0b61167e2b480ac8a83150405645778bf615da2b4c5770bf6159a2a0c5410ad1150e2a1859e8ae7182c2b94bd380ca0a0c0ff45e983a208722bcc1df127115062a085790219163e2f4858e97a3060c0864bcf8c16163a5e6c089039608722d6c60b0b592f2e059825a9793160c0cf4bc78ae617a6305854a8433022410c45958a8616520f8c60f0bd107ae0f5801503e12f160e381f88b3b0944056859d0c16158a30bc1c903fd17d630b84b30a8b15142fa4b8d89d62e322d3c50d052e047c134828e8a9315242d341d383a607542704ba7887e2e9a28dc4e3082e146a2a3c5470c0d2f0e08f8290978313b42884bbf81ee05225dec4eb0a5d2eee2ff85a18c1e16825dcc50109c60a6428f4bb78f5e0a9c3cb4bb589d614520e7c1cf0055169630985a49767139c1da8407087a041c1ed4bb18862149a5d7c6af056a1e5a5d6c0dd04b52eae271851a8b9b184c2e64ba984b202fa5d3c1b3013205ca233c4e508cd2e961fd8ba387660f2a002c013004e0c52001c34b15050006002800300020e5c1a583e5064e043c2d98ba18bde15e20e7c1cd039e13825cfc06707460ce25cec4d509b60fc2290c4fd0a41174630585d08a4710742914b9b89c6148a1fac06101b601e21f7c3f509ae0fba5ccc4d1172f10fc2934b958a26118c5c9c5ff0bb7183c2ed4b9189a22e3e21b8526971b144c2968b8b8bfa2e263098610970f13c428a43bb87720eec01549138752244a5c2c32506b1) (ReplayFast.packedGroup 6 0xc62323c64708221a3c030868108022a34208868f0d0210046708ce3869a2dfa670ca610c8e1044347806700c21a042008ce100ce04f45a6464794c2041c31182b50c8d338653f8cdf96ea0d5c5bb4a6180ce2b1c530834d159933762888a53899617f2528ca5306962942003c5b30b622e842b38007021d336e22a846899b3136c26a83f294d329a453345b98b72181a243c06716e9120e24384d50905314621d8c5099af2d641a78b4c99ab2d141a48b4c99a30f842124bb18a12333a5abc4eb0a552a06030806715012c9e04f839086e30bac1b84ae1885e149a547c06114e529860308a5494b3018c0308a588d130184530462d8d1a18b4668467b89c62ec233cc4fb0a3919de1bc831a8cc3113c230465b84aa0b8a320c641054e198232cc50105321472315c06700c22de41a68a8e882310445c0862b00c62bca316c65b0d1a07d4316462b8c560f940338b788c5718ac14e80630822019c1f78677055a190a315c41100c6019c1f7806516ae2d2c5708b2707ca147c27e85010d1219640fa862a8823104414e8679055a191a208c41119aa147427e86850cf60c94346467b884619ea66ac067169529a61038a6899a710cc29346678cce0a9c3234cd180ce01941928b2c999f019c032860f88aa12122bfc01503fd038e064818702ca183c2bf80e28c0710cc0bb43ab8756180c2e14155874e0cea071c0e302ca0552666c5070a65332e0e981fe986310c41b98c309993035403c4cc7855a2032662c4090889330e0de8448834f069c65d4cc1893a1326281853087730ee418b426f899209ba65fc2fd197b11442304cbb887211225ddc507058a14d22d1c2fb08c1131626285d308c613042648513177609ba262c5a30c0a09bc262851299730bf462d4cb788aa119a65ac50d07d90c7624b8451063a1232659c49508a612322f9c09f046d0c2e180830b0055175e2eb85f28c7b07d459446318836147a317c62f0c7a18c254dc229153532c60ee846489ff0ea4258440d881a13fa317c2a90c5d32be28283f0995b06ec1714cab892614da654c5cb0795329e21f838c994b103c1f84c99885a3262317c2a70c5d328e0428089046d3286042808904aa08da64bc085010e325a31ec2b30c79327e2788512993b077464dc45108c5326604580870855325e21c81b702e532560428011011200842938c918ad608e2335c2390c37004401081ec82df05bc289460989e209ec28a816f8a921822091c16f02460aac153861a8cbf00bc0368bf303f105be091816f054e192a30ec1af05bd05be0428087087206c40b94123992218740b78123010a021c0b984390cd505be648861d010a021c0b781af0cbe0ab431e44ff89fe147a649c4ff0822147a648c2b50c79323e0e882008ebf2f1c086475b8ed21d7c17d875a991b07241004c8b81ba0b6c12d4c8989e614b2643c0dd190b064c05f433f874e0cfa641c19305b20b2a308c6110bf932062288b9498ff119463dcb930a2531960318c6498ef12cc633c5450c09319603383ee84ff0e9c298427784ee131413f458197e6023a056c05b015901fe0c1807f0b02043a351c50b09c117ae0ca80ed0241167e1d185ea85a305f42cf8112833310fc04f817682d313ec280816905a20aac15382a90d4606643608c650f291a8e15382ab054a133435b85f510350b4635184fb0a0205a4633880503330a7421081bb02960b7c0cc82d08d47319c0b4850109f60ad43518c6518f51a8e15982b518fe1a8c2108c6898eb13342934c6798ce0ab44028c67055a0ac463986b498cf22643fd82b518e61b522fac4390a4d05a663a8169099a17d43fd82b10d6a149c21c88048beb31d40b484cd056a0ab436a8527087222620b4cc7502d213ec274829d18ee06bc16f82e30572093463385f504aa31fa3dbc81105661eda63fc80518fb0acc3d645f5919a17d44644c7798ea31dc15a8c7b8dbe31e614e8c7898ef0a7463a8c79100931d663a829d054e0aac63b86c118f310845cd4c7782d231d414e82a9054e13ec27481af05be0b8c15c824d18ce1e5412a886910ca17d624c85f50a5931d615382ab054a1adc40d8c73884231c621c8be698df1b6c158889698db113c2314c6b8b9e17620b4c4fd02d20a9c15582a5103e1b140d7886118cf1084633416989fa05a2634c1af18cf10e42264c65835e0a7416f82e304a60b440cb819902de052c0a3809b084601e20b4c4d7118a10b421481690891318e073815c98c3125c29643d9876e0f6262fc29d0a3d17ae179833a863b11842eb85ea86270c4c00b831c98bb10bc1db83da98b7171c2ed8461098e0f2a62cc3b30b8e0f2a62bc11f0a1a0fda62ac3b507b9314e18483de85e3136c234846700aa0bc418a4c51876a0f6a627c50d023e0a3a626c50d023e101c1f84c4b88b200aa624c6070a29311e2ff8514988b139429341b5876e109a0d3c1b5034e02fa621c10707b5310612a82e0987f095425f4c3d827a05c225dc255097530ee0418081174d30e630085ea974f11442484af9887e2e9c05f808502e516160ce8585011d2b9602780a095af01440f64ad595aa060c5724ad595ae2b540c58af895af06240c2818d15ad2b960c3818515c92a7e06780c3019a2a7a61bc03700b603142d485e3186b15cc2ab45a982ce023a2b5c4e503d90b062b585a9058130ce02180a09863)) (q (ReplayFast.packedGroup 6 0x62e34083fd0d0903fe5298512801f10fc0bb4003801e2964001800f00c60d34577405789a213341fb401d89ca2e3a007c3cb07aa062c001814307ae121c190800f003a019403080570d12299c543837d04e900761a18487003a0d6c29e401d80060f540c583cb07ae121c190800f0286038407f83e103ee05f4068810f0aee161c00e41f7868629c40308a4b04a2149a07fc3d50006062c1e583d7090e0c84007868507ce18aa00ec1a30562067a007c14301c20d0c032806100ae0074007832300fa00dc5428a6514be0e74175817d02ce031413a8379062a0f1c20a841b01fe0fa42b685730a7207dc2f14275806e01f4070817d018a09d40484323868601845268251149d0c860078343090e007419083cb062a0f4c29e4321890e0e1429e42758ab615642bb8323021e02ac19082748a7b0d0c5278486864715d4191856487d30384056856307c215b41f443238646043a243c3d714c11046062858487d3104407f43d780060f5c1a18349069a0fa42934411878e10921ebc00303160f2c1eb834d02862c34001834d07960f5407083430a7a0f4c1288487016217742088cd0890f0074007831506f200c424385748a7b000c1a6851986922db21ebc42d07ad121e2ac8091155d0fa65388a2887af0d3452085268797191c001438989ae137c14a418b83162a3a13ac03700fa03840be8091018a156c2ab85770a7a158c0fb810c84a3007400783890a31062e001834d16a902c60c583e7021d000e0338b4d0162294400140b1828602c205dcb6906a62dd2058c0b10175085e15882508177019c58440b180ce018c1f480b1017605f457540bb80060f54065806700ca067c2c3854f01762f5459640bb80ce2cfa058c3d7090e000c1a980bb07d20f54065803101ee0d0c0588067003a003c1e580e102fa085c16a819f0b0e096c2b7819901fe0f1c18a8b68842f02ec001862d07aa0f2c07083e9019600c407b806704ea0b4c2dc83c7087a03fc0bb856d0ae22fac2b98551042e300c58e45b986860f5400183e9090e0d4c05d862d0796038413a82d301ee02c4033801d001e2da418a819904b50f2e033806315d509d60338bed04ea2d8205dc3e900060f5406580f700ce01940318061028e052430983cb16562ba457d80bb05a60b545f88b5e8177018c0338ae9006216e4031806715d2019459580cb017602c46018b1f04b608c45fd821f15522cdc0478c0102f62d7a1e5c3f900060d4c31184150816108430f86210c4a0ecc27783cb0a2118b603380651659184e00c80bb02b916e60be80cb0c250fa61ea815f02ce019c1f48aaa8a330f4c18a43e980060fa4058800f014210c40338387144e149a1f4c0b1001e02842188343149e0e2a1ebc3d501ee018c030814681c71564047400380c2019c0318a5707aa29ac00180e314ba05f4070810f0aee161c53e80d1033e057c068806100ce018c52b817d01c2043c2bb8587017600640cf815d02c2296a048c167018a0242071c06700c2038c0a18a7e81c701840338343017602c400e800f01c60f1c1e4840114ea0c541f4851907ae10dc0df829d0d1d1466030806307f22efa1f4c34301c60f1c00e800f00ce01841e48a75062a10fc1ebc06700c225dc29340e381ee0fe4033806318ba0fbc33f400380c2019c53e80e3000629fa1adc01d001e10d453740e386b610541eb403f807e038a1ebc35b00c2019c4bb8b8f06860074007831514c10d6e030806714d6018c52b83d714fe0d0c00e800f06b6146420d829b14c20c64667862c86b70184033806314ae0f5c54083e90d1e0d6c17a8a6086b714442dc835a87af0f8c1ff84110d1d0f561eb83d519c929860338061150629ec1a28a8a94ab319c25843d594aa0f545308ac287ab0f540338cd4812708a404945ab8c0a145a220c4410b5615f252ac34907aa0f5c0338cd5027a2b021eac3d507ae04f45668a6d00c20d3452a4a6d94da2b0e0338ac694db0f54530c13d07ad1a3624c82bb19110d662dc835887ab0f5c34683d515791a361a1868d16a5293e53885268d1b0d0c1eb801d001e0f4c21883148a8f13bc28a43cb8a8e0f2a1ebc3d700ce29845278a6d0c8e1a32536c137089529460338cde949f019c5278a51158a0d5c5614a51869e0d345654a4f80ce01845288a4e94c3019c66b8a6c8c8f0184530864706962a2a513ca3106a6289a530c34f19c51a3666f8c6500ce018c0308a7f14ae0f8c342464780c22a321ebc34314c2191c3468ce1168e0d341a4834f16920f5c5b54b4999c22d1c53086470d1a0d3c1a68b4b16a12d1e53086470d1a33841a1806716920d541ab8b6517622d1a5a4c06706862d245b9835317622d9a02ec20900b93386346864714c20d0c033806114da338453f8a7d06a22ec453a4ce194da01841a18ce115120d145d88a7899c329b4030834306960d1c53b8bb187ae2d2e09b844c87af007400783d714df10dc18a4a6d80ce01845358a6f069629b2538c01d001e139c27283188d1b1a345308061027a29c2346ca6100ce1a3409e8b4a8d1b0d343464b53803a003c62283188d1b04f45a9464788221a3c670864707f22ec4346832509da1a1428885ff0b8e33a41a483f9080e339a674c64719cb33945304ce787a21a025d8c64714c22ec4672c061027a29ca5d8c4110686019c00e800f027a33541ea84251762) (ReplayFast.packedGroup 6 0x299e2848a6695372cc454d8b1499df022c6774cf9815e096a67bc29f19ab10945ac415b82b6335267ac2b9171933ce05a825a99e301542334cef85de00aa676c8ab080222ea536c2b314d92f661548bd899d71d9c0fa8924821f03840874cd784aa08ea52dccd710cd06b60d682ad14b533a610088f499cf0a5414f4ce589ca334a671c2ad1009055e0ab8171032203d20acc1590851329e285826909c1315e42682a7117524ae2868a6684d309a44954bc38f560a9c3c84a6d854e1eb24a1c29f022e0522495c26b0055206e536881a91470ab4451490f916224061538836904f250c413892a91eb14345e1488391b20a9c44148e1813e329a146c11f0519229662b84249147240447a840111c1209e200890e904b209415682a5101d20964518824835b229441341a5835a0692670c43f071d337e219842699af0a9c4654cd5878a10a25abc80d054a208a300c60116ad23ce46e83ff11e5334628484808b4711442d14ccf84220dbc2484ccd85da0cf2664c2b31091116e17d8cb084a31424270845b04a132ee2788b48980318046004b4988a22d22308c4eb0c2116ae2d584628fcb0904069859c8e8f1f94441472d8e8e0acc3964bed856621522d5c5d30b552e4e2888b9319352e3e5f680be965b105c41748778fb60acc438487590ea0acc5c74875965a1e72247c451091d14e643a849510ed083e29c820e9967114c27c849508e307d42384ca9824e04ac0b84c9385fa20a2644c05503d1319e63384b498f70efc2704c3d892e2f7a33cc29d0cf12e96185846684cf050c61e426585f22e9207ec6050baa11c2006c26704ca003407e4c658a123192637c45508d53196199848498bb005401483148d47139422a86a298970acc3e5493b84c213c413c490990ce20bc200884c87f724ec48483fa9277248449483ff120d24261fe840112110fee48683fb12751fbe27884ef0fdd31263c982af103130e639982af0e2930ce06b825c82eb021c0ba4c2d835a05dc06a81489803125c5ab4b9b853a2e6a5f8c43d020e10641ef4bed83660b825afc10716bd2f7e63b8be497ab121424083a706710c361868466978f07840ef8720977f07840ef872a97630adc3664b8f83ba1d1a574cb930a211dce0ed87728d6f31ec65e45e185fa32fc65485e08d4b1a9435b471b83c2077c38d46b795d21ada352c2ad056a1a92357c2b50d5d2d7e0d7817696bb06c465d4b5380aa0c625a8c2b30d592d2e17f8c5a969307745ca47e585661f9223fc4cd099e11fa5a3c43708892cfe0ed8768966f1e4415b86bc965b077c39646c3856e1b0a25ec25b09792cae2e785fc964f113c2768b948feb13b43fa430f88da11a41878c4a963f143408f83f0963b1424586c33307d91a9615986a48d6f1a8415786b6961313b42894afb87fa24e2574c2b115d11aae15986aa8d5f0acc3574ae9856e1e2a565c2ad0d812b1615a881a944f316c51346f1855a1bc2561c1df18d912e624984b89583141c29a469783be1a5a557c2ff17452aa6284847e951f0bcc1d183768c3f187c15a86d6950f0aac35c46238c460ab4153889291430a9c4504a85854a2022540c805054a206a537c2ad14db0a9c44c48a3854e228a452c2a7114929ae0d782e08a7b0c1c2ee452d823e14f227bc4f7057614b20d2c1a5017d03fe22984ed01fd172e2e585e0883713b420d8cb28c2b1b14158881e8c03180430a490b8802242a529c307196d24ce17a8cb68deb17fc28b452b8dea294a279c4f3093214aa496c4510ac51b1e49689328d131a24363492d893224b237ac2b5055a1bd2497c497093624ba43ac497093621d2533c3c109c1299662d85fe8b7f034c2df4a6188a2307a52fc01703d913160ef84c48037006c10e4a5d84a608ea44bca5d054e0ab444b4a5d90020a9440b4a5b854a2042498c49512611846308851494b30bf45d2469b8d3618aa52bc5cb09de3122303c5cb0c0e2f02529c6cd0562209a528c1e708d518063008be4949f12646444a4b856a1b7a168c05b05a1289e2ff8bb48c8f1a3c323481382960d940a347f9903a0ac436146c78d8e0ac441046c9901a0aac36441bf831e06fa379c6f30eb30ad415386de8de72014376c2ab0d811b8e36a86db854e0ad436d46d58d7a0aac400469b856a1b8a347c2ad056a0a9c36a4689855a0ad4379468589d613c43fc4681900e0aac36146478c4a18c615882a50d6918b614f8a1c8c57202c15586c68c4b1adc15587fa8c47204c15287fc8c3f1ae415587fc8757033c1d54613818a30b22cdc1810b351176065819e87a7037422e409389de0f4a01cc039012517b62058be880ff039403f45a9806e16a210ac2470429179606885ec8bc700bc2f24091806e02422eec43f164d16e614e86308b2f016c2f141f9818607e22c2c043199115c614e8c928adf0ab4153865c8adb09341704565836e32ea2b1c1df08c5155e1628ccc8a7b103c1f745398bb6165a243c025002607b222ec2db037d106e61c851487ef2f1c03643eb808e2f7a1f4c05102110f5e63782a505561bb21eacb4f16ba122c59a43d387fa0ecc1f543cb81ba112a05dc34d01750e16285845508fd0d6e06d825e86470bfc17e87588643035461942758d521abc17f86aa84a31174015421b83a2086a0fbc1f704a21a840ef86ae84a3076c0ee86c283ef1a4434d81e10d25))) (q (q (ReplayFast.packedGroup 6 0x1b42a585731ab20444512827105ae0a7a170c4cd09a6138c64382db182a339a13dc0f9144204fc4bf8357148109de07081108217042c07c81b103761a3a0cac70903be1a7a091c29f1441042e07d83f9099a13441f880f9036206ec40c82b10d7d03ee07c812b144103e66af80f907f203dc201814901f6047c42b40fb87f203dc20181490246138c0a8829f04f603e407d827709ce24241e480630a4a1394170897f021605dc6a0819901361cec42b8195041a0cbc1968d150636282a170c3f90806138c07c84e706da242213bc4e502df1cec42f81dd0f2903ee07c80f707f2100c0a484e502de03ec446416f87f2149408f844d10ad03ee1fc8525089a100c27180f909ce242407d83f906d903ee27180f909ce242407b83f90806054414f82d304f60f240a4852512fe00c4085815f01f605da085c0f907f203dc201814904f6138c27389090fe2219c27884e510be0c7c0918151053e018c08586430dfe047419783331a2a218417081f5089e0ae4239854904ed03ee27284e71a82066404d85eb065a0c6c36840f984f60f241fc80f7080605240a8852509ca138c27380f901f617b414f82d302de05dc6a085eb1a9e0fb42f38199013619fc36882ed06351b4627289ed145a277c4ba823103da060450581c917f2082c4fd45e789ca22321f6c3f9029235042f581950246138c0a8829f00c6179c17086d10a4a13342688d15084e0e8c1f645e783b217ac0ca84e3053e018c1fc84cd09a20b541f686d10bce09fc5de46d189ca09f22f3c92b0f0208d213ecbc70ee61f4a0b7c5ed0bce100c13d86d101f20fe413e816f1a9e1a6213ec4e30a4a111c383416f87f203dc0a4826101f2042c26684d109e205bc13e81f51a9e1c0c58685c48da30fe4292844d0c8517b607b83f90806054414b8149023e17b22bcc5790edd17b629283f9089a23ea2f3c27b01f20fe407b84030292054429285e70bd632a436845e781ee0fe40a884e3053e14942f682a7111109ee1fc8d5f04f6179a446c1eb13ed179e26684e709a20fb4490427b9abe0fe407b84030292018c085815109ca138c273831f1a36047408f829f024624a4491884d111a13c413085e7066e05bc13d82b905c2345462545e7924a33ac227847304fa15262a485e69a37139c49046f985c20a7a201c3f90a4a13342688403079227a45108a2f025e271c2268a411a3605f42bb8587033e057c2e2864306c20fca2e2c4e309ce242407c870708021be2201cd5f1aba27a44fb8d610686288409789c71a3615f42e284029ac3139402381ed039607ac2c28c23046d357e1fc8d4e9abb139427389230ece077c4264b8f9a2a2e3a6adca2f00aa17e2483c1c303f708fc0fd46f9920e03e437c4387870e0c6a6acc189021d355e42b88fb855a23ea6aac0cf1a31354e29281ab088d354625b8d4b099a134405f83a707d917e627284e70bf1064626684d103220fc26a7c5250899353627287009a971334268806300ce0fca6a4c4b7074e0db2609c52508891bfe39d80f90d3119fe26884cd07f20fb2321c4e70dfe215c07c89208c43139c33f862101f2190a5ebc50b052911c627c8470964b09342ef4b1389ce304a23cc4790055289e17c8a2694d307d45eb4a63962629a45314b139626082c1048b1896272c4c1068b24830f060c0c38af29a8f1e64404821310e535160e48ad695c3139c57040a38086028a3e3c37f044e1f1a6a1c7af0f12077c38c4c4d876a313265fccbf08022ba20a6c11f0299350629281709a7f072414581fe9a7b030c0374b3b8a6a1292103cb1b1676081c5944af595ea27240b3898495eb05940b089868e8b059c0b28af48e571de43a281e10e5521be0ed81dd10dd1e8669e87f303b61e8269ec1df03ba1e1a69dc03300d91b5e36b86b89a7305f40ce4d37805e01b269ac04708ce07b20cfc0d1033d0486243812083a307440ff4d33849a12d23f2c11f029d182e219860a8baf0ea417d82c18962175c230418d831a0e64160459d873206343f242dd83520b0c16e435986b2144215fc18d057e167262cc297035e0b722cec0d3073216722efc4510ba6177c62c846299eb125c67a82e1049a2f7a698c05519dd2ed61fe8bb49a5f176c2e3846504da0f3a696c18f02b934ae1ce82eb064d30d60488c350b2d34a616c85349a4f033403743f78196165c01883f69a4b0574214418b87f2062c621c43d18852f5e1318278833b032c0ce8bd700d9348e033806106d93486217842698b3123c0ec821104692ed65da8c590bfd347e1848cb69a3b11ec1004ce1813e3382318c2ad0c6100e606380388b5303142d4415b8866056a1ecc42f07b13426280829b1a11150602d8540800f016c0034d1b82fa043a68cc353006a01b20e7c047039d345e207836c9a2b094c05f4d13885a1122688c5db08c9343e20984469a1b093c633cc670a25342e21c869a8adb15b425a4d098842147a0dec1bd1551128625080be86e70dcc2134be98a6a2aa616380be94bb10545f44927895612da485c90b124d24ae04b8a5c88f309a449540d5866e127c55440a381aa028a182c457060a119a22cc47909c1079622c81e508d1341e2728b969a0b10fc681c40b0889340667d8cff88b211a263dc50d18f533f61528ce299f7087411c4b31854a1e22479c8f307fa100446f4b1580f2052245cc2a71171) (ReplayFast.packedGroup 6 0x263c271829f025a09c44c08117028604cc4c385971305045e09689810a4a265407c83ad089a06c4271829f04e204ac08b898317a22612096c4e3053e09c4292813d024e04dc4ca8983089a0e1c4c340538232033c056809d006601b42a685590032087c32f85e318560de41be815704aa095c056821f0bc6057c08c80cf013a00cc036854d0ab230ac32f854b0ae6006429284e309ce0a7c1388161025a042409e8127026e014c22689df145626fc1c3c3ad06ff05f4089412d815a087c2f1815f0232033c32f837d06f20274019806d0a9a156461580190a4a13444d5812d135d05860af83790a4a13440b3816502c2148c09689de82c3050c08b89d101f2304c1d64117822e06fa0abc15f0a4a134450a8a19025b0bbc0964119815a0064273821f0232055c084801700a62664061865f06f21494268812d02c1055e0af85e3132504664d880ad04ae095410f89930bc6057c0b3816513c6273c0df8a1b022f14940a18444813b02b404e8119133102760ab8119013a08ac368821f022e0dfc1c08a2e86ff033c32f4117819e13942738055022d055e08c809d04561b4427284e7043e055c37f805506860c6c1bc8993031f030c32f4157815a04644c9821f0186197c08c899306f2046404e822b0da2006410f815702c328dc1bf8a2882af1494268812d02be178a096c377017a349204ec9f10232262401780ad018601b42aa858d043e197c256838113da02744f78397075d027608c8989005e12b404e835f13e627d41cc88fa823308c44fb404b8096042207ac04f09ca139c07a41178cee197a08ac053021103d6177838681db266c2d4898281cf1cfc153874e81bf139412b85690f020214335401f938e2f444e940198032039c29284d108510066399806909ca121c06f84d309c6134412a801902f2045407a818f028e0a7c138801f134226e44ea8031021a032c058cba10aa202b4036401f8e6600cc012801909a6134408a80f5032e133412a84e30e6601a40c78147053e0a5413881790232037c29284e70eae112405088a50686007c036875f1385028668e84b6803f006426984d1022a03d4399818f0a4a055c12b84ad0686028200cc1190e66139424380250032045c096813301da07fc4ed8d41139a27ac4d389f902c2082413686928033037c27284870e66046400c801f0ad21d5c0138013095a22344f889a1137200c44908343124a01b44f7854b0ae602c44fa492187261394273831913da0d4c4938d18911b1ccc08c8019003e15a43ab8393095a00cc49080ad1119249e2aa858d075d248639980df0232006400f85690eae270c490854b0ae6249451880b1147d24961d384b692431ccc0568d3a8eaf033c06589e30286286a08cc1191489029613880a9014a062402e8a23050627fa316c4e30c59046626684d107f21d5c08c83f08eaf1ccc12b825507f2149410f84450ead23ee0678357111b0ebc602806c8eaf01a427184e707f60d0c3ab84e5090e134c268888d01ea04ac451c9eb0fa6269a446c1bf02be05ac2f1898113121f4e1d680f88eaf0fe4272848709c61d5c1d6894313d51dce3ab83ad13720f944f743ad8ee6138c1d68d5c8ee713942718d5d07fa24f40ef87748eaf139407c88570af22682399c257002625fc03c82550032007c25b8733093e02fc08a817908de0d0c06f8a410246271c138810d0afa16d43ab847b146a0e5c195832907ca0b9c5228365145d1d5e26684d309a22f5c1488197027203d2399c25512fe009426684d30402048c08b8291138e04e40a28a47136a2914384c3e301f1179e08e8ca48ac3138c14f8970875b0ff443340a189ca121c05080330e110286067806d0aaa16345238399004e004c27284e70bca0eb41bc80a10636261c1c089de8a9f15841d6452386fa059c4f0409d89ca139c12b8a710626179c04e83190052009c177856b11c204242fc802306f202b425685230ad20e4c4bf8a41019e0eb42e1854f1a7601b4384c0311341148e1728379015a09544bf8a41146a02f426684ad019e0e5c1d685c30b62148c23789270a6a0b24091409d89ce1394189801500aa027467d46ff89ca139c11c86d116a51bde6478c8d0471048e27181228da300a400b8c90815b2904056835106a629144bf869f828a2882056c343015a1614088868b945e1a1e02785f8815b0d0c29284e509ce28bc18980ad071a08e41778319002a0872056c52509ca139c1898055071a0bbc18c400b815a001c00583268d0710845d5467f8356112a321c7330e361d5a310c34d068a29ea2f6c0db0bcf012403c45c5887206c460b4549815e0214044825f046d100e34183fd0d0d0f361d983fd07990fb64998ba2865b091c2a0401b8472006c3c0431f95d232f218ec391071a0bd41b7831c85c30c4452842d78a4a2f820fcc2ff197904464bf8111148106465f981f883170d341a98d5b146904461a68a34821700840448011010a324431740f9821603e4510410b82160fe427184d11a9618840c5868a81f30b8407d810b01f20fe407b84cd09a2044418f819107e60cbc16b431f821603e408882db1aad09ee19783f2819b033c0668a0c822303e409f827b01f6138c4bf89c7142200c407080cd02210b8613d810b01f2139c271890905c2171415a86f685c3139c2718909035e228a16bc52507a603740ba82e08223)) (q (ReplayFast.packedGroup 6 0x154a003c39702fa0d2c1f280070012002a003c34b02fa0f9400340ed88ea116206fc20b1a4d001e0038326819f0f9c19540b185160b7a056c2eb0651029625785be8143018406d80be811f02d403c4081819e01ba03fc57f00f101de04b817680e30f6c6218c6280db01b453c834d16d501b61a28349151101a602182a9055e1fea031c2a70f51012e219815880870ab415982a70f49007e01481d508d20c6a00cc0c906fa0e542a7808e8003007c000801912ce010c09b8143025625844bd896301f20f8c4be4043803e25c400cc0190002010c09f8145025e267c4f289b701f20f8c4f340438002276c02181411439010e00c89a70002276c07c8129137a0f8c50f4019800204e409a89da8003007c00c84e309ce095c12a84ad000209c414f8561008601140928079021204ec4de834302be18b40be8a1b01a2067c2c5858d00ce0ebc1d88a17072a0de45478a1880870954271800104e20a7c4d3821f0086263c2d4855d0a7e059c00f8561033614942728a1b009626f4098862d089a03ec451819f07c205e4090404b82ce00dc0be861280870954271800104e20a7c4d3801f0ac2066c29282310b0a27ac60b87d30d3e18b2000c19b003e095410f800100c6010c2b0897912c603440be804b028e25841418c3701c225cc4af822d12da01fc1cc897c8097018c12a801f008615844b189790002006402586f703fa01a4028856a80d3000412a801f0086158437b81fd19f5012e0be80d109ce012c0b6815f12ca2f245e840438d3e010a031c043003e04c40314043944200040cd801f0032149427284cd09c6134412a829f050e0a0c021896312f605244b98d4512d201a437b81fd089a02841d683f30af2215a034c4e7043e08b4025896d02da07140528964808704e4000825509c60a7c14380691366066c26684d107e2010a034c13909c60954000829f050e066c10f84ad00d2271403885970b0a15f41a1858d147a1794521406982720954271829f050e03e41f080438a4a138c273844d07f601dc0298773096e0e9c021405389ca3072021cd1d08f600a41a04001803e00044b5804313fe27e409c812f134626ec07c83e31401010e0a289f88003007c000804300a6018e099897080a7018c12a801f0ac2046c06f8393023e066c27184e7043e12b44bd8d4f07f60d0c4bc80d1075e25c42e081270ab225842d487d312be08c44b440438002049409789a70336000412a81250262353c097801f143a066c292824d043e1f4c4f58beb045605dc4c78a05018a059c2d48037038e35342ad85930f0a083c64d4001843e010c034800100a605144de8c37027605144d34053828a263a000c06900a6010c00c8255043e12b4040800100da02b44c889c1186e26b2056c0d100ce170c2e085770ab203b404ec17d07ca044a000c4e702720114084815f131e26f450b8a1b02fa00043094081899a134c316807102720a42034c0530086007c26684d304aa087c256856112c625dc4af829102fa031461b8961027a25ec1f281130afa16344bc8067872e0d2c1d74053803e25fc26984cd04aa138c0218053053e0a5409c8145043e01c40cd852502ee138c273844d00da019c4c1899b02ce03e437e83fd0e0d019e0688067043e12dc1d380df032e01a2038c995138a30dc4d9406d932626c461b89c280d3066c4da80e1186e2bd42cd899680a7066c00f8525099a134c12b8255043e0a442b0898f137a30dc4d3804500f2305c1b08a1b072228541c0888a8087066c26684d304aa014c03484d3099e08c411681d7099a138c12a829f052a12dc00f806700320e9c06f819712fe019c04285250086161409c836100563504179838b0641014e116801f04aa01b44bf8a09138e290451a8139010209140be80d1072e014c4da406d899a134c034c2910245014e0708540803f01a40658a2104aa138c14f801f050a0a0c1388053045a027400c80ad1a76152c2b98bcf00da08243c28a0880db139c4dd859717a2268c4e5816d009501a6510825509c60a7c00f828300e209c4029822d013a00cc4ec89d704121e145e7854b00d9007e03889e91442007c09989c71442007c09e89b50196027412a84e314420a7c13880330162165a00fc053045a2824029806909c609545108071013a08b414f810d022e05242738019009605b4138821f038a007c4ee89b7014a272200fc05309c609545108071013a08b414f810d022e007c51240a5814a2f4200fc17f00a601a42718255144201c40a484e70032012c0b6815f053e09c422e85870aee007a08bc271024e0a1c4cf89a51352268c065824700b90436038825509c6288414f827100a608b404e80690a4a03dc0a48287021a11343e9410d93ca281c4ff80cb048a0172038ca210a4a050c222807080ff020419640719442138c12a812b028604dc14f827100a608b404e8257043e01c44d989a513360eb40e2810d02be05ac4ce8bd100fe15ec151859513520a0c61089a2821b0f4c0df81790326267408989a9014b15d42cc821480e3288427182550256050c14f827100a608b404e803300b2095c10f87d3140e271404081c501c2029408685750b3214ec03883d3037e064c4e88215144501c617284e509ce026c04f831b14560b9c1748a33151e28e2036c0ad00e1014e04e803304ae09540568119019e01b42a5857300a6) (ReplayFast.packedGroup 6 0x2b456485a9155902de30b835b052e204c69f82de81572bac0978b4c814f07240ff800706ca0d841a1804700a607240308271014e2b345bf8b7507ca09dc0f6857d0b6a34ac5bd808b19de108c07683850401029e0e4820106ca0d0c23780a7072e02ac2be85b5019e0cac1f28b808157118423a8271000e0d940238053039201845e881ed015609dc1f2809d15fd02ae04e8ab6814f118423a800706ca0d8402380530392018456381ed0602027457e806503062dc41ca8b77014e0f8c5bc40658116108c03240a7821e2de204ec301010e0c2c0798ca6800f001c30b826b008e07240758200800f01840e48d31091e185c138813506ca0d841a18047091a021c646846f000e2dd45bd839d0139001e053807b010e04e4247861704e204d41b2836101a2001c5a640a7991a11bc05b80850112021c247861704e204d41b28361068602ac04e8b75014e087c1f5409d81ca16cc5d0809d17a22bfa072c32b015a0f945be40a7814e2ce45558b7115fa091c1be816316c205ec04a400782fa0e5c003854101ca2bfa075c0eb0d4607b2247c12502722b8a09ac13502722c12246c30b03d911862308047183911861c28361196d013602681ec875f0aac15386ca806301bc1d7803115210196032802b040207fc1e286a281db08041e280ec88bb0dec2464459970e2e2c27b444d969e2a8c59a8b4516360f543e3444988021f02223c2b505662f72157c1dd03be1e72151c049063502961cd80a482130abc15140e989b213742404025881e047c0a58109004a0f04074816d19d1110e06c8c1888830a7c0a54109823e052c3f28045021110be0f28ba4800b001408a406b818601aa215c37d072a17da211c4dd04d62e92210c2b50e21107636482a7056a1b921cfc39f0813200c15586be873f0ad415386dc86e313c4275889082db14240b640cf873e033a003c0d1000d019e068806685370e741b84161853605821f7c22d18650f9e06d807e80d3087c0344373885a0dca1edc40b1aa50f4e0618d368763095411a43af805e34f216ec29705b90eb621b8cc2836b10bc0da43998a0a301a0e7c061039d0e1e21b8c16821f1104087435d973e0e321aac3b51a410d3e21b844c825b110c2e8858280db04b4036834f06960d1c53b412d825a0d741aa835114f90d765b2835714e904b60968b668357113c1fe81aa86b31064629432d94ca145a0a9c15310c50c8e266853085cf13e4534427984b212fa127c4fd0c1e185c66d41ab83562e8a0dec415188505e663b851282a70e1c0a9885b08160b9a0a9c17902a60cb443d415382a621e40bc882106460eb43028545049e12d20bcc3990fee06f443e84f5070e0c8c0a988790376111c60b83f9084220cc43d85110c0a15143a0856d09ea054c43c85110bfa16945c486050a8a16dc15c852f1016098c304827907ce0d640bc835c87330c8c0a988791a1221ec1d686050a8a0e6441081bb052e34cc17143999a1221ec0de887d09ea0c8c0a983990e810eb60de887d09ea0e1c22283f90a210e666868878870f10e4315432989fa317a191cb5d0646054c43c8449185e10dc41983a910890b962278470837b0b940de8435086e214442283f9083e1084205883310f6216c52b8264837b0b940de842110f506f6172815310f20ca4224838710b610245fa883307522114618864f0ca206f40d38688870f0b9427783f9083e105441988510a2217fc2e38a59188a21aa194c3290fee2eec5f7432985ca0ca424984f102a621e41fc8a550a210ca617283f90a620a4c26484d510b621cc5e086050b6e107c20a883310a22e1417a82fd08ce21aa172cd0b088e0b940dd882085cb342c22382d305c90c8e0dd868882a70e641fc8323198221cc194884502a620cc210840b082a21ec42d88510c0e0992191c329108a054c419887d070e21ec1cc83f9082a0c8c4288ce5144e21aa1ccc42d05cf0b9c223438788422e6c196cc730d110ca617382ea86470c8c344432788160fba191c5650d350ba617f8aaf0357172c2304153883e193c328844b02a621f425f84b701ba06ac250415382a6111421a8851089612fc25b80dd10f6112c32786510cfe02fc1d3836706da0bd409483ef05d1054e20e8153097e1114225843905b61a22127c24f0e810bce21a8a5c85d710dc22442e9976a216a173c1bb05cb06c434442c18802289a096c12d16e50abe157895509362562157c49709322542151c95712ba12544ad40f181e234b214ac50907e50a460c0817f0c210a2e614842a825712640954285889e0562137c4fb0b71095e15387b4848b07ac5ff81ec84572aec5808a9915b62c84591837d186908a61538750844305f45fc421595522fd2107c503038f128c29841c5838a071c3b041e3804a00a462e830f0631075e41481d585fe20aa0e3c75b038a0be43ae41c586461d6a0e1c431072106fe24b848e833f140c29a417986a6082c25a416d881e306a0b5c5db0b4209bc23141618846140428f415985fe11820abc3330c1d051e1628bf4821b04345508a9904422a7209bc4d709be0a3a096c06d06a629fa095c44f058104861fe8aae82371adc08cc2f50bb904060808198822f0aa4402410d821a2ccc1138b18821b08a41118b1681f7072464681eb191232da040c03506a60202005c1d10c2e08e2004c209038600cc04081e30b12)))) (q (q (q (ReplayFast.packedGroup 6 0x66e35c82b30d4d000e001842e830f000c0f14185800609420c1c003042905ee0018c8482df000c5c7416580062fa20b1c0031a2905860018aa882bb000c25041418006069209fc00319dd04d6001830e8253000c643411580062be2087c003175102fe00180be8057000c01540fb80060eea06cc0d911b503c617f81aa81b3048446f40b1854e20ba054c0b10cf202a2064c003017a069a058c0a90162138c15282ab19a61baa054c0b1120202a406480b1022a188c0878bbb054e036407884f10fd503c628880f101f617fc08c8c5a822b188c071c1bb1a2502a605480d9016102a6054890d0152032405880e3021f0a9c48440e3854e038a072c42d088902a606480b1054e20dc21680a901c7038c41440c9819202c607280b081fb131c0ac40b181fa02c421886630a4e22ac00184cd09a20dcc1d68be8816303f445488a7177622c445688ab110e13c4058810d9696311a081c09d179a17ca07ecbe3112503ce07980fb85520a9c3c640f38f4e0acc3fe40f1854e2a1a077c09f047103b62a28b25096503ae153815281cb19e431140e396961bd206cc2a71055033e45680c9854e20c205dcc1f0e9502de162861c816310b4054c3f908890176061805d180602a43af40af81ba097a047c0330441000e001808f0ccd02b62498458813b027c11d408f883e348a001c0030c81020e22780fc80ff0ecc66e407d8d5e1b0c3cb406780ce2a2c28c8b7480eb137426c84df19961212033c0bb0c422a0a030c43d07bd017e24a805b88ba12c201fc7d107fa1f2a01bc40b0cfd004601b8010807709f40b7403788f612da008c06700be161403a807d01b60d6c12e807905a6087c0088013008a00dc098814100b602f4301815d007600fa02dc14100c2345416182de806f087c0338061006e0ce468a811f0352052a01bc47d08f6017c1d18337006e02c40a540378cb204a416c81bb035e0a3c09b80f107ba2b5401f83fb00b600da03ec00700be11ec033858500fa08ec10d407d8466070c547844c806f00dc5bf407580ea019c1f381ff002a01e406c82e280eb07fc03a8339024611f41de81d280eb02d403f4067827e0514033801517a601d41f38c250df101d6033801517a601d42c28145025e04fc09c847b000e09c414b808300fa33ec25e407d8b0a11ec003805f18de0d6c119810d015a02741f08c5500fa023c1e48bc2813b16145cf822b089609f43ca4083852e161423d80070436303c11d407d952201f40418abf15a62ad455c83a104960314168408f954e2c1c61b8ae681072bcc5888ab3186e2b42033c14500f202d419c812f08fa0fc41de833880bf001c024836105da017c03c80b50272051419d80830671017e1b0804905da001c030805f00ce333419d859f0172080c1aa81e280cf0d8402f83e70092001c030808f05da019c23e847b0bf20ce41da84070106040c0e9802b19de02240428233021a0f5431a408380ce314466d831680cf336c18c405f80920d8403c82ed06c201242fc8061015e02d4134833b067207f423b809c800f018402381c900a6001c03c81ff015e02d4646805f08ee019c1768269013a0ce203dcb6f16ee0d145bf405f8106018402381c900a6001c0ff8079015e323402f84750a1602dc0f4821f00f609c4221858502720514056caf1161e2ac461b8ace81070724003804700f2323402f806100a607fc057850b08ea02dc0418443160a011c0f4821f04e216145718c371545020e041813b1579020e5ac807b800e011c03c805f191a11d40e481ff0a1602bc221805300c20fe40f68067016e02b403d8083194e0a0413583050a42052c08a85f507f502de144808280bf072402381ff00be323201dcaf7168a2c1455181830076058c20840ad8a1a0fcc66c84df013902ae2778370806f2ac45c18b63159e2df4064824b006d029e209843507bd027663d8478810f12543c14007800e07240338c8c8107138403dc3c5078600aa033c04703da115469a403f95ce2bbc5498ad9156a00fc5794037806e10aa032c3fd0edd017e0e4838503d900660dd8c2e800f029c0038aef025e2d52003c047039207b42f481c9040211bc00c806506860d8400380a701560e5c0338087010a017c55a8aed15be2b7456c8a93015a034c01b822302ca038c2d7405f8392080423781291a7e04bc59a807b16062d0459e80d1048e017a03dc0d3047a2d3c02fc08500f6021c1cb805f015a16bc2d885bb0ace0a6c1be8aa5030a2a52033c30100ce185c0e4820108ea00640328361014e02ac023805300c20c2c04180ef194d020e100847508de0e5c02f834315da2b7c56e809d010602b4069823d15b216c40c3856680cf0724033406583920194033c1ff03921184100406585de011c03081c919de022c029861704d203b200cc1c9008e018430b81ed060201940238365014e019c0678617000e07240f68309060e0c0407d821f191a118423a816104620d840298061003212b41ad80b705b606ec16c8129026e2a4c5768ca7052a0df4201867c80330d0c03080e502522ad45498aed013a00dc56c8165003103961a18ab9152e2c2c04e80370e8a0062067cb0f02522bc2033c617000e011c0e481ed060e0c0407d821f191a1184237823106860d841b280a701560e5c0cd80b7095a127c1bb80cf00ce17945c040cf8686170c2e085b10ab2) (ReplayFast.packedGroup 6 0x1c3a06cc2b9195611c2056c10702ed024e05488388013002404987e9054e2212049c2ad054a1f9a02fc13d024e0ef465740098012227a00ec0fd1a5d0026004805f00860074004863109e2046c134400980860f7400e843f188a0022030c4510d6e03fc64d400980120074030840b168d0186004801d07c613c468285130bfe23fc2ed811919790076004801d0816039202fcce50c61007600e83e507c6007667e80091766339427888ff0a2611442ff85db003a0564474401d902e29843a9400d805e1042004c2730012003406c801d05ee017c15883d707fa1afa02fc01d069e0ff420085c51059007618f801d105e09ec1f2401d87fe215a004c00d001200740048061001a036402f82730a1e024c14f81bc812702b427885130bfe171c132883d07da024a132c2b10d7e099435c40ad85621af202fc00d0012010621c8c44801303640048273008100260048061001a010c287829f0a7a3352004c00900c2003427880d90a2617fc2e382ad109a215c5d182f5196e13c442685130bfe171c42b8ba3054a203427885130c0a1754056805f08a62182056c84319661cda02fc5130c0a15142ff81f100be2182004c0610a1e010c67b800d04e60c4406c850f043e079414f8b5900120c5c65b8cc106be14ac05682c2862f143c14f820307be18f418b40098686117c66d8b1b08da080c1b280091651024e27885130bfa173430285d5107620f4414809310850c46672800c80c30364006806105ef0c44318406184e60364152880480830ac4360400d81b2018417b82ad001a21641fe884e801b13c428985ff03e2176c22886b7172a30ec17a804103b20dcc1fe8159107a00341d68c4886e713c42288b950d6e010428985ff03e230ec006834f90960ffc41585c5063f0d3c42642f780c2036417b82730ff213c428985ff03e2114418f8b9318760104006c4f10a2617fc2e385fd05620f5c30c800d0d7d0bde1b98268801b0ecc17b83cd001a132a1b9c06109e2036428985ff055a2e4c0ec831f05ea07c422882a500860eb41ea4273855a0362030c04301b209cc31883f909e2041c0d2806105ea1adc1bb427381b209cc0d2863084e70364318837709e2144c2ff81f10bb609cc18f82f5055a2fc41e44359892e13fa0dec41f16b1036606c83dc82ef06c421c8177013606640de84150772018206ccce501b10c4621c81b1020e10541ac817100c217ac1888c2d1629036627885130bfe206c0d881a507760dcc1f580d90332010a06cc8f30b8e03641cc43eb903610e40d881a507760dcc0b885eb0a1e107c220437389e2144c2ff81f10b8e176c07b8373079a114465e8c9b05fe239c07f83ea8777206c0d288f709e2144c2ff85db1936171c1dd8816873323dc47e88e304ca23aa06cc5c70bb60fcc1cc80d887e723942d188dc87d7206415987b887cb0ac456543e3958a1bba1efc2b10d250f763478624801329cc0048b5487ab200408687fe879320bc2d1883e878b0ad434b43bf8e36190c0ee878a8777077c1368753079a1d521dac59d09610c96467810d116d024e1d984f1012509ce5c98451063e03fe0ec82f50759024e22980ff064a11cc13980928343105463441878042061a00fc1c9003d062e1a1818a81a303440d042958a0a09fa121c4570529029612180a4830f00540c3401f802a007a038c3b700e106860c081a0873b0e743ea43ad81de333c67043a39902054a1d0cb45169a0d145aa439d88921f2a1ccccbf098617821c3cbe503c618121c2c41318d10df61be88a110450df61528cc686ef0ab442f426984d2226c153881c86e723f41e688f686e306ec1c342ed85da1a8415486b486c30ad43554355856a2d421a7c3fd10ad0cee34982ab0e610ce615a82a70dc10cae2078b1c864f125c4a443178c2a0ad437841ff83ca055e0ff815681d3137c26c8ccb01d10c3e542881e861b0a9c156889c80eb134c03a430b95f6248a184c4f10fe90b6627682d8860f0acc1548806860b0ad4159869086070c0c34882b30d250c0e15a82b70e290c065ec87b685df0bbc15482a70f0d0bbe3cf82b30fcd047608e816c8587185c24140698586201c15487968087010c0348b310f150bb615b82ab0f110b6e17f88f082af14240ab42d989de13c444742c988aa0c32161c2a705661eba14dc72305661cf214ac30308cd05060a08176851f0ad43864289823e0c9a140c7990552202213ec2b3054e1ec2114c2290e850196032876684f70c245f84277881e09ea09ac46d060604d2135c507059214d2134c2a5055a201a12ec42d0a4d09460dd8c1680970ef40254247848e0a9c1598718848f1cc41548714809f013c0bb424185ea2e8a11ec043187108de11a804d046d08e60008bca83730a9c46140b7852e02da0bdc1b902f508c6199852c845721c4111c2a711a5088620f8c6884370b0c05f4185877e06120c6c4b10482034c0c642158b4a24ea0fec0b1121d07a621a8405088902ee0dd834e816302c436b82ab017502c60fe80b1017707a445688af08a213ac05d41fd8aca188a0f6c3f918d107a605488b283a707640e941e3892e03b205dc0bb0ff902a6054861e83a70bd463f41c784262e9a0e1c2a70e9506763178160806b05f401a819c835714140e340a9962602a20d3c0d704bd069621e841517cd060e1cc81828337066c15a82b70f19)) (q (ReplayFast.packedGroup 6 0x66e08681a100c5043608686f28297052c15381df0323326c45b414b97ca17f45c486050a8a13ac3b287630c52189c6308c3d1802125c1da401d8bb60072086c05b000a0bcc19c810d054e0ad436c410d97ca17fc2ed82b5054e1b6c34a856305fe043202dc05b10d2052c02d8005109221c40d28855030b0bfc0f6832c8297016c04dc6cd0556204202dc09b00c606440ee814b02a6061441f8be50bfe176c65e82f503e2114430285450b46016c5f88834830b2f942ff85db033620fa0a5c1dd00c6026c0c88be50bfe176c0db8439030a052c0a985a319ea343c41a418580c6026c0c881b703ba0614423414b836e2f942ff85db02a607e40a541dd80c6026c0c881a184aa29ac15c84b9171906465f286050a8a17fc0c8815303ba20fc2ed8153197a11440d041dd97ca07560538604833707e442640a784aa029a0c8c1910336054a0d0c1f1083a016e24b805a83370d4420e419184aa2f943028153014f12e42ef409b80c6029c002885f013600140db814d10da061667a815282a30a5c510414d84aa0e62053c0a7000a217a053c0051082018c00284eb0136029c634841f10da1cf41938830814f10e40db8c410cb62ef41338c6881370014340407d84aa0ec466b81d106c9018e18082af00fa05340a882b300c6029c159872106220acc5f285ff0bb60a9c0ef846505f6026c3d340a783420acc0c8830505662f942ff85db03be05ac23282b501ee0bd417d80a70d4d05460a682af02a2061439d8be50bfe176c64e8152830b06140a64151830a1e5204dc4190135053603e8be50bfe0abc002814d056608641598be50bfe176c15381df08ca1eac17f87a8829b2f942ff85db029a05440cd873705361ce20cdcbe50bfe0aa42ed8cb110020bfc18b4151829a05445f285ff04f2077411081d4829b05445f285ff0bb61e3c3c88715029a088414d415197ca17fc2ed830303360acc15a815083372f942ff819b0d420adc161419b8bb6066a15bcbe50bfe171c2ed878f0f2204840a680250f250abe0028bb7000a0c1a03ec2470602001403484eb00fa0acc5a4815280fb01f4536879485370bfc01d846480fb01f400281850e5a09e65f285ff06060a6c10c82b30e721cdc0f68b4a8433176c38e87150e3e007617f801c821b131c697407d80fa043420a8c6904320acc5d84219882a31a410c410d80fa001415788770872043413c8cb117da0bfc664410d8f461f243e784f1021a100412887c2855f01f4002887704320abc5f682ff056e1bea157c00510ee0864157846504f3174c30282758a260acc34241d58bb60acc0ea846484332f6c358407d80fa06160d0831080fb00145f285ff0bb601f40c28307056632c411081d583aa324c41d41d588b607520c2c07d176e2f942ff82210309084e17f8464830b176c0c2814d0f7a100465c41858f221efc0ef818508c9053617f82c108ca077c3c6407d80fa06ec0a6407d97ca17fc2ed807d0566066e65882b705ee0bfc35d414d975e30bc0a6415183ee09d4232414d97ca17fc1a582f71972066a08cc9f7140608244bf406780ce05141d041079442149a051c15303be1df2002cce50009013e082804e800b00143234071852e2f12002cce5000a1bca00cc4990e25001600c8004804b0a5c0dd8024800b339400283b905ce0bcc1dd400585da0fe413c800506ee10f416e8107035e01c40b8409b852e041c0d783b301460542002c2ed04f2143c109823b000a0e64495809b00f20532002c21305da09e4287823b06420fe41cc83fb000a047c08c421385da09e428783bb0732242c1ce8ced029a0a5c10980a304322a6a1ddc34b05d90ece21e8b5e86ab0a9c46642ed99ca0eca0a7c35502a5052e1768152808b06ec08f814b081601140a743b387660c441dcc25308da2b9468043b399b60ddc58983b286ef0ddc65686f287670ddc28783b319aa09e41bb8cff19d2137423443b384f20e6614b8cac829706ec205811f029500fe13282a9007d05361fc83fb035e0e62002c3f907f6001414b814c87330a5c3f24377852e09e21b9c2a7116d045e5368116835706ac0b2436b854e099213ccce504f10d5615987b2862f1e3c15487fe85db214c67a8854822f045c3ca427986aa191c18b827908da2b9466b82ec86cb0c84531435586c20c5c323827908da2b9466b8354862f10741b08365062e0ad43f843658da60c5e18b836189ca09721a8c1bb19e90c5e18b835109e2144c15a86050baa1c146598cdb0e050d460a9833b04f60d4466d86c486a30aac66d8808869f0ad415386ce8697066c20082f6866b0ad434e4317862e1cea193c327049a0ea46334327847608d42c281d114c50c961538694862f0ad434c419183221aa2188c44705d90bde1b08b3685cf0b0c35682b30d810b0e15b82b50f29064615b82b50f1d01ae0c8806a80f70c4c03d80a8856309ec46340f18ed61ddc3b1877d01e21dc2145c3251179036622980d905cd09ee64f8b2b196509ce1d2828a80db0dac03680a884cb22ec1fe88c083fb07f449786c683fb24dc498893480f701ec0fe8b6d06962da20fec351068e2dd20dec9131219068e24a8326808b01141fa418585f60bf43e241778fc2157207fc31301fd01d619a80748237299c0c2802a804f009c18c4119973a11aa07fc06703f903f623d833e8197032c0d140e5892a) (ReplayFast.packedGroup 6 0x93c02a860c820f0d7c1274105886e10e40274103865e345a080c499092e1df2059cd55180a02ca07fc379062503ee5f98c2a81e326d4293409f813e0c72015c02b01162382015c1af0055020e27680831611039e0f589f700eb1cac03a886f177e1e6a03ac77910de1f62011c02300ea046a06cc1d900090346107826b017d018e0318643103a076c3dd40c98f9a2cfc42740c582aa12da059c39506f617ba013c0b304bd004e00980268057090c080802a817b105c5dc402b83ca00ac0f38134816b136c17080fa804b102c6348024815b12644a6409d827e0e32012c2f30049023604686028133054c0ef815303c21c9a04ac2fd1075023e1d7880f056a1b9a03fc07f0f360aa4407407f8566095a03dc1bd1281019608f8557058a169c14681371a3a32d2031c45f077d017e2c2807900920e4201fc0bd095500f6186830e806b0034004402f94de2a02007c143027a0662006c0631626018c03d807f012a003c21f8c75192a040c1298d29001a30c40b08096801b10fc293845f033203dc032800d14420b54017400f80c606bc04a806300f602b4171809d006a30c40ce809900be003a01ac06300f601fc04a809d058e117c0f580ad0a1e0b8c21f8527016a0b4c0af803f0bd6145c2ff85db006a0b8c09e808e806b29140a28425068600d417a846513d2271c4da897f007a34e201ac343006902d6171843f02be05c408a8267195203dc0478065052a015a047c2e302720b4c05a808e815b0274031807b087e02b204ec06300f6025421f809798ea14d204ac063035e018c03d80c9013e10fc0b98bbd0129019603284c5063d0256031807b0192027c10f807f06f20b4c0af800d07f2025c04e8b0515462d0c0bf80c502ee025204ec43f0332049c5cc8c7507e100be2f9809d03962b5a006c09f0332087c169815f001a2d645828b43154604ec0bf8411005e29ca006c139027a2c3c5b18ab1151a05fc00640c980fe053c06485ff17ca09d43eb40c988be176c01d8c9a816b0b8c09e81a0816300ec4fb408f938a25ec4f9808f13c902b616a8106812f0dac18f407f80c606dc175807b80c62c4c00281d900f601fc15388b5111213c45ca8c7f08a20bfc45e407f8fe213c41d1407b80f60fe4634806280f700140ec85170bfe176c64d807b054e119403f88b705ea018c22f82fb17e202c203fc00503b2117c28b85ff00f616ac26082a70bb6326c145407d8052297a03dc00503b2145c2ff85db00ef326c0a9403593d228bc4bf8035138d01b60f5800480c7018c3234067856a0652031c067184e1a6c031806d056a13c422882a7183e1a52031c3110d3601dc03684f100c60aac28988110c0a029c20e80ed09261254264880880c71b0403d82b500f6019c21b869b08a201dc22f834f054e1b6c0cd84f104c2018c65f86dd198a02a203dc0670d36117c03686d509e201f465f807a80fb01dc04d407b86e202a203bc69b06222f9430281e3083a2f9434d81d5062101b61a781dc80d30ae410a406780ce0ad4033804f03b20aac1d184f10fcd019e033804f03b20612033c6b309e2013c0ec83a280b70bfc1e7404f800a191a022c701056a217a012c025008a32b200dc1750281001602d807d016e016c03e806900ce001464182d504a6057c29482d300360e4c5ad8b0516aa060409680d0800b019c02d806d00d201f46518005094601ea002c05b00da001403e850f00fe10cc25383a5074e337c0da83c3035e0b8c03b80ff06d2013c18d401b858e0584042801a80db019c03e806d05aa2884669406d80b61324036407b92560582036c07d0aca081403683b700f61d34153873a80f7081c5318145188501b602d829300ce081403f800500fa01a46518565086601b40b0853109ae109c1b78a8f06ea01ec114806501e2106c073407b840e298c03bc14505460d9c03d406d816a06cc04b807705c608cc10e813d027204140148341063601b2033c05b033e016c002807d00fe01a453580d900ce124c1268b3b09d202b2033cc9718e2107c20a80c901520c4c0b783a700cd036629b805a815b05e446482a710c901a600280ad029601a203fc05b00fa02dc02d807d00fe0954650892b14d60b1c0ae84ba80ff02b402d807f055e12745368247061203620a5ca6d02a61e541778cbb048d01fe02d8cc100b60abc0a5807f048d052e123829305b203660a982ef0502144c5a486050bfa1e242ea85a501b102b62b2807d80b62eec37980ad029601f40ef8185830a144c2ff85db0373326c34d418589e20d3a03ec07d02960614249831102a606e427881dd8fce0aac35941b98a261814076841c830b016c14987ef0296144c2ff85db02a610240c282f30da9061622881f900c61fb413187fe82970014086c3390d0101f602d8bbb00fa02b6056833a80fb01f418840ad856a0c9203fc1df164e09f2031c3fd00fd016e031810d06aa016a031c1b9029600140568062829706e40a5810d00b622e41538185117d06e6086805b03370ad415386e88297043402d80050445043602d8005021a06e45f285ff0bb60a9c3a6892d118d04360868063000a052c056c3850159052e08681b703362f942ff85db00b6018c10f82d303ba07b400e814a83db07b43b58cf50ed907b615381df193622f20eec10d036e066c02d8005054e234467a88ce834325ec507820d13e5))) (q (q (ReplayFast.packedGroup 6 0x47c13884d1163e04f4501897f136a27dc4cc89c701c2017200ac001004200bc10080150052103c27284e700820c64517897f018a0d2451a4021899a134410080db002a008403c820504b6047c2d38277043500be000802f040901864dc83f7134100be01784d30fca163c62740418c3e182c02080610c3d01064878041006a00942ff85db08be02a404989110176326a030c08d0082243c01a80250bfe176c0678cbd09d607c4079806116260252046c041121e033c22884eb183e0232067c153054e22ba020c023019e010430f40bb83be0232032c40118ad00ae134802b01c5011e0838114807b0584299402f852e010a012c14b189a00f4012802e807b00f405d8065004a011c28b83f917ea083c08f8289163e0ccc1e08b91088a041421c854905e20fa4068817b079603a201ec0250a2613b401e40bb804a04fa032c043004b009428b83f90a2613b45f2850f00ca02ea023c14b022e008c28b814d008d03a60748148822f045c09fcbe50359045e28b851309da045c660803c822f051c05e40bb904e08c449f404787f20d840dd829701761f94634804f000e011c47a81cd03dd029608b80a48257045c16840f981f22872094c90305b623e204ac1d705f60252074c58501d103e607c89a6812f025c01141178252050408b4129855a045e08b8129025613c431c82a70cad04ae08b813f0a2504a608b813f17ca04a45dd812a829702f428b413f829e17fc0a5813e829f053c1b0802a829f0d84034414b83e230ec0a74117822e052a0a7c0eb0cdd052e2b7863f02830a9431d413f8cda0a9c3264129825219d2095c65d054e18fa08bc02318f2045a094c2a70ca9045e32982a70ce5045640a82a50ffd041e15382ad1129019614b806482030fdc4e3401f854e007a07bc153054e19c2076c40f196901360e4804c80b70564263805a81d308ec023824481a704a429a40bd804602f417980c7804602f40d28646817b02f41cf80bd07fa1b8a05ec02307f231c205bca9f01a6031c52640b5823621fa04fc2ad078902360e1873480570a9c001402380060a9c03440039502000c4328c3f022d000e0a981171502008c001885f177621a424b80ed1502008c015886705322eec434849717720fe4001885f08a21724046883f0bae20bc05e840d18ae2abc42b408d9502045c0118bbb10d2000c04f885e8057000c42f8023022e2a041c38bbb10d1000e0118a810056196443384ad022e2eec001402b80462a040808861004612b454084ed01ed008e39d87f1016e219c64f86050a8a023442f827b10c2115408b84e50c9607940118d1f059202d4417883f09fe0d6424988690a0603a42704023811a217c05b88670fe209ec4308455022e119c17a813f03ca327c2ff85c709ca2a0408381ff004600ac379402380460c52083cc5710ae0c7c5d140b7811a217c570867b0e7602dc27e8cb7022a041c5d540b790c21254046885f022e079454087f1095a07d41018b2f0cf21292046c7f115020034433814b011a02dc1378868816f138c0a7883f08a2045c10f86450c92125c2eb882f0a3602dc43081410255053e21d8526811b215c046867b107d023662b8451150207e417485d907f2173c194808d0e75052e540800d0ae2219a080c65910cd000e03486ed10d22f94302854508aa21943258d07107e054c1ac882f02b6000a07bc0690a2617f45c4886510c22eec4348a4f09320ae40bc824d0556316436040b785ea0bec59683d8811b32cc43040878efe0404043401f803e232407b808d100901a60b8801f119203dc40280e3011a230a00fc0b700d2053c46580e31186007c68f8c56803f01a40a788cb01c6230c65b82f51982233422a80b714a603dc1e38bb51182055c00f8c6481c703dc0af40698e9a231407b880501c601a207bc11719c6226461f8171100a052c46482d304e2199433488c71776233461e8be5092e18143008b8d0a8a0632046c08d0e9902de05b8ce502a902de461880502de053c465815f0de602dc07b814b035e066463e40b7855a226405b88cd17ca17fc0ae816a813f027c379416f82de05c60a788ca81c70ab4071889882df230c0af816f100a2eec0a5416f918622ac45a82fb100a23345f285ff0bb60574232408d8296143c03488c51112327c2ff85c705661eb40b785bd011a2c4c3ac408d9156315c67682b50dbe06bc01588b507520be41e8838301ee02320b7cd1f03fe32dc62b88c104ca0902034c14b00d205bc4644069919622240fa81170eb22c2412a85fd00d229aa0b7c8cb05622222095c6610bb617c42ec8b890932293c09584f30d1a0afc259415f900a00340a5415d83be1d320a7c0e3029d05565258804829f20140a5c2ad1131038e14e81690a39030e29c84b2812f344c04b8ac1181a09ac64c842d036209cc0bd4031818616040184097812e064c07182ca812f10b404b40d981b2326a0a0c2e518d6198209fccf108d100fe01f84b6827702e425541378f421cbc38b81e10e9104d643a877b0fb6076c438412d80ea27aa04fc43f013d046e08d84e504ba219208dc37d10ca21b4096885d0236214c1fe85470bfe171c09a8a59106904d6096885d0236214c1fe886d0a8e17fc2e38aaf06e2211a096c86d10ca0df40068025852e009208dc11b10c9049e35b815282370bcc5ab410182021dfa08accb719b6) (ReplayFast.packedGroup 6 0x4e1068d26802327dc0008a1109ca138c11d8999008601d403683790071002e00084e503920a1c0e88009846e07aa000c0010016004400a80fd0026002200ac0130002002c26784cd002a2f544bf801707e9005600880130002002c19f8009946a25fc2c28c230011004600980010082002c008897f01b617b403c8a2f002e0cf451a83470d3e2912008c0130002133c266848108fe25fc06d8079002e0042009c00b000200545cf85250032004c1ae40198016000400a8b9f09ca139c1898a3b148202cc5174015946a0004020834d1481004e343838a801f282411289f68013010429284e509ce29044bf8345145e0c4c009818700920272000c10b06860064004800101b6037406b836d0036048c1388015043e003a00ac4e509c607ac03a801512d2275409e813300c1003e292897f13d2266451085e3027a059c07840018002002429284e304a2296a000c0090052000412f40098686002c292800904e20544510800f028a050c09e813312fe27a408080f08013006401080090a4a0942010c00b00420bd41b4869f06cd008627380970156139401a830b0a2a17fc2e384e709ca315c5d1893880330d0c0058525003202f45108a4502860d8c1af813d026627a44bf8a41145e03c44e38d5507ee05f42a882710a7e048c16980ca8033138c00c800100fd006600c84cd066209fc01f40198032006c01080bf0a4a133c26684d1004e12a42408a49005e065c214402f89c606a416f8a25052e074450482a111b2235c24b88d4804f13340b24021899a129c01e803e8037094c014401989c62092007c0c71489002e00781510015005627284e303d604b2007c4e5001e07ac005801509c6139c268801913ee01d400680c9163a01042008a44803313940f5840b0161003e00a800f00320f84268816d081e00ba00cc00f0206003c005810b002a134408e8162801f003c00582530216006427284e30082006c0b183db148201ec010897f031627dc3ba800303be24f2010c52500bd006e0208015099e1334010400f8016042c00a84cf099a003400d8005004e0104007816300430cdc24283e70221003e2728a210082139c1ed8065148a003c022401b8016003400d8019002a093427284cf0c2e33442498b8d00421fcc15e88068043003427282a717be234200dc00b0216006c00a82530076008400684e5045500ee26681aa804f0054268832a8043138c441401b8016139427181eb003601d44f582d517ea1d1a00dc4e5012e003443b40198002002c12c810b099e005406a80bf09ca07ac1ed80b08017006c013800118221524010801509a202840d3800b06560062013c02109c60a7c27281eb13d6018c09b8097059e04d415d8a128037006c010c239004d006e2728021000233cc0f58bad19f2028416b801b007625a200dc02100022eb467982d709a2005408f816d009601045fe82710a4a015c4f1835713ca04f400d86a480af134400a816d008213940f58bfd07c2139c02b89f1131226e41ab835306fe27cc4f68575027a0c4c2ac89a106f2024202bcbad05ae139401d404b89ca07ac01d89ea804302bc138801507c2097c0d3835b0182012c010804113d229040888a2108f60a0c1438a49144a271c1cd824b0255008626880208097134400c8021866603b200cc4e50086087c2738041148226644bf8353031628bc08c80ff00d50056010801914420b5400a84cd0a6a00fa014c4e509c6039a010c01500520f842668c11024609c408f89c70096034c4f4817d02262e842a8832306b6069c010897f13320d0c1e9404b802a006401fc4e3094a0424524401989ce025c00a84e5094a29240fe801917f627dc025803f006a00942ff85db03e20a1402b815303be021a02bc44f0422149424d8495092232f4440891f06de0bd40f0838f045a1f8a01fc03f093612544a7404b812e129452484e5009601744a2404b97f627dc10884e7012e129452481fd049a149401a80250bfe176c0f880a3197a07e45d382f500ae0dbc1f7838e803300542738097094a29240fe8029049a139450480190096054c4a28953056613ac5f287dd0bfe007415a89150e1603bc0e985dc8097025c272804b00bb068c4a3404b89ce025c0fe84e3006a00942ff86050bb615140fc805700ba012c06180b480bb122401a80250bfe176c23181d9197a0bd40f883ad0fbe0acc6a34057923230f448b404b851e0ad40724019812e139400c849b092a253c4408035004a17fc2ed8ac304510066504809709ca054c01f8035004a17fc2ed801d056a00640258c311236126448e404b817e015c06b89988033025c0a982b5009600643884057849202fc060855f18d900fe056894a8053022404580b9141228ec2538a49091603da00ac4e50002005404480850c3627dc5048999012e089c09d86350c6e18cc24d8a48802b0054014803f0142249402b403f802a04c4014801501b63542017c125025e03e2014c01501b600045e58183007d0086520897f005e010200ac0150002139427184e7004200a416982590216060c0f5805d008225fc08c89f7006601d409a800d14421da439e8c8b080227a415a829117f10176014840f021613342688d490bce043a017c1110bf60d4c51740298042005400084e509c607ac14f8561165227ac104823c80430004269801511ea0a5c5fe84e503d6)) (q (ReplayFast.packedGroup 5 0x176c22f8cbd054a04a2007c0eb004a17fc2ed800d01b1002e37188970aca315a000c0250bfe176c00081d91936002c44f4001801a0004027400b801a0014007800b04aa01c4371400f83b2003401285ff1a220bfc2ed8c9b06e601da006c00d00220034009800f006a00942ff85db002900460088013801e00d401286050016029c34d400d806a003c00680250bfe176c0098017125a1a6a00bc00f012e003401a80250bfe176c005845f066a326c1c38066802b326c3444013801e003401a80250bfe176c11481df19361082008c00f013e003601a80250c0a002c0a9800d014e00d40a9800b02360e1c04b802502a6002c2ff85db197a0bd403b81d903e211441d6809a801b00d401285ff0bb601dc0ec81f102a6002c2288cbd05ea0eb4323400b8022010c00680250bfe176c64d81d9197a0bd40f880050026008c1598c9d0016302a009c043001a00942ff85db1936117c6a182ab03ee008c2b280428023010c00682970132117c0f58b1a80170dbc0e38730800f00ac021803703d2047c008840b0a1a340c04b810508721524243807d07d20524003800b059a0e22008c011004606ec32340118362008a000c00119a5003e0008b96801700040e74009803e000a000c001144204e40a2812f0a4a03c452289c70e12291a000c009000212fa004c0011422004c008800b0012003c4bf8a41000203340c5800109ca07ac11b81c108de01cc2a58bcf03f6280a009c009002e25fc1058a0280230004272801103d6072c117821f0ad601540098a0d12de263400a8a0a8027004c00881cb0ad6015427281eb043e08bc004897f041627f44c589fb002b0e041a9818e8027004411781cb0ad60154028802d09ca07ac10f80090002004c05b897f0a4a0e4427284e7002a27f44c98a29047e07141a1806f0062154c2a18216802b28bc040854d0ab230ac4cc4013800228344b7898d141603ec040401180022844007c97f0012280c0058009023227dc019846f120e16445e785590a96037c1a1811114820044040868a801700244bf8a0314820004508820b045212bc52480970949002600084e509c607cc0058c8f12fe2844520800f001227dc11a820d00ea1ca43928723095e020a004c00109ca0724004400f89ca087c0f5800e801725fc00581110026005c272804303d6290451a802913ee0e5c002820d00660de41d5400b802e139423d897f1482292402c84af0452083451089f7031600540268bf7001628bc4cc8a250032271a009c97f002628d200cc38103120292009c01708de0004520811100820da400a823b13ee03d40198013147616b460440178002284200ac05500a5) (q (ReplayFast.packedGroup 3 0x1c0028002800f0a9c0008069000b1594002400180022092002c08f000300140048000800b0d84000c00500020432002c00104d215940114001806a00942ff85db001a0004002804e80032c4c000400583b206e2000c03508be00942ff85db0b8e0004005800f000a004402d8121042609b40038802802300140068046800b002c01285ff0b8e176c002805b05fe056410984c104da049a002c00d000a003401285ff0bb6003c0ec8190801f002c00080250bfa2e242ff81f1001a003c00884eb0026005415288ef18c20a840df4015854a23b2009c0250bfe0bfc00e81268023003c04b8905001e003404b80250bfe) (ReplayFast.packedGroup 0 0xc01186830001000e0b480018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17711 : (runProg 6 (evenMask 217) (s17711,get4 s17711 0) p17711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h84 h87 h90 h93 h104 h109 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s17711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5330 u90 90) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z6438 u111 111),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2256,Z3860⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5416 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,(R Z6866 u111 111),Z1369,Z1369⟩,(R Z2661 u116 116),(R Z4562 u48 48)⟩,⟨⟨(R u76 Z467 76),(R Z5636 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1741,(R (R Z7409 u52 52) u116 116),Z1741,Z1741⟩,(R u121 Z3048 121),(R Z5036 u48 48)⟩,⟨⟨(R u7 Z714 7),Z6030,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R (R (R Z7849 u52 52) u111 111) u116 116),Z1937,Z1937⟩,Z3445,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5348 u90 90) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1077,Z1077⟩,(R u76 Z2287 76),Z4086⟩,⟨⟨Z295,(R Z5518 u93 93),Z295,Z295⟩,⟨(R u30 Z1449 30),(R (R Z6990 u52 52) u116 116),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2859,(R Z4921 u90 90)⟩,⟨⟨Z545,(R Z5754 u48 48),Z545,Z545⟩,⟨Z1767,(R (R Z7555 u52 52) u116 116),Z1767,Z1767⟩,(R Z3121 u116 116),(R (R Z5066 u48 48) u84 84)⟩,⟨⟨(R Z782 u48 48),Z6114,(R Z782 u48 48),(R Z782 u48 48)⟩,(R u7 Z1997 7),Z3564,Z5216⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5367 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z6682 u52 52) u104 104) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2423 u45 45) u48 48),(R Z4266 u90 90)⟩,⟨⟨Z334,(R (R Z5552 u48 48) u93 93),Z334,Z334⟩,⟨Z1574,(R (R Z7150 u52 52) u116 116),Z1574,Z1574⟩,(R u57 Z2939 57),(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R u76 Z590 76),(R Z5850 u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1817,(R (R Z7721 u52 52) u116 116),Z1817,Z1817⟩,Z3324,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨Z811,Z6206,Z811,Z811⟩,(R u121 Z2125 121),Z3690,(R Z5251 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5398 u48 48) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z6791 u52 52) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4374 u93 93)⟩,⟨⟨(R u1 Z389 1),(R Z5591 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7254 u28 28) u111 111),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R u121 Z2964 121) u125 125),(R Z4973 u93 93)⟩,⟨⟨Z653,Z5958,Z653,Z653⟩,⟨Z1848,(R (R Z7780 u52 52) u116 116),Z1848,Z1848⟩,Z3380,(R Z5142 u84 84)⟩,⟨⟨Z882,Z6326,Z882,Z882⟩,Z2189,Z3782,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5335 u90 90) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z6486 u52 52) u116 116),Z973,Z973⟩,Z2273,Z3864⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5424 u48 48) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1381,(R Z6874 u104 104),Z1381,Z1381⟩,Z2732,Z4602⟩,⟨⟨(R Z491 u90 90),(R Z5673 u48 48),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1752,(R (R Z7472 u52 52) u116 116),Z1752,Z1752⟩,(R u121 Z3058 121),Z5046⟩,⟨⟨(R u7 Z722 7),Z6046,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1968,Z3472,(R (R Z5194 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5352 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z6610 u104 104),Z1088,Z1088⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z4147 u84 84)⟩,⟨⟨(R u7 Z314 7),(R Z5522 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7017 u104 104),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R Z2875 u87 87) u117 117),Z4926⟩,⟨⟨(R u76 Z577 76),(R Z5772 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1788,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1788,Z1788⟩,Z3211,(R Z5070 u84 84)⟩,⟨⟨(R u76 Z790 76),Z6134,(R u76 Z790 76),(R u76 Z790 76)⟩,Z2042,Z3611,(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5372 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z6710 u52 52) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R Z4287 u48 48) u90 90)⟩,⟨⟨(R u7 Z338 7),(R (R Z5569 u48 48) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1598,(R (R Z7161 u52 52) u116 116),Z1598,Z1598⟩,(R u57 Z2946 57),(R Z4949 u90 90)⟩,⟨⟨(R u76 Z594 76),Z5856,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1822,(R Z7750 u28 28),Z1822,Z1822⟩,Z3339,(R Z5096 u84 84)⟩,⟨⟨(R u65 Z840 65),Z6234,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2151,Z3712,Z5267⟩⟩,⟨⟨⟨Z141,(R (R Z5402 u48 48) u90 90),Z141,Z141⟩,⟨(R u121 Z1276 121),(R (R Z6837 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z5601 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z7273 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3018,(R Z4978 u93 93)⟩,⟨⟨Z679,Z5974,Z679,Z679⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7801 u52 52) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3386,(R Z5151 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6342 u52 52) u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2208,Z3803,(R Z5314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5339 u90 90) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z6526 u52 52) u116 116),Z1023,Z1023⟩,(R u76 Z2278 76),Z3880⟩,⟨⟨Z269,Z5480,Z269,Z269⟩,⟨Z1391,(R (R Z6899 u52 52) u116 116),Z1391,Z1391⟩,(R (R Z2744 u54 54) u61 61),(R Z4904 u84 84)⟩,⟨⟨(R Z517 u12 12),(R Z5704 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1758,(R (R (R Z7486 u52 52) u111 111) u116 116),Z1758,Z1758⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5051 u117 117)⟩,⟨⟨(R u71 Z736 71),Z6074,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1976 u104 104) u118 118),Z3500,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5357 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z6634 u104 104),Z1114,Z1114⟩,(R u126 (R u109 Z2382 109) 126),(R Z4200 u93 93)⟩,⟨⟨(R u71 Z319 71),(R Z5530 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z7032 u52 52) u116 116),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4936⟩,⟨⟨(R u76 Z581 76),Z5782,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1797,(R Z7633 u28 28),Z1797,Z1797⟩,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R u76 Z797 76),(R Z6150 u104 104),(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z2056 u48 48),Z3645,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5378 u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R Z6743 u104 104),Z1203,Z1203⟩,(R u57 Z2512 57),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z343 7),(R Z5574 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R (R Z7170 u52 52) u111 111) u116 116),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,(R u121 Z2952 121),Z4957⟩,⟨⟨(R u76 Z598 76),(R Z5864 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1829,(R (R Z7759 u28 28) u104 104),Z1829,Z1829⟩,Z3355,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨(R u65 Z849 65),Z6278,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2162 u46 46) u58 58),Z3750,(R Z5278 u48 48)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5407 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,(R (R Z6845 u28 28) u111 111),Z1341,Z1341⟩,(R Z2635 u52 52),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z430 65),Z5607,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R (R Z7288 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3022 57),Z4986⟩,⟨⟨(R Z701 u94 94),(R Z5990 u28 28),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1893 u45 45),(R (R Z7821 u52 52) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3417,(R (R Z5161 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6382 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2238 u111 111),Z3827,(R (R Z5320 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5343 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z6546 u28 28),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u76 Z2283 76),(R Z4057 u90 90)⟩,⟨⟨Z288,(R (R Z5514 u48 48) u93 93),Z288,Z288⟩,⟨Z1427,(R (R Z6957 u52 52) u116 116),Z1427,Z1427⟩,Z2830,(R (R Z4914 u48 48) u84 84)⟩,⟨⟨(R u76 Z523 76),Z5746,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1762,(R (R Z7520 u52 52) u116 116),Z1762,Z1762⟩,Z3107,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z6094 u52 52) u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1986 7),Z3519,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5362 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6658,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u126 Z2390 126),(R Z4255 u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z5541 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1553,(R (R Z7080 u52 52) u116 116),Z1553,Z1553⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4940 u90 90)⟩,⟨⟨(R u76 Z586 76),(R Z5796 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1813,(R (R Z7671 u52 52) u116 116),Z1813,Z1813⟩,Z3317,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u76 Z802 76),Z6178,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u121 Z2117 121),Z3658,Z5238⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5384 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1228,(R (R Z6762 u52 52) u116 116),Z1228,Z1228⟩,(R u121 Z2542 121),Z4334⟩,⟨⟨(R u71 Z365 71),(R Z5586 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1640,(R (R Z7186 u52 52) u116 116),Z1640,Z1640⟩,(R u121 Z2957 121),(R Z4968 u93 93)⟩,⟨⟨(R u109 Z629 109),(R Z5869 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1839 u52 52),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3373,(R Z5127 u84 84)⟩,⟨⟨Z864,Z6302,Z864,Z864⟩,Z2183,Z3775,Z5301⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5412 u90 90) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1363 u28 28),Z6859,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2657,(R Z4442 u48 48)⟩,⟨⟨Z459,Z5616,Z459,Z459⟩,⟨Z1723,(R Z7367 u111 111),Z1723,Z1723⟩,(R u57 Z3033 57),(R Z4995 u48 48)⟩,⟨⟨Z705,(R Z6010 u104 104),Z705,Z705⟩,⟨Z1924,(R (R (R Z7830 u52 52) u111 111) u116 116),Z1924,Z1924⟩,Z3427,(R Z5181 u84 84)⟩,⟨⟨Z938,(R Z6410 u28 28),Z938,Z938⟩,Z2242,Z3833,(R Z5326 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5331 u90 90) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z6442 u52 52) u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2264 u12 12) u48 48),Z3861⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5417 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R (R Z6867 u52 52) u116 116),Z1372,Z1372⟩,(R Z2662 u116 116),(R Z4564 u48 48)⟩,⟨⟨(R u76 Z470 76),Z5642,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1744,(R (R Z7442 u52 52) u116 116),Z1744,Z1744⟩,(R u121 Z3055 121),(R Z5037 u48 48)⟩,⟨⟨(R u7 Z716 7),Z6034,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7851 u52 52) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3469,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5349 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z6586,Z1079,Z1079⟩,(R u76 Z2288 76),(R Z4094 u48 48)⟩,⟨⟨Z296,(R Z5519 u93 93),Z296,Z296⟩,⟨Z1461,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1461,Z1461⟩,Z2868,(R Z4923 u93 93)⟩,⟨⟨(R u76 Z573 76),(R Z5768 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1770,(R (R (R Z7559 u52 52) u104 104) u116 116),Z1770,Z1770⟩,(R (R Z3123 u116 116) u128 128),(R Z5067 u84 84)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z6118,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R u71 Z2016 71),Z3568,Z5221⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5368 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z6690 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2425 u45 45) u48 48),(R Z4278 u90 90)⟩,⟨⟨(R u7 Z335 7),(R (R Z5566 u48 48) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1585,(R Z7153 u104 104),Z1585,Z1585⟩,(R u57 Z2940 57),(R Z4946 u90 90)⟩,⟨⟨(R u76 Z591 76),(R Z5852 u48 48),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1818,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1818,Z1818⟩,Z3326,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z6214 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 (R u109 Z2126 109) 121),Z3691,Z5257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5399 u48 48) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z6804 u52 52) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4376 u93 93)⟩,⟨⟨(R u1 Z392 1),Z5592,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z654,Z5962,Z654,Z654⟩,⟨Z1853,(R (R Z7792 u52 52) u116 116),Z1853,Z1853⟩,Z3382,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨Z887,(R Z6330 u104 104),Z887,Z887⟩,Z2196,Z3784,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z6502,Z976,Z976⟩,(R u76 Z2275 76),Z3866⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5457 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1384,(R (R (R Z6876 u52 52) u104 104) u116 116),Z1384,Z1384⟩,Z2735,Z4614⟩,⟨⟨Z493,(R (R Z5689 u48 48) u117 117),Z493,Z493⟩,⟨Z1754,(R (R Z7477 u52 52) u116 116),Z1754,Z1754⟩,(R u121 Z3059 121),(R Z5047 u117 117)⟩,⟨⟨(R u7 Z723 7),Z6050,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1971 u104 104) u118 118),Z3475,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5353 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,Z6614,Z1103,Z1103⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z4154 u84 84)⟩,⟨⟨(R u7 Z316 7),(R (R Z5525 u48 48) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z7020 u52 52) u116 116),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R Z2877 u87 87) u117 117),Z4927⟩,⟨⟨(R u76 Z578 76),(R Z5773 u48 48),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1790,(R Z7613 u104 104),Z1790,Z1790⟩,(R (R Z3232 u61 61) u64 64),(R Z5071 u84 84)⟩,⟨⟨(R u76 Z791 76),Z6138,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z2052 u48 48),Z3613,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5373 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z6716,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z4288 u48 48) u90 90)⟩,⟨⟨(R u7 Z339 7),(R (R Z5570 u48 48) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z7163 u104 104),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4950 u90 90)⟩,⟨⟨(R u76 Z595 76),(R Z5857 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1823,(R (R Z7751 u28 28) u111 111),Z1823,Z1823⟩,Z3351,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6242,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2157 u46 46) u58 58),Z3713,(R Z5270 u48 48)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5404 u90 90) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1277 121),(R Z6841 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2611 u118 118),(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u65 Z422 65),Z5602,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R (R Z7276 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3019 57),Z4979⟩,⟨⟨Z680,Z5978,Z680,Z680⟩,⟨(R Z1868 u116 116),(R Z7808 u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3388,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6362 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2213,Z3805,(R Z5315 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5340 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z6534 u28 28),Z1032,Z1032⟩,Z2279,Z3881⟩,⟨⟨Z270,(R Z5509 u93 93),Z270,Z270⟩,⟨Z1392,(R (R Z6915 u52 52) u116 116),Z1392,Z1392⟩,Z2825,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R Z518 u12 12),(R Z5736 u48 48),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1759,(R (R Z7499 u52 52) u116 116),Z1759,Z1759⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5053 u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z6082 u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1977,Z3501,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5359 u90 90) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),Z6638,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 (R u109 Z2384 109) 126),Z4236⟩,⟨⟨(R u71 Z320 71),(R Z5531 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z7034 u52 52) u111 111) u116 116),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4937 u90 90)⟩,⟨⟨(R u76 Z582 76),(R Z5783 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1799,(R (R Z7641 u52 52) u116 116),Z1799,Z1799⟩,(R (R Z3259 u125 125) u128 128),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z798,Z6154,Z798,Z798⟩,(R u57 Z2086 57),Z3647,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5379 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z6744,Z1222,Z1222⟩,(R u57 Z2518 57),(R Z4307 u90 90)⟩,⟨⟨(R u7 Z344 7),(R Z5576 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,(R (R Z7172 u52 52) u116 116),Z1606,Z1606⟩,(R u121 Z2953 121),(R Z4959 u48 48)⟩,⟨⟨Z620,(R Z5865 u117 117),Z620,Z620⟩,⟨Z1831,(R (R (R Z7760 u28 28) u104 104) u111 111),Z1831,Z1831⟩,Z3357,(R Z5117 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z6286 u52 52) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2173,Z3756,(R Z5292 u48 48)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5408 u90 90) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1355,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1355,Z1355⟩,(R Z2637 u52 52),(R Z4415 u93 93)⟩,⟨⟨(R u65 Z431 65),Z5608,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z7290 u52 52) u111 111) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3029 57),(R Z4987 u117 117)⟩,⟨⟨(R Z702 u94 94),Z5994,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u109 Z1899 109),(R Z7823 u104 104),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3422,(R (R Z5172 u48 48) u84 84)⟩,⟨⟨Z917,Z6386,Z917,Z917⟩,Z2239,Z3828,(R Z5321 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5345 u48 48) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z6550 u28 28) u104 104),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u76 Z2284 76),(R Z4060 u90 90)⟩,⟨⟨Z290,(R Z5515 u93 93),Z290,Z290⟩,⟨(R u76 Z1430 76),(R Z6972 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2836,(R Z4915 u84 84)⟩,⟨⟨(R u76 Z525 76),(R Z5747 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1763,(R (R (R Z7529 u28 28) u52 52) u116 116),Z1763,Z1763⟩,(R (R Z3118 u116 116) u128 128),(R Z5060 u84 84)⟩,⟨⟨Z758,Z6102,Z758,Z758⟩,(R u7 Z1987 7),Z3524,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5363 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z6666 u52 52) u116 116),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u126 Z2391 126),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u71 Z327 71),(R (R Z5544 u48 48) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1560,(R (R Z7093 u52 52) u116 116),Z1560,Z1560⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z4941 u90 90)⟩,⟨⟨(R u76 Z587 76),(R Z5800 u48 48),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1814,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1814,Z1814⟩,Z3319,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩,⟨⟨(R u76 Z803 76),Z6182,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u121 Z2119 121),Z3663,Z5241⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5386 u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6772,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u121 Z2547 121),(R Z4342 u48 48)⟩,⟨⟨(R u71 Z366 71),Z5587,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1649,(R (R Z7213 u52 52) u116 116),Z1649,Z1649⟩,(R u121 Z2961 121),(R Z4969 u93 93)⟩,⟨⟨(R u109 Z632 109),(R Z5871 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1842 u52 52),(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3375,(R Z5128 u84 84)⟩,⟨⟨Z875,(R Z6310 u28 28),Z875,Z875⟩,Z2185,Z3776,Z5302⟩⟩,⟨⟨⟨Z194,(R (R Z5413 u90 90) u117 117),Z194,Z194⟩,⟨(R Z1364 u28 28),(R (R Z6861 u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2658,(R Z4486 u48 48)⟩,⟨⟨Z460,(R Z5618 u48 48),Z460,Z460⟩,⟨Z1724,(R Z7378 u104 104),Z1724,Z1724⟩,(R u121 Z3045 121),Z5011⟩,⟨⟨(R u7 Z707 7),Z6014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,(R (R (R Z7835 u52 52) u104 104) u116 116),Z1925,Z1925⟩,Z3428,(R Z5182 u84 84)⟩,⟨⟨Z940,Z6418,Z940,Z940⟩,Z2244,Z3854,(R (R Z5327 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z6454 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2269,Z3862⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5418 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1373,(R Z6869 u104 104),Z1373,Z1373⟩,(R Z2663 u116 116),(R Z4594 u48 48)⟩,⟨⟨(R u76 Z477 76),(R Z5649 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1746,(R (R (R Z7451 u28 28) u52 52) u116 116),Z1746,Z1746⟩,(R u121 Z3056 121),(R (R Z5038 u48 48) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6038,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1955,Z3470,(R Z5191 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5350 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1081 30),(R (R Z6594 u52 52) u116 116),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2289,Z4114⟩,⟨⟨(R u7 Z304 7),(R Z5520 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z7007 u52 52) u116 116),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2873 u87 87) u117 117),Z4924⟩,⟨⟨(R u76 Z574 76),(R Z5769 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1773,(R (R Z7586 u52 52) u116 116),Z1773,Z1773⟩,(R u126 Z3205 126),(R Z5068 u84 84)⟩,⟨⟨(R u76 Z785 76),Z6122,(R u76 Z785 76),(R u76 Z785 76)⟩,(R u71 Z2019 71),Z3572,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5369 u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z6694 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z4285 u48 48) u90 90)⟩,⟨⟨(R u7 Z336 7),(R (R Z5567 u48 48) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1586,Z7154,Z1586,Z1586⟩,(R u57 Z2941 57),(R Z4947 u90 90)⟩,⟨⟨(R u76 Z592 76),(R Z5853 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1819,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1819,Z1819⟩,Z3335,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),Z6218,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 (R u109 Z2128 109) 121),Z3696,Z5258⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5400 u48 48) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1250 57),(R Z6813 u104 104),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4393 u48 48) u93 93)⟩,⟨⟨(R u1 Z398 1),Z5598,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,(R Z7262 u111 111),Z1659,Z1659⟩,(R u126 (R u121 Z2996 121) 126),(R Z4976 u93 93)⟩,⟨⟨Z657,Z5966,Z657,Z657⟩,⟨Z1859,(R Z7798 u104 104),Z1859,Z1859⟩,Z3384,(R Z5145 u84 84)⟩,⟨⟨Z897,Z6334,Z897,Z897⟩,Z2198,Z3789,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5337 u90 90) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R Z6514 u104 104),Z982,Z982⟩,Z2276,Z3868⟩,⟨⟨Z247,(R Z5466 u48 48),Z247,Z247⟩,⟨Z1388,(R (R Z6879 u52 52) u116 116),Z1388,Z1388⟩,(R (R Z2740 u54 54) u61 61),(R Z4654 u48 48)⟩,⟨⟨(R Z514 u12 12),(R Z5691 u48 48),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1755,(R (R (R Z7481 u52 52) u104 104) u116 116),Z1755,Z1755⟩,(R u121 Z3060 121),Z5048⟩,⟨⟨(R u7 Z725 7),Z6058,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1974 u104 104) u118 118),Z3495,(R Z5196 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5354 u90 90),Z35,Z35⟩,⟨Z1105,(R Z6618 u111 111),Z1105,Z1105⟩,(R u126 (R u109 Z2377 109) 126),(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R u7 Z317 7),(R Z5526 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z7025 u52 52) u116 116),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2878,(R Z4930 u48 48)⟩,⟨⟨(R u76 Z579 76),(R Z5779 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1793,(R (R Z7616 u52 52) u116 116),Z1793,Z1793⟩,(R (R Z3233 u61 61) u64 64),(R Z5072 u84 84)⟩,⟨⟨(R u76 Z795 76),Z6142,(R u76 Z795 76),(R u76 Z795 76)⟩,Z2053,Z3642,(R (R Z5228 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5375 u48 48) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z6726 u104 104),Z1182,Z1182⟩,(R (R Z2506 u104 104) u128 128),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z340 7),(R (R Z5571 u48 48) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R (R Z7165 u52 52) u104 104) u116 116),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,(R u121 Z2949 121),(R Z4951 u90 90)⟩,⟨⟨(R u76 Z596 76),(R Z5859 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1825,(R (R (R Z7752 u28 28) u52 52) u116 116),Z1825,Z1825⟩,Z3352,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6254 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2159 u46 46) u58 58),Z3716,Z5271⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5405 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u30 Z1305 30),(R (R Z6843 u28 28) u104 104),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2612 u116 116) u118 118),(R Z4399 u93 93)⟩,⟨⟨(R u65 Z424 65),(R Z5604 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1689 65),(R (R Z7281 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3020 57),Z4981⟩,⟨⟨Z683,Z5982,Z683,Z683⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z7810 u52 52) u104 104) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3412,(R Z5154 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6370,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2236 u111 111),Z3806,(R Z5316 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5341 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z6538 u28 28),Z1044,Z1044⟩,(R u76 Z2281 76),Z3883⟩,⟨⟨Z271,(R Z5510 u93 93),Z271,Z271⟩,⟨Z1393,(R (R Z6930 u52 52) u116 116),Z1393,Z1393⟩,Z2826,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u76 Z520 76),(R Z5743 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1760,(R Z7502 u28 28),Z1760,Z1760⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u71 Z742 71),Z6086,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1981 7),Z3505,(R (R Z5201 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5360 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z6646 u52 52) u116 116),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u126 Z2386 126),(R Z4240 u117 117)⟩,⟨⟨(R u71 Z322 71),(R (R Z5535 u48 48) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z7051 u52 52) u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u76 Z583 76),(R Z5785 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1805,(R (R (R Z7650 u28 28) u52 52) u116 116),Z1805,Z1805⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z799,(R (R Z6162 u52 52) u116 116),Z799,Z799⟩,(R u121 Z2112 121),Z3651,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5381 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,(R (R Z6746 u52 52) u116 116),Z1223,Z1223⟩,(R u121 Z2535 121),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z361 71),(R (R Z5582 u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1637,Z7179,Z1637,Z1637⟩,(R u121 Z2955 121),(R Z4966 u93 93)⟩,⟨⟨(R Z621 u45 45),Z5866,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1833,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z1833,Z1833⟩,Z3359,(R Z5118 u84 84)⟩,⟨⟨(R u65 Z853 65),Z6294,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2177,Z3757,(R Z5296 u48 48)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5409 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1358,Z6856,Z1358,Z1358⟩,Z2652,(R Z4419 u93 93)⟩,⟨⟨Z436,(R Z5610 u48 48),Z436,Z436⟩,⟨Z1712,(R (R Z7305 u52 52) u116 116),Z1712,Z1712⟩,(R u57 Z3030 57),Z4990⟩,⟨⟨(R Z703 u94 94),Z5998,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u109 Z1908 109),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3424,(R (R Z5176 u48 48) u84 84)⟩,⟨⟨Z926,(R Z6390 u111 111),Z926,Z926⟩,(R Z2240 u111 111),Z3829,(R Z5322 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5346 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6554 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2285,(R Z4068 u93 93)⟩,⟨⟨Z292,(R Z5516 u93 93),Z292,Z292⟩,⟨(R u76 Z1439 76),(R (R Z6980 u52 52) u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2856,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u76 Z526 76),(R Z5749 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1764,Z7532,Z1764,Z1764⟩,(R (R Z3119 u116 116) u128 128),(R Z5062 u84 84)⟩,⟨⟨(R Z779 u12 12),Z6106,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1990 7),Z3545,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5364 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z6674 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2393 126),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u71 Z331 71),(R (R Z5547 u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1566,(R (R (R Z7135 u28 28) u52 52) u116 116),Z1566,Z1566⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4942 u90 90)⟩,⟨⟨(R u76 Z588 76),(R Z5841 u48 48),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1815,(R (R Z7703 u52 52) u116 116),Z1815,Z1815⟩,Z3321,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z804,(R Z6194 u28 28),Z804,Z804⟩,(R u121 (R u109 Z2121 109) 121),Z3672,Z5247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5387 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6786,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R u121 Z2548 121),(R Z4371 u93 93)⟩,⟨⟨(R u71 Z368 71),Z5588,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1653 u94 94),(R (R Z7236 u52 52) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2962 121),(R Z4970 u93 93)⟩,⟨⟨(R Z646 u93 93),Z5872,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1843 u52 52),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3376,(R Z5132 u84 84)⟩,⟨⟨Z877,Z6314,Z877,Z877⟩,Z2186,Z3778,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5414 u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),(R Z6864 u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2659,Z4548⟩,⟨⟨(R Z461 u12 12),Z5619,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1726,(R (R Z7381 u52 52) u116 116),Z1726,Z1726⟩,(R u121 Z3046 121),(R Z5014 u48 48)⟩,⟨⟨(R u7 Z710 7),(R Z6018 u111 111),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,(R (R Z7838 u52 52) u116 116),Z1928,Z1928⟩,Z3430,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨Z958,(R Z6430 u104 104),Z958,Z958⟩,Z2245,Z3858,(R (R Z5328 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5334 u90 90) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z6478,Z971,Z971⟩,(R u76 Z2272 76),Z3863⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5419 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R (R Z6872 u52 52) u116 116),Z1375,Z1375⟩,(R Z2664 u116 116),(R Z4596 u48 48)⟩,⟨⟨(R u76 Z479 76),(R Z5665 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1750,(R (R Z7466 u52 52) u116 116),Z1750,Z1750⟩,(R u121 Z3057 121),(R Z5040 u48 48)⟩,⟨⟨(R u7 Z720 7),Z6042,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1957,Z3471,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5351 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z6602,Z1082,Z1082⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z4145 u84 84)⟩,⟨⟨(R u7 Z305 7),(R Z5521 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z7014 u52 52) u116 116),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R Z2874 u87 87) u117 117),Z4925⟩,⟨⟨(R u76 Z575 76),(R (R Z5770 u48 48) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1787,(R (R Z7594 u28 28) u111 111),Z1787,Z1787⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z788,(R Z6130 u28 28),Z788,Z788⟩,(R u71 Z2022 71),Z3579,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5370 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z6702 u52 52) u111 111) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2503 u111 111) u128 128),(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1589,(R (R Z7156 u52 52) u116 116),Z1589,Z1589⟩,(R u57 Z2945 57),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u76 Z593 76),Z5854,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1820,(R (R Z7749 u28 28) u104 104),Z1820,Z1820⟩,Z3337,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z6226 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2136,Z3708,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5401 u48 48) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1251 57),(R (R Z6816 u52 52) u116 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2607 u116 116) u118 118),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R u65 Z418 65),Z5599,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R (R Z7270 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4977 u93 93)⟩,⟨⟨Z663,Z5970,Z663,Z663⟩,⟨(R (R Z1865 u104 104) u116 116),Z7799,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3385,(R (R Z5150 u48 48) u84 84)⟩,⟨⟨Z909,(R Z6338 u111 111),Z909,Z909⟩,Z2207,Z3792,(R (R Z5313 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5338 u90 90) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z6518,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u76 Z2277 76),Z3875⟩,⟨⟨Z268,Z5476,Z268,Z268⟩,⟨Z1390,(R (R (R Z6881 u52 52) u111 111) u116 116),Z1390,Z1390⟩,(R (R Z2741 u54 54) u61 61),(R Z4666 u48 48)⟩,⟨⟨(R Z515 u12 12),(R Z5692 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1757,(R (R Z7484 u52 52) u116 116),Z1757,Z1757⟩,Z3071,Z5050⟩,⟨⟨(R u71 Z733 71),(R Z6062 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1975 u118 118),Z3498,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5356 u48 48) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z6622 u52 52) u116 116),Z1108,Z1108⟩,(R u126 (R u109 Z2380 109) 126),(R Z4192 u90 90)⟩,⟨⟨(R u71 Z318 71),(R (R Z5528 u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2888,Z4931⟩,⟨⟨(R u76 Z580 76),Z5780,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1796,(R (R Z7632 u52 52) u116 116),Z1796,Z1796⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u76 Z796 76),Z6146,(R u76 Z796 76),(R u76 Z796 76)⟩,(R Z2055 u48 48),Z3644,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5376 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z6741,Z1200,Z1200⟩,(R u57 Z2509 57),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u7 Z341 7),(R (R Z5573 u93 93) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1604 u87 87),(R (R Z7168 u52 52) u116 116),(R Z1604 u87 87),(R Z1604 u87 87)⟩,(R u121 Z2951 121),(R Z4952 u93 93)⟩,⟨⟨(R u76 Z597 76),Z5861,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1827,(R (R (R Z7757 u28 28) u52 52) u116 116),Z1827,Z1827⟩,Z3353,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6274 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2161 u46 46) u58 58),Z3732,Z5276⟩⟩,⟨⟨⟨Z164,(R Z5406 u90 90),Z164,Z164⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6844 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2613,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u65 Z428 65),Z5605,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3021 57),(R Z4984 u48 48)⟩,⟨⟨(R Z699 u94 94),Z5986,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,(R (R Z7813 u52 52) u116 116),Z1871,Z1871⟩,Z3415,(R (R Z5158 u48 48) u84 84)⟩,⟨⟨(R Z915 u90 90),Z6374,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2237 u111 111),Z3823,(R Z5318 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5342 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z6542 u28 28),Z1046,Z1046⟩,Z2282,Z3884⟩,⟨⟨Z287,(R Z5511 u93 93),Z287,Z287⟩,⟨(R u76 Z1426 76),(R (R Z6944 u52 52) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2827,(R Z4908 u84 84)⟩,⟨⟨(R u76 Z522 76),Z5744,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1761,(R (R Z7510 u52 52) u116 116),Z1761,Z1761⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5058 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z6090 u111 111),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1984 7),Z3509,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5361 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6654 u104 104),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u126 Z2388 126),Z4252⟩,⟨⟨(R u71 Z324 71),(R (R Z5538 u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z7066 u52 52) u116 116),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z4939 u90 90)⟩,⟨⟨(R u76 Z584 76),Z5787,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1808,(R Z7668 u104 104),Z1808,Z1808⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z800,Z6174,Z800,Z800⟩,(R u121 (R u109 Z2115 109) 121),Z3656,(R Z5234 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z5383 u48 48) u90 90),Z88,Z88⟩,⟨Z1224,Z6757,Z1224,Z1224⟩,(R u121 Z2541 121),(R Z4315 u93 93)⟩,⟨⟨(R u71 Z363 71),(R Z5584 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1638,(R Z7185 u111 111),Z1638,Z1638⟩,(R u121 Z2956 121),(R Z4967 u93 93)⟩,⟨⟨Z626,Z5868,Z626,Z626⟩,⟨Z1836,(R (R Z7763 u28 28) u111 111),Z1836,Z1836⟩,Z3372,(R Z5121 u84 84)⟩,⟨⟨Z859,Z6298,Z859,Z859⟩,Z2180,Z3763,(R Z5297 u48 48)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5411 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1362 u28 28),(R Z6858 u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2655,Z4434⟩,⟨⟨Z440,Z5611,Z440,Z440⟩,⟨Z1720,(R (R (R Z7360 u28 28) u52 52) u116 116),Z1720,Z1720⟩,(R u57 Z3031 57),Z4992⟩,⟨⟨(R Z704 u94 94),Z6002,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1920 u117 117),(R (R Z7828 u52 52) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3425,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨Z928,(R (R Z6394 u52 52) u116 116),Z928,Z928⟩,(R Z2241 u111 111),Z3830,(R (R Z5323 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5347 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z6558 u28 28) u111 111),Z1076,Z1076⟩,(R u76 Z2286 76),Z4082⟩,⟨⟨Z293,(R (R Z5517 u93 93) u117 117),Z293,Z293⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6987 u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2857,(R Z4920 u84 84)⟩,⟨⟨(R u76 Z529 76),Z5751,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1765,(R Z7547 u104 104),Z1765,Z1765⟩,(R Z3120 u128 128),(R Z5063 u84 84)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6110,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R u7 Z1995 7),Z3550,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5366 u48 48) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R Z6678 u104 104) u111 111),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2394 126),(R Z4263 u90 90)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5550 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1571,(R (R Z7143 u52 52) u116 116),Z1571,Z1571⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z4943 u90 90)⟩,⟨⟨(R u76 Z589 76),(R Z5846 u48 48),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1816,(R (R Z7716 u52 52) u116 116),Z1816,Z1816⟩,Z3323,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z808,Z6202,Z808,Z808⟩,(R u121 Z2123 121),Z3689,Z5248⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5397 u48 48) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z6788 u104 104),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,Z2560,(R Z4372 u93 93)⟩,⟨⟨Z387,Z5589,Z387,Z387⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z7246 u52 52) u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2963 121),(R (R Z4972 u48 48) u93 93)⟩,⟨⟨Z652,Z5954,Z652,Z652⟩,⟨Z1846,(R Z7777 u104 104),Z1846,Z1846⟩,Z3378,(R Z5138 u84 84)⟩,⟨⟨Z879,Z6318,Z879,Z879⟩,Z2188,Z3780,Z5304⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5415 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1366 u28 28),Z6865,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2660 u116 116),Z4554⟩,⟨⟨(R Z462 u12 12),(R Z5632 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1729,(R (R Z7393 u52 52) u116 116),Z1729,Z1729⟩,(R u121 Z3047 121),(R Z5022 u48 48)⟩,⟨⟨(R u7 Z713 7),(R (R Z6022 u52 52) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R (R (R Z7844 u52 52) u104 104) u116 116),Z1931,Z1931⟩,Z3441,(R Z5184 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6434,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2250,Z3859,(R (R Z5329 u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17711 ok17711)
