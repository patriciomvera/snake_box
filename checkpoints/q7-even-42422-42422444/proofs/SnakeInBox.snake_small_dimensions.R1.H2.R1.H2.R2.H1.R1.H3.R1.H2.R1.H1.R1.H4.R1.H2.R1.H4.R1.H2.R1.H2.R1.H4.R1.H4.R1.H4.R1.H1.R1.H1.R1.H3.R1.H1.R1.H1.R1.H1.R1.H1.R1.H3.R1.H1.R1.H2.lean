import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144008872681259052) (lf 7674755369545411149892) (lf 57349)) (node (lf 11476967587) (lf 8633995055385167888428) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 9371927890719907987540) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621357445551784008) (lf 720657311219318804) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1188989885118226438) (lf 102265050841116) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129205167055019) (lf 8265123228703135580212) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432133) (lf 7010393326728413020168) (lf 14027432133) (lf 14027432133)) (node (lf 7986798679) (lf 118757323030550) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1053965465221333046) (lf 3691421747) (lf 3691421747)) (node (lf 5704925204) (lf 7305703361494888349704) (lf 5704925204) (lf 5704925204)) (node (lf 3244321) (lf 118757994070048) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 131957099724906) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 8634112159970596012096) (lf 1581121) (lf 1581121)) (node (lf 53332622835744) (lf 7305604284502109274124) (lf 53332622835744) (lf 53332622835744)) (node (lf 1105931) (lf 999900284157935664) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1335429) (lf 116557561364534) (lf 118760544256070) (lf 1335429)) (node (lf 125905692565667) (lf 9371927868729675431980) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 1053962166686400598) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574827) (lf 999900282278887444) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 954865381221548086) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 666607518621007880) (lf 14027448523) (lf 14027448523)) (node (lf 69826907979838) (lf 999900282681540634) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (node (lf 101167217918116) (lf 7527172404258653405242) (lf 101167217918116) (lf 101167217918116)) (node (lf 15101272265) (lf 855758703373565960) (lf 15101272265) (lf 15101272265)) (node (lf 3260715) (lf 7674737337554715590692) (lf 3260715) (lf 3260715))) (node (node (lf 10537312397) (lf 954848888547098652) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 1144024264971305032) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 7010528436916257636364) (lf 6778806339) (lf 6778806339)) (node (lf 13422911560) (lf 999906881764573252) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 2483101701) (lf 918844284475113544) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 8486340042399976734772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 972891882211803272) (lf 8486511200076538052698) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1974385) (lf 8191291198819703324692) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 12080300084) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1144024264971190326) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 7231817306008113594376) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 7674593220167616217120) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 119860995244116) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 9371981919621785370682) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794253) (lf 909801898499457032) (lf 1794253) (lf 1794253)) (node (lf 3260743) (lf 101166210678822) (lf 3260743) (lf 3260743))) (node (node (lf 14966595743) (lf 9371900838335818137628) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 8634031101774372962380) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531914428452) (lf 7674701295563557027852) (lf 55531914428452) (lf 55531914428452)) (node (lf 15033524320) (lf 14497022056) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 13221666949) (lf 1026943869671735392) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 8265060178308352278580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058123378647646346) (lf 8634112179761805312100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 909828289865531414) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 15301640246) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 1144030862041055286) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855446076609906966672) (lf 7305649318299359805448) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326223) (lf 8191210140623480274976) (lf 3326223) (lf 3326223))) (node (node (lf 10604437638) (lf 126458467762266) (lf 10604437638) (lf 10604437638)) (node (lf 34638576148527) (lf 1008911876090413120) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 7010429357724455305228) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244383) (lf 7010555475006696325162) (lf 3244383) (lf 3244383))) (node (node (lf 106113677910173) (lf 837764092583657516) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 9371972922318135263308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 6272586620770541846548) (lf 127008828350631) (lf 127008828350631)) (node (lf 981870486713761803) (lf 8191264200311683235902) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 548869) (lf 918833289358835764) (lf 936856481612562500) (lf 548869)) (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 8486529211176512684116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810634) (lf 8412724202890844700724) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 8190984947447971807240) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023655) (lf 7010483408616565243930) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 12885606464) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 1080989262411497526) (lf 12550840499) (lf 12550840499)) (node (lf 14564368581) (lf 882806691161735176) (lf 14564368581) (lf 14564368581)) (node (lf 3195173) (lf 828753601907441700) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 7527046286976412385308) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362469408) (lf 9372026958916594040896) (lf 4362469408) (lf 4362469408)) (node (lf 15101321425) (lf 7231844329804901122060) (lf 15101321425) (lf 15101321425)) (node (lf 10470121500) (lf 972886382974910512) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1335431) (lf 125353654517814) (lf 999910174930747466) (lf 1335431)) (node (lf 15369347237) (lf 8486529189186280128556) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 1035951066443415638) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 7453367392674450538516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552868493) (lf 11543429164) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1026922976333217846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 17114775742) (lf 7305793443383040573466) (lf 17114775742) (lf 17114775742))) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8412634134196832010298) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 972885280778911752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 8412580074508629049372) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9371927884122838220872) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 828759097855049740) (lf 15369789635) (lf 15369789635)) (node (lf 14228185172) (lf 936857586492899398) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 4630618117) (lf 1035940073810214988) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 8486367063997741006900) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 8855473103149164445786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 999880488116797460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1008918473160097846) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 8191047997842755108872) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 810733704834072708) (lf 128657088397396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104466155454618) (lf 7822338327135587500096) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843357) (lf 999917873659625480) (lf 1843357) (lf 1843357)) (node (lf 3195211) (lf 855775195645329446) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 8855446047466539712540) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1008918473160179788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369781412) (lf 882782499758440460) (lf 15369781412) (lf 15369781412)) (node (lf 15436177510) (lf 7305793463174249873470) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 188423) (lf 1053967666459263076) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 9371864822732938641460) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921869) (lf 9372026978707803340900) (lf 44535388921869) (lf 44535388921869)) (node (lf 64877763379250) (lf 972881983183503382) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731789) (lf 17046683702) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 126450683002934) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 6494001586253917896712) (lf 5839167571) (lf 5839167571)) (node (lf 3211543) (lf 882793494874718240) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 125359358771296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 8265123235300205346880) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658223678075989245982) (lf 7674512144379207122956) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178857) (lf 855785095679164458) (lf 3178857) (lf 3178857))) (node (node (lf 864779649745649808) (lf 1144008871808253996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 9371999943915899535436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008761233574) (lf 7305604288900155785236) (lf 127008761233574) (lf 127008761233574)) (node (lf 1144000076588236828) (lf 936853183077679166) (lf 1144000076588236828) (lf 1144000076588236828))))) (node (node (node (node (lf 548875) (lf 1008905281906409524) (lf 972888583474593862) (lf 548875)) (node (lf 29140078338083) (lf 9371900847131911159852) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 8855473099850629562452) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830449360938) (lf 765693307493105684) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 614411) (lf 125354795368476) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8634103146174271488052) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 6124985639985762959368) (lf 6376005711) (lf 6376005711)) (node (lf 2015416) (lf 972865490777276442) (lf 2015416) (lf 2015416))) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1144042956669141046) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 101164197412872) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211559) (lf 765702103586127908) (lf 3211559) (lf 3211559))) (node (node (lf 15944663597068) (lf 8855211860285916020764) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115288670369) (lf 8855355999663247949896) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272273) (lf 8191075021639542636556) (lf 15101272273) (lf 15101272273)) (node (lf 1105974) (lf 909831590682116158) (lf 1105974) (lf 1105974)))) (node (node (node (lf 1597579) (lf 139647305891894) (lf 999913473465630800) (lf 1597579)) (node (lf 125905692565637) (lf 9371999926323713490988) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 1053967664244621398) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438291535) (lf 7453376399873705295892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7526974222789667537028) (lf 128654404042796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 105558888153142) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 8191029983444245594120) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 891797395594592282) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 119860458373196) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 8855392020763685584954) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 7453376393276635529224) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 8265060165114212745244) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9371972920119112007752) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 792710507210866700) (lf 15504007331) (lf 15504007331)) (node (lf 1106006) (lf 108864000081990) (lf 1106006) (lf 1106006)))) (node (node (node (lf 9463472261) (lf 128652189450326) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 7527172400960118521908) (lf 11208532105) (lf 11208532105)) (node (lf 129207314784459) (lf 9372026973210245202010) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129386946608) (lf 8191048005539336503318) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1302667) (lf 12482723894) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1144026463994478646) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 7305631303900850290696) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 855785095008075808) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 15033172054) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 8633995066380284166208) (lf 1564735) (lf 1564735)) (node (lf 1008926177527169180) (lf 5534689831825006821388) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3342667) (lf 7674737338654227218470) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293663) (lf 9371972895929856196636) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182403) (lf 1144026463994560588) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8191246158425383026700) (lf 1892455) (lf 1892455)) (node (lf 17046757502) (lf 882809987951788094) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 1237127) (lf 1080990363735162982) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633099788) (lf 5460866824533992112136) (lf 43985633099788) (lf 43985633099788)) (node (lf 1859795) (lf 882787997316579350) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 116560715481146) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 1008926169741606966) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 7453232278088559411208) (lf 5839151171) (lf 5839151171)) (node (lf 3326231) (lf 8191246169420499304480) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 139653010145376) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866543) (lf 9371927879724791709760) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008928926708908190) (lf 666609718046916620) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162479) (lf 7453340383171314171946) (lf 3162479) (lf 3162479))) (node (node (lf 1008911880453079184) (lf 8633941012189639344172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630151028807) (lf 1053958868151484500) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 6051252713483388846100) (lf 62129454243941) (lf 62129454243941)) (node (lf 864785695783780396) (lf 118760007385150) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263909990454) (lf 8191291226307494019142) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1053936877918928940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 9372026969911710318676) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772237994) (lf 855785094202769428) (lf 15772237994) (lf 15772237994))) (node (node (lf 1663115) (lf 139648446742556) (lf 1663115) (lf 1663115)) (node (lf 26391299309604) (lf 9371981916323250487348) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 7453151213295266594824) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 828755800259641370) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 112163608428616) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 8265006138411358617658) (lf 3557179412) (lf 3557179412)) (node (lf 531476438915366934) (lf 7453340364479616499720) (lf 531476438915366934) (lf 531476438915366934)) (node (lf 3326247) (lf 792723701350400036) (lf 3326247) (lf 3326247))) (node (node (lf 10537361557) (lf 8412526031313100505116) (lf 10537361557) (lf 10537361557)) (node (lf 106115221553312) (lf 8855392028460266979400) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976446263456) (lf 972867688861040652) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 12886007872) (lf 104465953570878) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 7158066364012550996100) (lf 1144016569262653498) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 1080962874132054068) (lf 56628540137507) (lf 56628540137507)) (node (lf 972891882211819716) (lf 1080992560946430038) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 110620845065368920025317422) (lf 891794097059708948) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 105565196386356) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1035933474257109046) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 6125012661583527231496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260675) (lf 7674584212968361459744) (lf 3260675) (lf 3260675))) (node (node (lf 10182836931262867980292) (lf 128656551526476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 9371954898024021098554) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 891787499989942280) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))) (node (node (lf 6375858207) (lf 9371864809538799108124) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 9372026963314640552008) (lf 42336097181763) (lf 42336097181763)) (node (lf 55531981545509) (lf 936849886958714892) (lf 55531981545509) (lf 55531981545509)) (node (lf 14630469643) (lf 118761215950928) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 10000375941) (lf 1035947770391609434) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 9371846808334429126708) (lf 12416589989) (lf 12416589989)) (node (lf 129207314768067) (lf 8855473106447699329120) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174940336) (lf 828753600967917590) (lf 16174940336) (lf 16174940336))) (node (node (lf 1433735) (lf 14227767350) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 1026937269984591926) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 720650714149552136) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211535) (lf 999900283084193824) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 16107044950) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 8412670166292385923136) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 6124985642184786214924) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260753) (lf 909818391173873702) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293649) (lf 7822230229749414133804) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571875973) (lf 9371927886321861476428) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365607) (lf 7674521155976508391444) (lf 61029808365607) (lf 61029808365607)) (node (lf 85771235541020) (lf 891817186803892286) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1188959098322862084) (lf 1144046256076603504) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 1008905279020646452) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432139) (lf 6051162634893771505672) (lf 14027432139) (lf 14027432139)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 1080983764853276726) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 7010528434717234380808) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 909815092638990368) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 139653278580836) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019871287689374) (lf 9371954901322555981888) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (node (lf 3342703) (lf 855777395071238186) (lf 3342703) (lf 3342703))) (node (node (lf 2885984291) (lf 918828887755554860) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 8412697198885266473044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621357445551800420) (lf 7231844334202947633172) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 1026915282369413164) (lf 7674737355146901635140) (lf 1026915282369413164) (lf 1026915282369413164)))))) (node (node (node (node (node (lf 90117) (lf 98965375074356) (lf 909834883848290372) (lf 90117)) (node (lf 12013838499) (lf 8855355984270085161004) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 8486511196778003169364) (lf 127007486173379) (lf 127007486173379)) (node (lf 1925227) (lf 720657311621971988) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 105563585773596) (lf 9731907717) (lf 9731907717)) (node (lf 129205167022243) (lf 8412697181293080428596) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 999881587628425238) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 109964048269376) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 1080987063388209206) (lf 3959857203) (lf 3959857203)) (node (lf 46734747664404) (lf 7453277314084833198088) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277089) (lf 999887085186564128) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 139653681234026) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 9371981922920320254016) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332622835744) (lf 693631315408535564) (lf 53332622835744) (lf 53332622835744)) (node (lf 10469212167) (lf 101166881767472) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 1597573) (lf 9328836662) (lf 999907975907491910) (lf 1597573)) (node (lf 125906229436579) (lf 8412724198492798189612) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 1080983764853276758) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856929871) (lf 101165002719252) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 109962706092076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 102260353220662) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 666607519023661064) (lf 14027448519) (lf 14027448519)) (node (lf 69826371108926) (lf 101165405372442) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 14161191059) (lf 125357748158536) (lf 14161191059) (lf 14161191059)) (node (lf 101167217918100) (lf 8043681238323460374586) (lf 101167217918100) (lf 101167217918100)) (node (lf 123159866671304) (lf 7305793433487435923464) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309867) (lf 8191246171619522560036) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 1026906483658768412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 8265123239698251857992) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7305676342096147333132) (lf 7181492323) (lf 7181492323)) (node (lf 13690830855) (lf 107764488405060) (lf 13690830855) (lf 13690830855)))) (node (node (node (lf 4630585349) (lf 1035937874518523976) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 9371783757939645825076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8634085152666482901082) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 936830093333495828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647215) (lf 119858847760436) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 954875276826345526) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 7305604282303086018568) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211529) (lf 747685506053357600) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276699) (lf 7822320312737077985344) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794205) (lf 972891877848776712) (lf 1794205) (lf 1794205)) (node (lf 3293511) (lf 101166210727974) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 8855392030659290234956) (lf 55531042086981) (lf 55531042086981)) (node (lf 57181383196708) (lf 8191210129628363997196) (lf 57181383196708) (lf 57181383196708)) (node (lf 15301927012) (lf 122058139566174) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 13221798021) (lf 1035951068926492768) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275492) (lf 8412634130898297126964) (lf 101166882275492) (lf 101166882275492)) (node (lf 8634058124478159274122) (lf 9371981942711529554020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 999900282413105174) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 15435874358) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 119852807929910) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906933904) (lf 7453223270889304653832) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195157) (lf 7305793446681575456800) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1026926274868330560) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 7231790286609372577804) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277151) (lf 7305703380186586021930) (lf 3277151) (lf 3277151))) (node (node (lf 106113677893777) (lf 864785690750533676) (lf 106113677893777) (lf 106113677893777)) (node (lf 7822338331541218279556) (lf 8634112166567665778764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 828747003763834900) (lf 135805189808295) (lf 135805189808295)) (node (lf 1008892084880637963) (lf 909831585313407038) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 548871) (lf 954862086377865268) (lf 999917877686157380) (lf 548871)) (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 8634103163766457532500) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 60480320979018) (lf 7674593213570546450452) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 106507) (lf 10469687324) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 8634085131775761973300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 5534689829625983565832) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 7231844337501482516506) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 119859653066816) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 1144039658134208566) (lf 12148170915) (lf 12148170915)) (node (lf 14564368533) (lf 891813890416492552) (lf 14564368533) (lf 14564368533)) (node (lf 3227941) (lf 7010528450110397169700) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 918844280918343752) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 7305631306099873546252) (lf 123710025179345) (lf 123710025179345)) (node (lf 11543863340) (lf 891809490222497840) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1597575) (lf 126453166161974) (lf 999910175333400650) (lf 1597575)) (node (lf 12148056197) (lf 8634103141776224976940) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013063) (lf 1080987063388209238) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574767) (lf 7674728321559367811092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 119858310889516) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634470540) (lf 1035930175722176566) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972615) (lf 7010438362724686807048) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 7674728324857902694426) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (node (lf 531458844581576742) (lf 8486421110491804434490) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083914) (lf 8191237149027105013768) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309873) (lf 7305676356389798494246) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 8486367050803601473564) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9371954905720602493000) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603)) (node (lf 14227767307) (lf 118760544862278) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 2483200005) (lf 1080976070084001868) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8633941016587685855284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 9371981937213971415130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789796432) (lf 81371243282452) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1302673) (lf 128654940913716) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1026932871938015286) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579145) (lf 693629116385280008) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326217) (lf 8191147090228696973344) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 131955623329876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155389082) (lf 918839882871832640) (lf 104466155389082) (lf 104466155389082)) (node (lf 1745101) (lf 118756383457288) (lf 1745101) (lf 1745101)) (node (lf 3244363) (lf 855775196047982630) (lf 3244363) (lf 3244363))) (node (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1026932871938097228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909249589412) (lf 7453376395475658784780) (lf 125909249589412) (lf 125909249589412)) (node (lf 15704612970) (lf 7674728344649111994430) (lf 15704612970) (lf 15704612970)))) (node (node (node (lf 319495) (lf 1080989264223535204) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 954862082821095476) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 9371999958209550696550) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 105565599039546) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 128649974693942) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 828753600028393480) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7453376406470775062560) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 126458870415456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 8412697187890150195264) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 972858892767887372) (lf 140202833862875) (lf 140202833862875)) (node (lf 3228009) (lf 999900283755282474) (lf 3228009) (lf 3228009))) (node (node (lf 1008894837821505680) (lf 7084387488397454164012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 981901273039814740) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 7674539170375017906196) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 810742500255236140) (lf 936853183480332350) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 286739) (lf 1035926879670681652) (lf 909835983359918150) (lf 286739)) (node (lf 55528894275619) (lf 981879282807259180) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259987013) (lf 9371981933915436531796) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 7453277320681902964756) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 126454307012636) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 16510550200) (lf 720660609754202138) (lf 16510550200) (lf 16510550200))) (node (node (lf 1543675923) (lf 128655746220096) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 7379562422871689527354) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641470487) (lf 101164197462024) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227943) (lf 7010555471708161441828) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 7527082315773431414812) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272048) (lf 9371864833728054919240) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101272225) (lf 720652913172807692) (lf 15101272225) (lf 15101272225)) (node (lf 1138742) (lf 936853188446388286) (lf 1138742) (lf 1138742)))) (node (node (node (lf 1335443) (lf 864793392365174842) (lf 122060287049822) (lf 1335443)) (node (lf 125906229436549) (lf 981883680853508148) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455598217) (lf 1144039658134208598) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291503) (lf 7674737328758622568468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7527046280383705464964) (lf 131952938975276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 981890277923356726) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 675614717875765256) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 936833391868379162) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 123158993305676) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515701) (lf 9371900854828492554298) (lf 1515701) (lf 1515701)) (node (lf 14967070923) (lf 7674737322161552801800) (lf 14967070923) (lf 14967070923)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8486421093999130017820) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8634112164368642523208) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 882806691430170636) (lf 15772442819) (lf 15772442819)) (node (lf 704523) (lf 936859785516154954) (lf 704523) (lf 704523)))) (node (node (node (lf 10000343173) (lf 139647305891926) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 8265042163909842763828) (lf 12416589991) (lf 12416589991)) (node (lf 120410416439491) (lf 8634103170363527299168) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974480) (lf 7305631311597431685142) (lf 1974480) (lf 1974480))) (node (node (lf 1433739) (lf 12885426230) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 116554004594742) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 7453205256490795139080) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260685) (lf 882806692772347936) (lf 3260685) (lf 3260685))) (node (node (lf 954862087519248516) (lf 15301640278) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244535) (lf 9371864829330008408128) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 972886382303821862) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732817) (lf 8855473069064303984668) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840344261) (lf 8265123241897275113548) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616135) (lf 891789699013197836) (lf 61029942616135) (lf 61029942616135)) (node (lf 17046790270) (lf 7674737351848366751806) (lf 17046790270) (lf 17046790270)))) (node (node (node (lf 1368199) (lf 1144040758518464614) (lf 1368199) (lf 1368199)) (node (lf 32438747488291) (lf 8634031088580233429044) (lf 32438747488291) (lf 32438747488291)) (node (lf 42336164282380) (lf 5534653800828964536328) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859763) (lf 7453376400973216923670) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 12482953274) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 1026940568519524406) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 8191102041038283653128) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 891800694129475616) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866527) (lf 8412724209487914467392) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479582) (lf 5903633720499123699724) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244399) (lf 972881984525680682) (lf 3244399) (lf 3244399))) (node (node (lf 1008911880453062800) (lf 8855301941074556616748) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 1080980466318360660) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 6125039689778361270292) (lf 57731273498697) (lf 57731273498697)) (node (lf 954857688331354156) (lf 999903577860980798) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1106053) (lf 105562444922934) (lf 936857581124190278) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1144008871808516140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1008926169741606998) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207784521898) (lf 882806691967041556) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (node (lf 24741830492172) (lf 9371999930721760002100) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989319) (lf 7674512142180183867400) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 7010528444612839030810) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570224147) (lf 116561655005256) (lf 5570224147) (lf 5570224147)) (node (lf 29140413874196) (lf 8412580091001303466042) (lf 29140413874196) (lf 29140413874196)) (node (lf 4353854987594686316566) (lf 7674701293364533772296) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3162411) (lf 999900283352629284) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 8486313007608072929308) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 738667311682322444) (lf 1859683) (lf 1859683)) (node (lf 12885426187) (lf 891820490707484740) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 1089541) (lf 1035933476740448320) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1144013269854765108) (lf 56628540203047) (lf 56628540203047)) (node (lf 936859236700815496) (lf 1144042956669141078) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110621361578709332567638062) (lf 7674755343157132083220) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385041) (lf 109963242962996) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 918844280247222326) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 6272586614173472079880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293443) (lf 738678306798600224) (lf 3293443) (lf 3293443))) (node (node (lf 10182981046450943836164) (lf 131955086458956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 891787500392595464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162439) (lf 936849888703545382) (lf 3162439) (lf 3162439))) (node (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 8043735291414593568844) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 101164465848332) (lf 57731139018789) (lf 57731139018789)) (node (lf 14630871130) (lf 999913478834339920) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 11074117765) (lf 1053962168901124186) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 7822338320538517733428) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 9371981940512506298464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16174940336) (lf 7305658333195195957270) (lf 16174940336) (lf 16174940336))) (node (node (lf 1695879) (lf 704566) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 1035944469373550646) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906966728) (lf 6125057697579801018376) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3244303) (lf 101165808025632) (lf 3244303) (lf 3244303))) (node (node (lf 86871553228934) (lf 17046683734) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 8634031095177303195712) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001951) (lf 6272559594774731063308) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293521) (lf 909818391576526886) (lf 3293521) (lf 3293521))) (node (node (lf 10625612834976808796176) (lf 8264952087519248678956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 8634085144969901506636) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 675621314945531924) (lf 61029808136231) (lf 61029808136231)) (node (lf 900805696709787676) (lf 891817187206545470) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 9740205138888510980100) (lf 94568469331996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 1026919677798563892) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 891795196571336726) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 126456320278586) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 1144034160575987766) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 7305676339897124077576) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326235) (lf 8191291205416773091360) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 128658296356966) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751483038) (lf 8486529200181396406336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332689952801) (lf 828747003226963980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 7674737340853250474026) (lf 3252619) (lf 3252619))) (node (node (lf 6644080675) (lf 8265060173910305767468) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 8486484175180238897236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 7305631310497920057364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1035922481624170540) (lf 972886384317087812) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 155653) (lf 864790093830291508) (lf 972891881875308612) (lf 155653)) (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 8634085149367948017748) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076801099) (lf 7453223277486374420500) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 8486484157588052852788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432077) (lf 7453115184498247565320) (lf 14027432077) (lf 14027432077)) (node (lf 7986667575) (lf 6272613645666841002010) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 112163071557696) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 1144037459110920246) (lf 3557187603) (lf 3557187603)) (node (lf 5704810516) (lf 7674638242969750470664) (lf 5704810516) (lf 5704810516)) (node (lf 3326241) (lf 999887085589217312) (lf 3326241) (lf 3326241))) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 8855491103254022799424) (lf 4362584112) (lf 4362584112)) (node (lf 6510215200) (lf 6272613637970259607564) (lf 6510215200) (lf 6510215200)) (node (lf 10470088732) (lf 7305766433879904206896) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1138823) (lf 119856096297014) (lf 999907976310145094) (lf 1138823)) (node (lf 12148121765) (lf 8855446056262632734764) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 1144034160575987798) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 7674701299961603538964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 112161729380396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 981886979388424246) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 5682272789415183171592) (lf 14966989007) (lf 14966989007)) (node (lf 140204310257855) (lf 7305766421785276301338) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (node (lf 99517749035156) (lf 9371846811632964010042) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 891802893152731172) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1035913683047727132) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8412697192288196706376) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 972870987395973132) (lf 15504023779) (lf 15504023779)) (node (lf 13691314252) (lf 107764488454212) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1409392645) (lf 1144024265575612488) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 8265006135112823734324) (lf 11745419427) (lf 11745419427)) (node (lf 58829979623499) (lf 8855446081551400173658) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 936830093736149012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723245044590002182) (lf 123157382692916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 112155958018102) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 7453178234893030866952) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227913) (lf 7305676353091263610912) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 125358553464916) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 8412616123096857378880) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843413) (lf 8191291192222633558024) (lf 1843413) (lf 1843413)) (node (lf 3342663) (lf 7305766428382346068006) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 1053928081825906716) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128261) (lf 9371900864724097204300) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909316706469) (lf 855760901994168332) (lf 125909316706469) (lf 125909316706469)) (node (lf 15436144742) (lf 122058139615326) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1105927) (lf 1080987065200279648) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 8486421107193269551156) (lf 96768164659336) (lf 96768164659336)) (node (lf 1679437) (lf 8855491123045232099428) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 101165136936982) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 15704342582) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 123151745466422) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609772716176) (lf 8191093033839028895752) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1053947873035206720) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424664121374) (lf 7305577262904345001996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3318163) (lf 972874287944171562) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 981879282806997036) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 8855473095452583051340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255434215622) (lf 7010456383720266088468) (lf 135255434215622) (lf 135255434215622)) (node (lf 1026906486276390940) (lf 972891881472655422) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 155659) (lf 98965375336500) (lf 118760409989188) (lf 155659)) (node (lf 15235113123) (lf 8634031084182186917932) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 9371972926716181774420) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320978986) (lf 6494019607249497178132) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 221195) (lf 119857237147676) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 9371954894725486215220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 5682263782215928414216) (lf 5436465227) (lf 5436465227)) (node (lf 16577667257) (lf 7305631313796454940698) (lf 16577667257) (lf 16577667257))) (node (node (lf 14027202705) (lf 123158187999296) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1053968763756265526) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 936849886690279432) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309861) (lf 7305676355290286866468) (lf 3309861) (lf 3309861))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 8043699260418551283784) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 7453205258689818394636) (lf 123710025179297) (lf 123710025179297)) (node (lf 12080701492) (lf 882809992917844030) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1204363) (lf 128652189450294) (lf 111058057232458) (lf 1204363)) (node (lf 15369412773) (lf 8855464070661142249516) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 1144037459110920278) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 972885281584218132) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 900825483422728246) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 7305586267904576503816) (lf 1712209) (lf 1712209)) (node (lf 17114579134) (lf 882790196339834906) (lf 17114579134) (lf 17114579134))) (node (node (lf 7748434236364146507923) (lf 116561923440716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 531458844581576726) (lf 8043735281518988918842) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154083866) (lf 882780300735184904) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326257) (lf 7453250308979743342630) (lf 3326257) (lf 3326257))) (node (node (lf 6375612447) (lf 8265042150715703230492) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8486529204579442917448) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 7305703363693911605260) (lf 15772475619) (lf 15772475619)) (node (lf 14228217940) (lf 999907981276201030) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 4630683653) (lf 119856096297046) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 8855301945472603127860) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385855918090) (lf 8855491117547673960538) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789796400) (lf 828747003898052630) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1035940071326974006) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 6493974564656153624584) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 792721502327144480) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 139652204838996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 102816283967642) (lf 8412634137495366893632) (lf 102816283967642) (lf 102816283967642)) (node (lf 1745053) (lf 999873891047030792) (lf 1745053) (lf 1745053)) (node (lf 3260747) (lf 7305793449980110340134) (lf 3260747) (lf 3260747))) (node (node (lf 14966841503) (lf 8634103132980131954716) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1035940071327055948) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909249589412) (lf 7674737324360576057356) (lf 125909249589412) (lf 125909249589412)) (node (lf 16107233392) (lf 8191237178713918963774) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 581639) (lf 1144039659006836836) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9372026979807314968678) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 855766399552307222) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 109963645616186) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 131948912230454) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 7010510420318724866056) (lf 5704933443) (lf 5704933443)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 128657893703776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 8486484164185122619456) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612319) (lf 8191020978444014092300) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309929) (lf 101166479114282) (lf 3309929) (lf 3309929))) (node (node (lf 1008911880453079196) (lf 9371783753541599313964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 1008922871206690900) (lf 1630279) (lf 1630279)) (node (lf 135255433986214) (lf 693635713455046676) (lf 135255433986214) (lf 135255433986214)) (node (lf 94567328563244) (lf 999917877283504190) (lf 94567328563244) (lf 94567328563244))))) (node (node (node (node (lf 548883) (lf 1053941278180196404) (lf 909835983762571334) (lf 548883)) (node (lf 29140078338053) (lf 1008900880974135340) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 8855491114249139077204) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772434634) (lf 7674638249566820237332) (lf 15772434634) (lf 15772434634))) (node (node (lf 1269899) (lf 128653330300956) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 9371972909123995729972) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7231790284410349322248) (lf 5302214727) (lf 5302214727)) (node (lf 16510550200) (lf 828753601236353050) (lf 16510550200) (lf 16510550200))) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 7822284280641524072506) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 7231979435594699227144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 7305703376888051138596) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 7822230220953321111580) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272032) (lf 8043735289215570313288) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101206689) (lf 7010501415318493364236) (lf 15101206689) (lf 15101206689)) (node (lf 12482723851) (lf 999903583229689918) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 1597587) (lf 981886982677020730) (lf 122053173510238) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1008905279020384308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 1053968763756265558) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332567834702) (lf 972886381095862292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7527046286980976582794) (lf 139649520484396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1008911876090232886) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 675614718278418440) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 999883786651680794) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 125358016593996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581241) (lf 1144016568389910586) (lf 1581241) (lf 1581241)) (node (lf 14698504347) (lf 972886380290555912) (lf 14698504347) (lf 14698504347)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 8633995046589074866204) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 9371981927318366765128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 891813890684928012) (lf 15772442787) (lf 15772442787)) (node (lf 1138774) (lf 999910180299456586) (lf 1138774) (lf 1138774)))) (node (node (node (lf 11074084997) (lf 1008926172627337306) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 8412616116499787612212) (lf 11879637129) (lf 11879637129)) (node (lf 129206509461699) (lf 9371972933313251541088) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974448) (lf 720658410730946582) (lf 1974448) (lf 1974448))) (node (node (lf 1695883) (lf 13422362678) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 981901273039798326) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 7674566185375712411656) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326221) (lf 891813892027105312) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 15435874390) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244527) (lf 8043735284817523802176) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 5903624713299868942348) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211601) (lf 8191246172719034187814) (lf 3211601) (lf 3211601))) (node (node (lf 53328528777233) (lf 9371981903129110954012) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377215173) (lf 8486484170782192386124) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 909804097522712588) (lf 61029942616103) (lf 61029942616103)) (node (lf 774704907143184412) (lf 972886383914434622) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1630343) (lf 1080992562758418538) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 9371900851529957670964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633050636) (lf 5682227753418909384712) (lf 43985633050636) (lf 43985633050636)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 119859250413626) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 1035947767908483126) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 747672312316477448) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 891800694532128800) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 128658162139236) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 8486511185782886891584) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144037465621381278) (lf 7305586270103599759372) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3285391) (lf 8191210146121038413866) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 9371810775139363586092) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1144030862041071700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 6272613642368306118676) (lf 62129454243913) (lf 62129454243913)) (node (lf 981879286095626284) (lf 999903578263633982) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1138821) (lf 109960223064118) (lf 999917877820375110) (lf 1138821)) (node (lf 12148056227) (lf 8265123224305089069100) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874309) (lf 1026940568519524438) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207784521898) (lf 891813891221798932) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 24740957921293) (lf 11543167020) (lf 24740957921293) (lf 24740957921293)) (node (lf 26391299260428) (lf 9372026952319524274228) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731143) (lf 972858892499451912) (lf 7449731143) (lf 7449731143)) (node (lf 69826908110942) (lf 882806692369694746) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10134659219) (lf 13422477384) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8486367067296275890234) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 8191210127429340741640) (lf 15101272277) (lf 15101272277)) (node (lf 3195179) (lf 101166076461092) (lf 3195179) (lf 3195179))) (node (node (lf 10805813397) (lf 8633886960198017777692) (lf 10805813397) (lf 10805813397)) (node (lf 4765294659) (lf 981894675970048072) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (node (lf 12886040640) (lf 909834889216999492) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 872488965) (lf 1053947875249963072) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 7379535397975390371892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 1144046255204073558) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110621361578709332299202606) (lf 909808495569223700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 112162266251316) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 954873077803057206) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 6493947543058389352456) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 139651667968076) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088820293674) (lf 8855464078357723643962) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843419) (lf 7674755336560062316552) (lf 1843419) (lf 1843419)) (node (lf 3211591) (lf 118759605190694) (lf 3211591) (lf 3211591))) (node (node (lf 10805829783) (lf 8486457122796149047324) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 57181383442500) (lf 7305766414088694906892) (lf 57181383442500) (lf 57181383442500)) (node (lf 15033491552) (lf 114361558171728) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 13221601413) (lf 1080983766665396314) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 918833285802065972) (lf 12416491657) (lf 12416491657)) (node (lf 8634004080183119200394) (lf 8855491120846208843872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 7453250300183650320406) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 14630469686) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1053958868151468086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 6272631650169745866760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260687) (lf 7305766425083811184672) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 123159932829786) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 9371900858127027437632) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 6493920523659648335884) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342673) (lf 999890383721447462) (lf 3342673) (lf 3342673))) (node (node (lf 10625756950164884652048) (lf 8486313016404165951532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 9371954907919625748556) (lf 125907840311429) (lf 125907840311429)) (node (lf 4353927054535982596166) (lf 5903651739295679725588) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 85767678558219) (lf 7674755366246876266558) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 9740205138888510980100) (lf 98966515908636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 1053941275965440052) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 909809595080851478) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 128655343566906) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1026943867054456886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 7453250292487068925960) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 936836690403262496) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 131956831289446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019871287591070) (lf 8634103152771341254720) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6510329936) (lf 7010456379322219577356) (lf 6510329936) (lf 6510329936)) (node (lf 3187075) (lf 891806192090267690) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 8634058127770183745620) (lf 113812943986883) (lf 113812943986883)) (node (lf 1621353597059760200) (lf 7453205263087864905748) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 1053936880133685292) (lf 8191246189211708604484) (lf 1053936880133685292) (lf 1053936880133685292)))))) (node (node (node (node (node (lf 286725) (lf 918833289090400308) (lf 8191291225207982391364) (lf 286725)) (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 9371954912317672259668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076801067) (lf 7674584206371291693076) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 900799099506311300) (lf 112160655638556) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 9371927873127721943092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 7674476113383164837896) (lf 13758931085) (lf 13758931085)) (node (lf 2089207) (lf 828750302701420570) (lf 2089207) (lf 2089207))) (node (node (lf 14026940553) (lf 116561118134336) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1035953265466703926) (lf 3959873587) (lf 3959873587)) (node (lf 14564368595) (lf 855785093397463048) (lf 14564368595) (lf 14564368595)) (node (lf 3178789) (lf 87968313049120) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236565) (lf 6641602571436743295004) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584096) (lf 9371999937318829768768) (lf 4362584096) (lf 4362584096)) (node (lf 15101321433) (lf 7010483400919983849484) (lf 15101321433) (lf 15101321433)) (node (lf 10469212171) (lf 7674737344151785357360) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1204359) (lf 123154631229494) (lf 936859780147445834) (lf 1204359)) (node (lf 11611185285) (lf 9371954890327439704108) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 1026943867054456918) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574823) (lf 7305793440084505690132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 116559775957036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 1008908577555300406) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893198023) (lf 6272568599774962565128) (lf 13893198023) (lf 13893198023)) (node (lf 17114775774) (lf 8191210137324945391642) (lf 17114775774) (lf 17114775774))) (node (node (lf 12013723795) (lf 128656283091016) (lf 12013723795) (lf 12013723795)) (node (lf 101167217803412) (lf 7822338323837052616762) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 999889284209819684) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 7822284264148849655836) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8855419050058031251528) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 765688909446594572) (lf 15772459235) (lf 15772459235)) (node (lf 13691347020) (lf 909835988728627270) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 2483134469) (lf 1026932874555457612) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 8412580087702768582708) (lf 15503515811) (lf 15503515811)) (node (lf 58829979639883) (lf 9371954915616207143002) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856716849) (lf 118757188763668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 125356405981236) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 981896874993221686) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 7674539163777948139528) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 126458065109076) (lf 117110136283269) (lf 117110136283269)) (node (lf 104466155454634) (lf 9371846814931498893376) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843405) (lf 936823496263729160) (lf 1843405) (lf 1843405)) (node (lf 3162443) (lf 8191210143922015158310) (lf 3162443) (lf 3162443))) (node (node (lf 14966579355) (lf 8412724189696705167388) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 981896874993303628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369781444) (lf 7305793435686459179020) (lf 15369781444) (lf 15369781444)) (node (lf 15435874315) (lf 12348932200) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 73735) (lf 1144037459983581280) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 8633995059783214399540) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 9371999957110039068772) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 101165136986134) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 16107044918) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 125351037157430) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 6272640657369000624136) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 8191237162221244547104) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 139652607492186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 1144019866924793920) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 7453151215494289850380) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342687) (lf 792726999885283370) (lf 3342687) (lf 3342687))) (node (node (lf 123708011454621) (lf 1008900880973873196) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 9371981929517390020684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135255434215590) (lf 7231817312605183361044) (lf 135255434215590) (lf 135255434215590)) (node (lf 1035913685531148316) (lf 8191291221909447508030) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 286731) (lf 981883684142137396) (lf 999906876395864132) (lf 286731)) (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8634112170965712289876) (lf 1646665) (lf 1646665)) (node (lf 60480320782378) (lf 7674611227969055965204) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 352267) (lf 123155772080156) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 5903624711100845686792) (lf 5436465223) (lf 5436465223)) (node (lf 2015448) (lf 7674566195271317061658) (lf 2015448) (lf 2015448))) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 1144040757645852726) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 999900281473581064) (lf 14295802005) (lf 14295802005)) (node (lf 3162407) (lf 972870989006585892) (lf 3162407) (lf 3162407))) (node (node (lf 17594132414476) (lf 8633850931400998748188) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691323553) (lf 8633995070778330677320) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 7674566187574735667212) (lf 123710025113761) (lf 123710025113761)) (node (lf 12080734260) (lf 891817192172601406) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1335435) (lf 131950724382774) (lf 118761215295568) (lf 1335435)) (node (lf 15369281669) (lf 9371981911925203976236) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 1035953265466703958) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833839) (lf 882786897804951572) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6346382602072256233604) (lf 125355869110316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 954868679756480566) (lf 96768634421388) (lf 96768634421388)) (node (lf 62128917192783) (lf 7453160220494521352200) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 13690912844) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 8412670162993851039802) (lf 12953526453) (lf 12953526453)) (node (lf 51683154018330) (lf 882780301137838088) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162431) (lf 765703203500408870) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 8486403079600620503068) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8855464086054305038408) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 972874285930905612) (lf 15504007363) (lf 15504007363)) (node (lf 704519) (lf 108864000032838) (lf 704519) (lf 704519)))) (node (node (node (lf 4630814725) (lf 123154631229526) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 9371810779537410097204) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 9371999951612480929882) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129789599792) (lf 7010456384819777716246) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695889) (lf 139650057355316) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1053954470104891446) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353741) (lf 7231844327605877866504) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195149) (lf 792721502729797664) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 14630469718) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 8486421113790339317824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1679517) (lf 74774173515784) (lf 1679517) (lf 1679517)) (node (lf 3293515) (lf 7453376409769309945894) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 8855464061865049227292) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1053954470104973388) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369535652) (lf 972886380558991372) (lf 15369535652) (lf 15369535652)) (node (lf 17046683655) (lf 882809987549134910) (lf 17046683655) (lf 17046683655)))) (node (node (node (lf 1122439) (lf 1053968765970890854) (lf 1122439) (lf 1122439)) (node (lf 25841543503907) (lf 8265096207105371308084) (lf 25841543503907) (lf 25841543503907)) (node (lf 43985633099844) (lf 9372026982006338224234) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 112162668904506) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 139646433148982) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 7305658325498614562824) (lf 6107619411) (lf 6107619411)) (node (lf 3293463) (lf 972886381901168672) (lf 3293463) (lf 3293463))) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117039) (lf 8634058116775067467840) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479630) (lf 666609717644263436) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3342697) (lf 7305766430581369323562) (lf 3342697) (lf 3342697))) (node (node (lf 8265006124671624773776) (lf 8486367059599694495788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47833655337027) (lf 1026937269984608340) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108012517094375590) (lf 693635713857699860) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 837764098019508268) (lf 118760007335998) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 548899) (lf 1080962875944468532) (lf 972891882009526342) (lf 548899)) (node (lf 55528894341157) (lf 1026915279752052780) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 9371999948313946046548) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772434602) (lf 792714905660030996) (lf 15772434602) (lf 15772434602))) (node (node (lf 1400971) (lf 131951865233436) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 1769656) (lf 7010510430214329516058) (lf 1769656) (lf 1769656))) (node (node (lf 5570207763) (lf 139650862661696) (lf 5570207763) (lf 5570207763)) (node (lf 3557179428) (lf 864793388808405050) (lf 3557179428) (lf 3557179428)) (node (lf 531476438915366982) (lf 7305766411889671651336) (lf 531476438915366982) (lf 531476438915366982)) (node (lf 3309863) (lf 972874287541518372) (lf 3309863) (lf 3309863))) (node (node (lf 10805813403) (lf 8043591149838238384156) (lf 10805813403) (lf 10805813403)) (node (lf 106115624206496) (lf 8486457146985404858440) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 7305649320498383061004) (lf 123709622460577) (lf 123709622460577)) (node (lf 12483387450) (lf 104465953521726) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1597603) (lf 1035930178205564986) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1035926877187260468) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 1144040757645852758) (lf 119311039013001) (lf 119311039013001)) (node (lf 110621361578709332567834670) (lf 8191246162823429537812) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7527046286980775231620) (lf 12080037940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1026926274868150326) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 5903651732698609958920) (lf 62128917192777) (lf 62128917192777)) (node (lf 3252619) (lf 7305649331493499338784) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122309) (lf 126457528238156) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 8412724206189379584058) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 8855355975473992138780) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9371999941716876279880) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 909828289194442764) (lf 1876069) (lf 1876069)) (node (lf 14630838362) (lf 111063023337546) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 13221568645) (lf 1026940571136852058) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 8486403092794760036404) (lf 12416508041) (lf 12416508041)) (node (lf 129207314800843) (lf 8634112177562782056544) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174940336) (lf 738672809240461334) (lf 16174940336) (lf 16174940336))) (node (node (lf 1302663) (lf 13690830902) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 1008922871206674486) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178546321) (lf 8191075019440519381000) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162383) (lf 936849888300892192) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 15704342614) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244511) (lf 8265096213702441074752) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701915) (lf 6051198665889813790732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244369) (lf 891803992664358950) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293661) (lf 7379508371979579588652) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 8634058123372137234508) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 999876090070286348) (lf 57731273252903) (lf 57731273252903)) (node (lf 810733704162213916) (lf 8191246185913173721150) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1122313) (lf 1144042957541720170) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 981883680853770292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 5903588682303826657288) (lf 114912724082885) (lf 114912724082885)) (node (lf 135255098540210) (lf 972886381230080022) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 1053962166686400566) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 6494019600652427411464) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7674755349754201849888) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 131956697071716) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019871287689390) (lf 8855446067257749012544) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144036915530023070) (lf 675616916899020812) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309935) (lf 855777394668585002) (lf 3309935) (lf 3309935))) (node (node (lf 2617548835) (lf 7527172396562072010796) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8265123246295321624660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 7010483405318030360596) (lf 62129454227529) (lf 62129454227529)) (node (lf 1008900883859898412) (lf 104460987465790) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1204357) (lf 112159514787894) (lf 118760544206918) (lf 1204357)) (node (lf 15369281699) (lf 8634058105779951190060) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1035947767908483158) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 936849887495585812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42333143932933) (lf 102266124582956) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292645) (lf 900822184887795766) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 8191020976244990836744) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110910) (lf 936849887898239002) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 10403094675) (lf 119860189937736) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8855301948771138011194) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368585) (lf 855758702970912776) (lf 14564368585) (lf 14564368585)) (node (lf 3244331) (lf 8191210142822503530532) (lf 3244331) (lf 3244331))) (node (node (lf 10805813389) (lf 9371756723147742019612) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 1008916274136924232) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7305658327697637818380) (lf 7181475939) (lf 7181475939)) (node (lf 13422878792) (lf 936856486981271620) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1409359877) (lf 1144019867797536832) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8043618184630142189620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972891882211819656) (lf 8412724223781565628506) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 110621361574202983892762670) (lf 972891878654083092) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385031) (lf 116560312827956) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 1026930672914726966) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 7010456377123196321800) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326211) (lf 7305658338692754096160) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 14227783764) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293658) (lf 9371972912422530613306) (lf 34088820293658) (lf 34088820293658)) (node (lf 1794261) (lf 8191264170624869285896) (lf 1794261) (lf 1794261)) (node (lf 3227975) (lf 999900283486847014) (lf 3227975) (lf 3227975))) (node (node (lf 12819112095) (lf 8634031075386093895708) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 8486457149184428113996) (lf 55530505183301) (lf 55530505183301)) (node (lf 57181383442468) (lf 7453340366678639755276) (lf 57181383442468) (lf 57181383442468)) (node (lf 15033171979) (lf 114361558220880) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 11074183301) (lf 1144034161448697946) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 8043699249423435006004) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478226456714) (lf 9372026976508780085344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 15033172022) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1080980466318344246) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855378520966094717072) (lf 6493992579054663139336) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293455) (lf 972881983854592032) (lf 3293455) (lf 3293455))) (node (node (lf 10134634630) (lf 125358956118106) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956063) (lf 981890277923536960) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 828743704692031500) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162463) (lf 999890384124100646) (lf 3162463) (lf 3162463))) (node (node (lf 10625756967207516225552) (lf 8633886968994110799916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 8634103159368411021388) (lf 125908377182341) (lf 125908377182341)) (node (lf 4353927054535982596134) (lf 6125012668180596998164) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 981870489734168604) (lf 972888582937722942) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 1188989884648439812) (lf 10469425180) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129205167038635) (lf 1144013269855027252) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980237) (lf 6493884492663606050824) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 118757322981398) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 131953878499386) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1035951066443415606) (lf 1466419) (lf 1466419)) (node (lf 5704925252) (lf 8191120055436793167880) (lf 5704925252) (lf 5704925252)) (node (lf 3211553) (lf 936836690805915680) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 139653412798566) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019321196232862) (lf 9371972915721065496640) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510329888) (lf 7231817308207136849932) (lf 6510329888) (lf 6510329888)) (node (lf 3219847) (lf 936849889374634032) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 8486421102795223040044) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 8855419056655101018196) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621357445551800392) (lf 7674566191972782178324) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 1080958477897957420) (lf 891820485338775620) (lf 1080958477897957420) (lf 1080958477897957420)))))))
set_option maxRecDepth 524288 in
private def p30008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6203cc0ef00ce01e285ec11900d242f28b2c1a722c945a6344909ca107025c8415085812e4212822c0752089116e04c845a816f024c05b40b3812602ca22ec09908b9118604c8460849701cc125428d812e0a32142c09705090a1e04b82868513025c144428b812e0a2a203c075080d021e03780868163024c05840af812602ba05ac09301690576038815c89eb025427a417f812a05fa0bec09502f9060604a8180881301d4204440b80ea102a8b3c6890d1d41961d59064a0af015c82b503d80e640f2888c6830cd101e68888078a2cb023408a818702cd458e2d98038a2c304740afc07102bd439e07890e682b701c40ad515f856e03d41c182dc82c301c40de8160a21b06c403583292219416e2c7905aa2bb019c03c515b838216340f551598cd6186a206c07508191cc63758730a2af158c2aa8b04a2ab16340e08574a2a741b42ba4e619e720ca473047518e661d42379c77d0de5440604580eb052e011c05147178032440438b5151822605528a7c03507d1056e0de815aa29b06f4071504980ae412236ec67f0cd114a62948668847f01ac11f40c58dba03128a5c10d2293128c071514789de410a8a2c10d22871294071514185d6038a89fc2cb06fd44f632384baa2770e0c0ed51398e761b0289bc6f50e7944861d09120a193432406247498efe1d2236bc097058e038a22fc09908bd01f603380c50dae1df4360807d000e42a217ac2f501c544d608481eaa1970314865815688c70264231513380e60b240715131883e12e2897c1b1011a44ba859c329216544be08c832921d544b63428668a2571b1438f512981e2125435b51278ea612ea370c6e101890d9e34d8366a24b031436b877d0d8201f2891c06702ad4486304844ea23f0d4c0ed49f58d8a1d5a35bc41b00ce1ada4f5c6d70189278e4f589f506c6278a854d0a9047d418602f9060a233019c88c511d8d8a1ca288dc0ef0103019c0405119808201e288bc067218144560338043084201ea889c38305c543462bd84bea167019c86887650e2e08f400980072165434603386c90dde4342864d0c9048142de00c80c5216e1aca391c7650e451cde3bd87368e8b1ccc3a246d98db2031285cc339018a42e40b35051818a12fc82886d6a22343bc0ed510f8d8a1b42886c11902a909d619c8274a21713bc2aa852ca213023c13a51078eba1ccc36a50e5812603fc15290e4a20b232c881c949026a2252880c7650d751b7e36f80c4a1ff0c0c18c50fd8cfa43ee2ac86a0a1f307141bf46bd81f61af287bc0710392056a87ac303062d1c6e3be871aa1e70e0417150f183fa176c12147138ef61c4a877c7010d8b1dec36250ed830e076a873c06b21cd43ae03480c521960562874c10b0b2e07c2393c0df06fd1c7638e872705bd439e01f80788d9f1dfc36750a5a14a0b7a872c05b015d4376047806b03fa437413b871121c71dfc38e50c9a1921c4a862c06b21b91cfe0d38189018a029436b877d0d991c3e075829705bd1af60498051015d1ac638787170d621af4360874321891b6e36d80c48d6f031436b86db0d621adc360873f218b431403e50e18ef61cfa86fc7170eca1d0a86ec1fd047d436e0e490d980e2058286bc3a10a2a0fea86ac0e3005a0572869c97d130a18b44c050d180f200140aa42e185c20312867c0a305ba1b3c393c77f0e4d433604c84a101c5431e86380c48dd71dec37550cb8dd643263bd86daa18f1b74834815485c31b7c170872b8d7a1caa862c00907ed1b9e3be86e6a18701a402080ef218301e4851c0c521461b0237cc7750df142fe168837ea15f42bc38750bd835e055285dc77d0e1d1bd63bf86f48e771df439d50b98dea42de3bf86d8a16b1bf40ee46ed8dda1dd438a50b382aa01e4858c6e7215f1df436046e38efe1b8a856c6bd0e2d42ae2cf860aa1531c5c06286bd0dbd429e16e90a5818a1c94851c77d0dad0de6066837e86ef19ec34f4183812a060a104c37901ba0dda103c207041219da850c687213f0cd4348509d8a3e1a3a84dc10b03dd42662748500a12f1a041f9851686f707341bd909581c215d2849c67f0d414246277852ca11f075c1c3508d895a194a845c6870d5142260858398a10f0d241a5830f050d42161678284a1070b3414350818cd6139628e868e89b7136c06784e4a0ff19fc1ae832aa0fb13a427f507b803e00d41f1507986920d3404b8201059e0a1a827c3ab209d41de04c84a70756118a83ac32f064141ce6a184171a6941c616f870f0efa1c92837c0cb019e15c2397c77d0e5d41b606780df03d5101603a8404a0d71d04834c7750dd9419e06a80db0071419603a84a70809418e343856ea0c30c7c0a4505f80ea1a3c344840ca0bb01bc0858437010d416e2529059838215c234ac6890d29415e081806f086a021a3afc77d0ebd07ce08e814a83db07cc06581eca0ab148434b505389721cec828c77d0ea5413e04c84a708b5413611685cea08f02641d290468ae7128c03a84250746101a2b7c57301be15ba825c06f094610b4203504980de041c2198086a08f11dc250845aa08b128c2168404844708cc1118038a0871114295460f888a183a26ac4450a61131626284d501c513d6095817e89e713cc27a8038a0830c1c1a9833ca07f3fd47eb85db1e8d40f610282cd049540ee2aa903989de14aa81bc2d90531) (ReplayFast.packedGroup 6 0x25c04a8d791d0a06346f04e8786c620fa6f1c85f06c6209227ac49509e9361e04c80970c3135f66be929b1bee062c6c34d7d9afa3a226bdc093012a3a1c6bd818d1bc54a862ab852ca53f0d4c1c3529d805a03440ae4de589d614026becde5031a35f294dc1870312358294cc05d01654a5e3168376a52b09c419e420b8416083433b52938cee08341a65291811e0acc36f528f821a1382946c11921954a2e04884970ee14a2616081b90db54a1e07580f518ed36fe233846d1b7d4a1607f82a101654a0e0e2834502f94a0608481bf01c549fe084927d8382038a93dc2c7053e49e61008284a4ef015404352758b3e1702939d26301c602541a64e1788d2119c6b14e1385b20e12706ce131c2e182470651efa3de0fd2938c10b01fa35a2937c291221149b6304871ca4d700f423480a4a4d3149c2245267835e04640b3526585960dd28e5c9f50975470e073803d2386163c26e8185239518ee304863aa4c7025c16780e2a4c3185c83b525f822604646a9525d8d661b0a865c069219544ae8959108a4b70a4c92cc1fd2211495e0fc8295221109de15981f9052209da92ac49d0ba60fda929c64705c549460e1924f824a05721f5c4a707d549360e28345059e0dd2925c345210949260508474a48f18341a8826d068d491607f80b2a48709c43108f78a48306741ca523f8bea0fcc80d520786a2481a91ec59d0b7d48ee1768398a4730cd434b4153844a0c820a6c153003e053291bc6210d3d48d61e985c6a4670b3c1be43eb8756101a1f0c3e100460faa918c3a507c548be347866b0b9148b6184834ca457198c27f522985f21952913c30106ba0cb2912c5a70c29488e1ea85c6a4430bfc18c521f8b5600e290ec5570a5d486e04680912405486617c839885eb16ac2d4803885cf0b9c17a5217826a064290ac27f0c2d484e2d385c8a42309fc1a3520fa11a11c2906c201050d482e1768392a4130234045818f83ae063a903c1cf072948162cf8610a40713ac2985201859e0d1487c51ff80d61d0c87090ad0db6003c11f4ea7812212643b84e6b8746109c2024e5180ba02c2727ce4f035e39aa727ce511c9e06dc7534e51836a06c40dc8e50a387042c8e14e6b836606c473551fd8d9e1cf227ac3a1083647c20f2c4ab037613d429b81e50ae147ee0e0810b228541ae03485150efe41ac0ac51f9831a028a8fbc04301e2108403d51f58b5a18528f9c043082a47c61fb91efa27201ea6c6d1ef19a6039c6c651ef81de03a464251ed80a202c28f5c12502b513d629b84f4a3d3190c2e98638a363028c8d881dc80f30e0c0d58078a3cf06d419481548e3b0a440fc871ca2c706fc0f845b58b6a458a8f2c5250ae144362528574875b0ebc1d68676a173023c15e90b8a15f42bc11f4f9186524434376823c9cc339847c851e3874e0f8a8f0c4a3080d477e2a6814ea3bb151c05851db8cd61a428ecc42f010d475e36091d589221dc28e9c58f03e1474601e841f08da01ec887d10f014942d637390b4a39f169c2e351cd87160dd28a6c0712299472e23280a4a39316742e051c7857e1b6a8e2c0e109b9470e2c781eea38307341ba51bf837e07a28dec36b01c5451616581cd228946ee0a5815302420c828dcc5ad0c3546de1ce83f4a36b057401a8404a367077405291b18d9e1bfa8d7c03d031201e28d6c2b50baa191431c51ab8956102a8d4c5a70c35469e37286d0a34b43bc0ee51a38946465a8d0c46d0149467e2518404a33b055c83486b8a333128c26e405980b246628cdc3030679466608081a1090a02c28cbc3a308090cfe183833ea0e30ad42ea864520e208fa8cac51502b1464e3b890b4a24f1dc48935191827a087401c518f839a15c28bbd177015d46361d1840ca3170cdc1ba51898d8a01ea8c3c54903d146162eb9183873a0fda8c0c4a3081945fe0708374a2fb134c32d517b8a9207c28bcc4cb0cb51c76159871d04ed45de2a780b2a2eb0d441c351738232069c36686d30de61c0c0b381db22e30cdc1c08374a2df1b14040516da25645728b5c6d122a31b148ae514b8a8e07ba1d3c3a9074e19da898c1b30ee11c7e18083168e170864385871ea25f042c26e5129896611ba891c4eb077a13fa86fd0df07ed433e04590cea15301ac85450c980d6432239fc0e90e7d448604891288d6301b435850c38352430a13ac08f04e9444e0799130a1a3124486850f1856e444a86ec0912241435e160912e93d701b4878477f892e435a3bec1a922a11dee03a914a8ef306a489147778576437203fc06700fd01ee033807a82cf02340b3423d80d608f2053c08b014d09de047827682d302340b4416d811a05b21fbc06d07ed028e04580a28897024422543f580da0fd21fdc06d07f50fe603683f882d702340b5424380d6090a120c06b04810566034815882af01a40ab415580d20552224c09108911136048844c814b022c0524775896a11ba227c091089d1ad63bd86b48ed71dec3b5470b8ef61c2a372c77b0dc91dc63be89ea8d5f1df4357476f8efa1dc23a3c77d0e8d1cce39987788edb1ccc3b747678e661d9a3aec7330eb91ce639987388ecb1d943bb47638eca1db2386c7650e191cd63ba87628e071dd438146b38efe1aca384c77f0e691afe3bf870880331afc00c46bb8d76006235cc6b900311ad635a80188d671acc00c46af8d5e)) (q (ReplayFast.packedGroup 6 0x1d40379325a0e6352a98ec02b0036143c2a383e2a6031e1418f858926014c3669a8d290826352a693c3751a2d0c7e3c28e37081e01d4037802b00360c7c693858b1a6e353420993251a553c8e28690349a4f0c7c71b806f1e46349c6a685870f09349e207806f0056006c20b8413264a349a791c31f1c6e103c03a806f0056006c6998f23083a4c946914f23863e01bc03a8d38863f1e1471b931d1e46147420a8421083e0edc03a831f0b16408a18fc07500e2009c00d930d203239d42c6814f02963bb418f818501de06a49918f209e4738dc3c2931d0b0e3c8a7fec4231ffd3c8e207802b00363c8c7fe8419264a401c2cb8ee69ffb01d4015801b1ffa4c9628693249e4701d40388027003603bc9948ffd1f5a39e428681a9029e052c18f818526463c8a994c40f08364ca4286900ea653403c993c02b00364c9681a83e2a647469488c4d099a22104c68453219ff6108480f4e47a02e108c80f4e3780ea01bc7238c971c6e38cc98fc4231c7138de72380751c6e38d4977c58b0f09391e20780db01924bbc20c84150836391c7218e2f1c92162c98851a78312469a977c06f193e1e140378c9d0b164bbc64d531d8af21e1298dc07500e6174c3e2c5e90f89353e2098d269a5f353c2098d2ea63316942e4531781b6032426e854b206b009c00d90348e7f023439f53158e921c42989c2c121654c4624084dc8bd317b433585e89f83035c06481f09f573eac20d8fc0a61f4c3c21084151f5d4c3e7cd841b1f454c367d484151f3d4c0e00883faa34f00f48b580a49d1b06348d34d819b023a340c58d8a9b0306340c38d808cc3199c3308516a5e707dc97052eb8d164baa946c3a1089132de0d7928c991b31dc6478c710312323263bd2f318ee062c65b52f3831a061c63a51a7814a469c09d52ef80ea01bc6508417192d47c600b800723e11e1698192ef081e4bcc3de87990a4615fc0eb854d0f094bee1808866a5df4c0c97784ad00ea01bc3cf851f08761ec43d492f9876e41f2979c3350d221a2497c87c525e601cc97d8f3ea617010c03d83c90e121b0a984c59d0b79325603a8c950832107c7134c9580ea01bc64b841119294c1e20c84171a994c0e9779303260e01d40378d4908324072983d2f90d1d4c0e97784ad26061e7a982d1190d8208ec3b8530380ea01bc21f51f3873a47ca97cc0db01ae4be2980c06f1a914bfe33d92fd8c4e1a7297dc5d71f854be6343857482b3090c3768158a5ef036c064854109b94bd619a81f0a06b153c0a550258666053a7afd0251eba3d542e98f5ea04b40d481185d5204940d62eb85db20694bce03a8faca5e30d7484952ef8afa1ef2976c54b09b94bae03a80730bd94ba63e2879f07e61ec2973c07500e64b962d285eaa5c71b1c3a0841907ea002403d52e1856a42a2358c6b1047d4b7e0fb92dd858608fa96dc14f0a9a05228c4d1890ead4b6602880fb010d4b5e011802b006200dc2798510a5ab037c06781f0a5a716b42f252d188fa4b3e1d2845a8a6f14dc0c152cd8a4e05b21b3c1b9058a0d9a965c1af02320562964c069036e1b7a963c3b30ced4b1629c904ea5870aec12152c180c20f941f4850d087d4afe0da8158a57b231c44881351289435603890d4a5772274050887ea5731a1c34752b78d161a9a8c0c43d2302110295ac66506354ace1e092b18b3e16f2957c1bf24c54ab68dc86630c154a9e2d285c6a46317242e38063246146e62ab852aa35f187c2d1860a87b30f3c1ec8038a29f007c8a7515986ba0e1a857c05d016d3a6604c8097237137d66758f35082a3cda6f1cf291e7218247a14d7b8f76024c04b82ed044a0aa2428d0af00f51f662a985808f771e5c3ec878b0a921e2419a854901aa034404a87bb0a4a05946bd86930d0e35e42bb8ea11bc609c4428856310ed378e04b80951d3135ee016801d0a3a052c2c98d7a8f7714f43dd4d798132025c8ac48678d06168c334485f8d161aa2429c3510d51213e18383632529213632a82d305311f663ec87b4904712cc32548218b3a19a23f4c84d109e155c42947d9866a1fa43ec854310aa208a3ecc3350fb2208442ac6870d2120a60d391ae90430cd406a80d301a20dfc2ba8820904f1a2434848219f2a0d8c3e947e98fb20cd406a80d301a202544108571213e1a1c1bf88231d423e541b18de302ca1fa2411c82310aa156442f48238aaa158c4334821866a200c348481f896a15f2401c0d501a2026404a866d0d0e15d429d47d9866a026404a8829104e207c412853f1042208c6bc90990aa604bc29d85430cea1f641918135100535e6049809509d215fc0e78501025e068c3ec81871af5207e6bc87d90a9a35e43ec88271046155441084eb0a9e207c3488099012e19ac30d9043105935e60b288272216208a414cdf50a8a15243ec81650fda02640498031003a025c04a88210a8e207c0508d7904e220b48d4882907d24a9a955c36324854aa61e185bca54f0f0c6bf52a5888a40ea951c22905514a6e049809705e60aaa8efc30106313c4e31e87650dbd37d629e88249b570a541488daa9b2b36541498f129bc3167c2df4d85812e37846c28189031637d26c2cde10126025c6ad81871b093cb6222860a8f1f1e243c781350f593a26016801d0295397613884451ee239741948f2c9d0b024c016801d012a477c0d14de18126) (ReplayFast.packedGroup 6 0x1d403980651b8e044c3c08edd071a3f040f4858d030a3bbc2118f511f0e406415a80f121ce06dc36086e70de61dc40ab856106ea05a43db81751d5d3bbe03a807300ca3d5c80d8f8b20460ad407990e7036e475a76ecdc700ea01cc76e8f5720363e2c7ec82b501e64caa76ec07500e6108c7a88f871fa60ad4078932a9b8f01d40388dc69d8b02bc3b38075081e4c847468dcc9d530b641c44e8d81b6035c06485971c4e07aa716c0f100ea01cc0388e771ea63f5415a932a9b9b38b420f842120350ee603a840f01b603246e683b91cf7391c2ca84dc9cb709642e443b987220ee26e6c39101ae03242a7914a8fbf391c24193208773164c7e040af8ece0c7c03a87df1daa02bc76383b91b9a3bcc03a840f01b603242118eef1dda38de2c884dc9b9b01d471b8ef2877301d40388e53022601cc75f803f081e0194015801b1b16022c0738dcd1cb61b44052846504b23adc88c81f70d861acc37183b902763b8c27e83e29cb701d46c580e71cb5373603a8d8b01ce01c472980731d7e00fc0c28d811b9a3b7473ac1b52625373601380d702fa0cdc03a92831d8a373414a82591d6d373603980751d7e07f415d80e722da4422057c31f00ea01c43ef8e53022601cc75f876701ae009c87382b50d821c6c37391e71dba37340c280af1b163604941817d1d8a0cdc92d40af863e1d9c3ef80751b9a06140388e53022601cc75f90e70d821b9c8f386c90e560ad407880c9003602bc147838705b938de21184211dda120c7714dcd80ea01c4729811300e63afc87386c30dc61b3c078803f081e04ec27e8dcd1dda38dc77184211de538de03a802b00360f8c2328483014a362a6e6c07508463bca6e3ce75084639ea3efc7df1d1a1d9c2118dcd063e03bc01f8dc71c6d3a362bc8e8c9c6f01d40388e7a8fbf37343ef8767063e01c403a8e750352044c077803f081e38dc8ae90250d8615e4371813b1cdf13f42914dcd8fbe1d9c18f80ef01ae032403a807300e2009c00d8185031a061c7378f511cea373475781a9015e05f414783371d5243941508f211ef644640fb82bb22553aa601380d702fa0cdc03880751cea01cc7a88f871d52439c85986c11fa61c6c94192591ef539be18f81850ece108c737818d00ea374c064801b0162035c013854102fd3aa603a8027056a0b0415d8f8525063d8a737c18700ea3ac26e3c1a92049367e0d480ef20491f7e3ef81a900e201d40d68e790ece0c7c2c4807100ea03bc01f840f01b6032426e84651cf61084737915d09061b0c6ba86cf1ce11f7e3b3831f01de00fc20780db01ae032403a80271e46137423287df1b3e153c2a0848102fe36046e384211d521b447388dd29d5303bc72dc03f22a1371e06c80d700ea01c46e38e6f1d5239c408991730da23f2437591e69b3f036c064840f090a13723efc0db0192103c26e876700ea0c7c03987df1b3e120c7a684211ead1f7e038807500e6396c08980db0192137423280ef007e063473886d10da61bac381877903ba1e142aa92f70a9e1f7a791c767063e03bc01f8f2322a21c02791c5790ece03bc0ee80d7030a009c03a831f1e46360429e817e9e470614064801b23b93a362bd87849ce3063407480a49c4f153c26e4d3584b24c62697c045031604ea650c13b0f4b1b9437b47678ece15142a387a4993b06348d947a58f52103c03a806f0056006c3d283e3077a348a64ac04501d23a323b3c06f00ea342c0378075081e035c06487850ece34cc99792f519a11d9e03a806f1a6a148c06d80c925d90c7e20780db019201d40378c9d0ece0c7c64a8e2709ba32847388c96994301bc6508d2d263634ba650c40f01b6032426e806f082639c46504e278ece0c7c03a806f1e46389c6914f239a9e34b42088d469c4f34cc20e8d389a1334246854c95863e1d9c64e8027003616442a28549029632526a7c4171a9d32560378c9519350c7e64e90350b2240d42078e2708420c7c64e80751c72036c0648f22a06b389c210841f063e01d480d5025a34a45727fec6c122b93fe614b80a69c4f0c7c3b380751c4e38b67fe8ff89c4f01d43b3831f193a389c20780db019238b4791c4dd1ce3142c81a4e2d80ea1d9c18f8f9b193a389c013801b0a3a409218fc31f0ece105420d8e2d0a2a1ec2716c0711ce11d9e64e8767081e00ac00d850907c51d9e64e8f231c5a1d9c98e841b0902390a98ec06f0902326a716c76700de106420b8ca08ecf01d403787671c5a38cc98f8c969c5b32742078e2ca62f09c482053018c4e0d741bb4767993a16443b34e2d8a1a4c9a3b3c40f01b6032498845678de21d9c2b34c9d881e00ac013801b1c5a151c2a4854507c6052c64e4e2da602103c06d80c909ba120498b8c9d80ea01bc64e8e35082a38b298bc40f262e4c028d3c0ef234d4c0618f8075263a4ca49969301202e3bbc997c57b0f794cb606b80c9033a07aa994c027003615242a2814aa64b03c415a877121961b04002915ca63b01d498e8e35083238fa98ec06f19394c0603a806f26664c92805c4150836403271bd32926664cb218fc40f1c6e1e1418f9301265e106420a931d20161624802533783fa42a299ac2bb24ad4cce20d8419205d4cbe18f930100ea391c3c2831f0b124cba998c5d525bd431615d90c4a65f01d480e532d80ea391a995c1b521654c0618f93012653))) (q (q (ReplayFast.packedGroup 6 0x27e701802b013e277c09a84430a060c6c05090f7138d0c6e18d8bde87630ec49634503940228ac1e1850309d228624efc4431c06277a53dd3190bd2093432c409f813e29ec09a853524420d32995d3510ca60ecc4e1409f813e380e9b38e02a643168c316860aa2a342342374a698d2208c61298654813f29ec9c68337088614d41a5834d06a219bc3398a690462027c9024a69952a4a5c2f28a8e8e17134c329423194d21794118409f878642ac15f84731f12028404f81f90e16495a4d4c2d313510c6e5008acf042e0c0418d4a91842e3e2253dc02b1bde117401b8a67a6560a1a4efc9df1522299c1e180a108e5299602d80b094c70c04633427d85a60a9a015c5410a8600ac13e49a38632199c281427d85e20a9c155865b044e0404058423194c6299431690aa805715044d182f104fa29ec22e802b006a0ecc11892309c0711746f7c4a10ca508c604c83d90b8e173c1d982310071319e107831697b726341574a8ba6ce117253ecdef1c0606246b84a7b8942195a4e3d0991861268e17989a29387128422e49a9895a196a179c2f30ca9268e7ab826d0a824e3422189a3267626a49028c1717e214f4602855926f926a66059151181218442cd9350934729ec2a08543088614f413689a3240a270c09a89a921322d924e1c9c5272626d24d4d205026a26a41e1850493532f3c5ed939117d1268e4d18b7d1862319c62993911399268e4d4826d2642271c4e189d10ab24bc44d14a7b84da150c221853d14f62a2c4ce8a4b15364e4453e4a7ba40a29ec523539389d22a261e184fe94f748144cc8a8914f62a549c8c1d7271f15642bf538d8756129c22e538b84520a9a9c4c30109de19a29c3cad506ba30029c2c1d712d14e0e2b1852aa6d3075c9b453818cfa158c3504c6d81be0df244ac1d7112930762ac8c1c97732ee463685f318d14dfe2748668899b1334071537da5e22b729bdc2f1055d4de633f835d0d3d4dde01a8023029d133e2678652a6eb13a46115373826a43fa8afd15f0c2117be34585eea6cf0ecc9b3532b858e1952106c20d26554d8e17f9362a6e30d4434f536f87a64a9a9b6c3b7254d4dae34585e4a6d315542bf5367874a171a9b2c3d325ed4d8e0b18348a6c316949a8535f8b3a17c42de535d89d6140a9adc2ed25d14d662ce9111860244429a5d34b18294d5e1258266a6ab075c2c053538a461a5a9a8c6890bc94d3e12e934d84be0aba5c0cb850c4e2e029a5c627181d4d26310862d18b14d1e2ab855917d54d1609a8898a68718843168a969eaf1a1c3534e479c8e3d5a614c56318514d0609a8882a67f075c2bf533d81f2449a99dcb5b240a2d6299cc0dd03e12d8e30f8c128bbb0fcc2ee49a996c64cbc4d45333878241f2997c13521314cb6267865aa65708042e45329826a477a993c1350a014c8609a86110cca0c6298fc62706ed4c760dd80e2a63704d418c5311826a223a987c90907e6244297bc2290b9d4bd611485c8a5d308a415752e3826a141296ec1d7259b12dc2c252c389d238b2956c205059a0a32948c6870d554a260dd81eea50f0bc432d42ef85de0aba940c5010cce0c6292dc4e910cd46c607491b0a32308ac8c850b9836242e2867c0eb219d32760748c9c9b5703cc9714d959b563652929c0f924a549660359288a0d706dc83551e9893a47a27c8c2c11f212ede2568bb69a5f04546974ff9808e3fe26a7c41b1a9d402e8059320a3f3188495651f183664b328d0c0ed234147b61659280a3bb01148fc51d181da474213ac2bd04e9434607b90d0a1e303d487850dd892a43724f5c2bf13d51dfe036877e9e43123479051d7838e1eda738c0451ce1470e0789286a34b17c491e477d80d21df229bc1c70a6d45ce12f8658a2db176c358515f8cc614c28a8c5a30c21452e10783b70b36172a895c4ab1cd543de1e18472a1cf1a4434785e70bca12ac735824f0b95432e33e869ca1071a2484f50738cda1a3a828c36d0d5140d633985eaa04b42c403d501186120d227e0c10101693ed6148915e8d6347c43584fab83fa4b0a6fbc35303ae37da7c4c3c324e93e1e4bb893b0786252a7c2c10d021216627bdd23d0b7e167c5f14bb7883237325dacf7b176a187c5db4f7b8c4e18845d94e479c8e41ca7b5c34d053e41e27abcd4b1c8f4ccc7234537825614da7a8c43725b13d360fb82c10479263607d91ec931726244c683c313153c8e2d880389e430e7c23384489ddf0d341bf4edd840a420a762c04f083a16ec1e44125824a43da757c1c906f93a360ff824a9cf709fc1534e77856e03e432490509c5b0c043344dcf8bb64b720cac1950161371e27584fe8037006c207807500e617a49744c9d808a32723efc58b23c91ede29c817e8ecf06a407a90ca8ac34424391929087731c3410d431f9f8a3ed43048f6a815f06dc032c51502ad006e03a876700364c3c032876700ea006c057840f01b603247d784231f52165c98840658ece01d47d5801b815e1d9c03a83b90ac23e242b08ec5015e0c7c3b3801b00ea103c06d80c90fbe39ea00dc7b7081e01d47238dcf003603c406d80d7019201d403980651ea638b480882b521ce0e3436086c30d9e470c6e3901c803700ac00d8477208e14fc1f14dc7836e4a2a3dbc07500e239da2b0c40f063e1d9c0578e8d0ac11e060db81548ac30ee406c80d70192) (ReplayFast.packedGroup 6 0x3092567c4e912ce19f42ac869d0a2e277c31083ed26c23122505c5591415183e2a6854f270e0c5456e860f139b065c19a92188c1f058c2a6831515ba153c52d8473139a2fd4567860f16da2b52567d08322bd273626a89cd159e4df426a8acf16b7427c337868906ee307a567d21f1751296e2a6831515ba11cc850854f14b62fa45e08acf17ae19fc18084eb0cd2166c5ad92a096db4d1c9e54a5b8a9e4f6404a816302e2296c953931916aa1a2403183cf25ce46e401c4b558d124a9c98c8b550d21296e5dd8a5b17b2264c5ea4a5b89d62db452d4bbb978a2db45dd4bf5983247e45ff4add8a862b742a7847317ea3f94485893112ca22ac25a82d90afa0e142a9835125213f962a78fe525854e1e9de93d127894b0e49c89571302496e2aa881e97eb2fd456e854d08e64f540b1816f1fca48cc9e48571256e4e7c1808941129e496c4b052338a464ae27f2d3d502c6153c885892f0a5f111429785531ead2fd64b1847327aa058c885895695bb150c56e4bbf8e3e2bba5b7c62126f12db63088557254211144ef8bbe95bb15342a78add0d124b9c95393190d22018c5aa83cf274a46e47f24b5580c616941f183a3049e17aa56ec54f15ba11cc2a693d502c62d545af8c4b18022bec61285a30d064b0a5afd10b17a213545fa4b5596de2d549198301270e2db492d8b5ea70f0d749bc90fd0c5a307a919caf515c615644ef521f877a41f461251af8cde1a425aacbfb16aa4e1c94b4b6f8c224a842ab844516924bc45614add95ba11ca5adc16327a52b762a693d502c62b74627910b18752b7656e92a116de2bdc4cf8c2095bb2ff45ad921f15b9457e5e28c011826306422291ae98870d34919834897a70b643264b01876e13fa239c54f0a9a150c9ea816316022f4c6028301062e083c2e783b708e6371c4ae4473940e2fdc8af8445052a11ca602cad7273213ac5784bd3977a2b249e38bd2960330145808c43278f1c7c6e3820f278d4f664c9820ca7af00dc8dc42d785ae0b5406253d5a77a4f4e10693d18b920bfc63353cf8c3e316a9e6c5631791311e5ee84d5188d4f2e310867f0d39480e254845c933b480c0b1899d076e371a535c44514d54f26263865297ab0ddc5ea539d84024e725f8d10b17e14e462d29390a78f0edc2e753c5a77a41e48a88021006e0f8c2e544d589d613529e1c021006e0f8a8afcbbd17ee3014222915ea54313ac95053c1845e173a9dfc5ab0b523f929dec6730b5645429ddc5db25c14ee600d879ea37300cc27d91b8a76f0c3c1a3420da2a208341a653b586da422a9d9c4a91ead4ec61168324a75f168c30f860c950f4ebc543855514fd4ebe2ac855714ed4e0e2229382a75b058c83c53ab872a09641cb502b8aae18b4222902aa7530d241a58097061d4e9e04a809706954e9606380d103e23a127f2c30f007205c48a84edf9dbe3f942bd8fec861f0c3c18880388a63442c2988b4b088a2d929d1d10b0a624e864ab8445125d4e7e46d910b11b94e469c8871ea73b0b1c143539b81c215c29cccaf109aa2b22923c3a508b947e62228610a3730c3c2d58676a19711148fc4ba7a076111449e4a7b849e1a424e6c4b509622e9a1bbc5a30c5a491c1bb46638ab2432a32fc65f06a21834296826d1399197617f83168c1f1884222860f0cba182c13683510cc60d2c0b184d4933b171c4ce85ce8c23155c90e91b902c6198c32f86110d4209b453d538389de4e0a9cbc3db254d1976310860b0cba1a7a9cac5f50ca14e4610785caa6fb15642be533b842e170a995c3a508c126ce33d862713654b1e2ab86a0a443128454550f787b6171a4dfc2eb04c100ae01590f70a9626fa60ec5571839487e2ab92f0a41f03fc32b5151869a0d241678286a28319bc1a44f1b84b63c6a87dc673068d43de29f802aa11b16ac10f85c8844316ac11085c89c070d741c24def866a0be41314c0d86fa0d1a568c16314f70d441a54a6ba07629aa539c3510709296e56892fb17cd28663348301159128361e183c1171d282e846857c9403058c136834c93bf18b433d869c93b3158c61349cd82c60d2a4e3c2171bc126f634d8384805700ac4de89bf9bde117a4dec4790ca526e633786730bc926d63b187429367156434e402b8a8200aa4d4c2590cb5269e2e785c907ba487a4d0c2f907251dae3b586da933f19fc1ae90fa933b19cc83c499b9cb61a424ccc2fb228126560eb88c48a07132c329402b9eae00aa238c687013f1484347402b8a86027c01589c1132a110c4df9321137a4e342f482372452269c4c789a08057380c015809f08e228345e080a114e6110c2818c0a88e3380c04f802b08e1262602d80b688e3110c4cc898908864c844cd899d042e267c0508470933f4e349958bbe933b4e349958c0893374e349958a0a9333276452d80a1241d263e180907e93132f145088c0d0142140e10b847188e226a414e409f8a8600ac04f8503131226d44c789991c0627324ccc21713170f0c91585c09313380c0158543013e262c4c446dd86021b724c5d38d0886266418d89d1264237bc4e5898b08b926669c68443137237bc990845d1366262e1d993509313110c4c4898b22a1261e10b871e8a074e34221899f130e2674281936708ba128453d93211335140e22185031339264e337909e8a07264c4cc831b8786481423982951f11)) (q (ReplayFast.packedGroup 6 0x29b6536895d0ac62542543c967150315544ad4a79962a0d8c5574a6f86b20cf2530c121024619da52ec3631f2929160f881a2946b169c97a4a3189661942510c5a70c2d0da61b491bc943f15241064a1d819a032c1be4a19876a0c3a50ac3a30811284e134927704c5281e269843e940313ac9ba49f185960df22eec61f0bb9279e198839493bf1a2404f49db8ac61a724e6c0cf0aed26a61e183c1171922c62d78f228ccf154c353465d843a08ac01c461186fa0b442f44561a20e12e2297d2b70caa451432944d58e8e1b321cbc2b30ac10d0e17d84d70cb10c6e1e183c11721083618d8397041a25a218dc31b072e25b218dc543072e0d0c9da854f0a5e199c26a8611142a2f24222831b0a9a2fb2308c59f0cfa13bc2b190431432298226ac59f1502306c578867d0602153426a86688a5f2d6c1a144d589d22fda1a1c39709aa0d0c2a1859f0cba199c3088a1d142a14bc4f34611872e150c26a854f0b3e0d0c32e86671162085c308871f15924e0c57248b1950228d42978a788ccf289c5828987151919765bc8b6916c2291455a867d27111846540898715e113561a18543072e153c2a6890d12ba0c245f884d48c0b2f242b18bdc89ab30143028c4709aa4f34978460597da301c297c56325e10d0e2a1859f072e18140b1908b0686153c2a68611178a197429782170e3e0c5c33393988a5f2a042978a608cbf147c95c465d8cba276a308cbf714022ef2302c54d0d0e150c2cf839713520bfc18486050c220c5c10b865d943a279c50a84eb15091846503898715ad18165408a3514f229bc275912c8a634d249e78c5e872f08341cb8975041a0e5c2a188b112f22f5c60e895f0c2247e434e86050cba153c5e543978a62277c4f885430a9a197c4e689570aae28c41a8910b15a2058c04b9087058e0e5c4fcc1cf0afd273657b8987143d197e2cf865f0a9e27348fc86110cba27e44c38ac4939b27345098beb15222f1a4e6c67d0ab22a6a32fc59f139a197c308865d17e62bb427586dc939b167c4e68a131846085c84191a5183d27362ac89cd17fe297457c49f193be22c42a1854f1442260c5d389f11435288657d8a20950b0c048964a5d86021a149bf4a4b842e46924efc53111622bac5258543150e153c4658a5d13be420c5424a5d8b3e47e4308865d14b92bae4588a4b119d2a6e19a82f907260d443504a7f86224542525cb5b0a6128c687e909315d527369e58be88a63083445885430a9e14c44e6895f12f2308449a49cd96fa2dfc5a691f916d514c6106854f1162150c4e68b870a622f54518855723f24bc457590fd15a240ec88583511dba19740b1859b0b3a0d24586866f0bcd28c65258a31254a286a525ca4b1536085c38f8b109497111481d8a7f13e3085c5df465d8cfa43f48858b710a5114c65a985310cba47e44f8465da3f2292c5b2821721fa442c1a881630cba0d22298c55716a22d2c2cf867d09de1a84298866916e30d449b14afb842e1c7c57d49cd8a9e22c45b88b8718022734610c55723f24bc447249cd8aae24bc33e84ef274627343504c01927a260c952895a97fb05141914b8796e222c42a1896714da4bc446e4b7196e2153c482899d0a9a241a5b8c54312152b468858ad121f92d4e5a98b6716e24a945c34bf5896a16125f8c333275a0c8232fc5570b3e1884351865f0d392fbe199869297d32b8c33e869d0c422bda5ecc5570ab2308a5ebc67d0cfe2b9a569c62114a129b62ab8559129d29ae949915094bf29b42bf4a518b3e1832458c54f1161133625485708983130426644fb806e13ea458c20d116225d44588a6b178a08345ea8a510a9a150c5fc4a51888a40ec4a948b1978a294446588b1130e2392528cbc514be08345288ad317aa0efc5ca9275042e150c4554b958a86230a569c20d14be2f145358a510a9a150c5ca4a5194a22f5425883bf08dd29b62a9917525212946528844520762472237c44508dd29ae5e28a5f14d529464fb8abb130e2942535c20d0a8629ac4af89352246248a535ca6b12c624c456988c294d713ac5448bd4940311149028a010a5d28ae51582d916f9297e52f8a6b178a083495c851f0a8629b45028bf9130e2b5252fca6b178a08342a1896314be24c44af8ad39f122a0e10b88aa94bf2a0c53b939314bd29ae5e2820d17ae4ae428f8949125a1114535903b114e2fbc4c38ad297af2f545eb8dc7078625d25ebcbd509d6371c82183c30aaa254a5eac935117a22944c388d6978b0ccc42a49a9a2a20d34019803709f6082a4cec3c31b8d201e348868f08e7171c2e48431135108362a1854f041a11cc465820d08e6153440388be9013037c26e48079186267440488071b8e0edc2e393c1277d2676222899c841b0c24106819927612f06947810d01c20bf25ddc5a521cd2db606f84e096bf15544ac4b5b86120cc41908323033241e256ec22d0b95296e250845e939b058c1a890108c9f0b6432744738a8611ca307c0210066053a239c31515ba428452d854d062a2b74239860f27b2058c4e68bf117f927360b189cd22164a8461d49cd989e27346268c21159f12d49be460f94b6153418a8add08e6183c56793bd213e0cd491c866f20f245441a685cb040a10d41334acf8a9e058c5678b5b088a48745af4b5b98022fac2ac909f13be1a245fd4acf82c613544e68acf16b6) (ReplayFast.packedGroup 6 0x3a468290e9199917ae34585eb0ce6034c0688097012a0d341ba4cdd98fa337414b8cf6a7c31a2c9694d279a4e4f8299ac0d501a215da68bc3391a2d349e34486910d12025c67d809321060ccc6938253049e34041548ce105221e2a693c5d1012a330c04b8cfb01a6034400e802f19de17ac0fe90c50ce61c44871933519c208d4147834d04ea349a99ac09719f607f404a8cc30126320c06980d1052a4cd413a83371a4d4f863e480d3005e092c9efcd3b0baa33ba9eed1a9012e33ec04c8d311a7618249b0886ea7b700dc01a8312a7b313bc54251a9812e02648d44305844a0a9a098c30502620c629eac2a10d794f4e0819276a7a322dc46c813510fd4a6e94d87baa79f14e482c46658cca0c5a9e6c53312d544e689c912ca2f30bc48bc53cb8d9e39c29e3d13900fd4f162418e50a77f06d45a853bd81e631229dac8c1111604d449f4a8794da2a1c4b853b18cfe0d8c34f53ad8ca6366432a518f9e8239941948f96a06706ec89a47bd866a482a13ec26d04f914ce5dd89690f7a25bc81989510bee24848b4894309d2237c34288550666231434593a512da47d47ab93ad0d5214cc8c753a58b3e38b2819c8550666231446f8bbb12d240cc4b6859f12a22a1427784e912ba14fc4a15033a762215419988c5210624343de896f177625a42d69033274a22b4127825305b2085c78c53b190aa0ccc462908311be4ae4345871f041e1aa435381cd06ea038416582d104ca179c2f485af085e1012528c2d314a1308e2d693a48f8303c488c47bd8f7a1f046114bbb97763d5a9d6c4a923e92e9e0e38ba6a74b1a2c2f345dd8bea17729d1c06700d201b4656511da23a44626cccf57228a422a5f9c05117e516861b1830706790eee14b801700121c4436786bf1b32086c2d083bb0b794e7e7c785d71e6545b61608240a05b0ad480ac5d724e92c765c18b1d06c62ae27adc49d22d92c8e1388b21088a2c8a7acc29508d622927a7c0e700f53a2e251840a9bf70efc2de4df99b123d6480985db205936266c48f4f0ba63d6a6c4c5d70baa40526bfcd7f0316061c6c44d7f9afe06347454de99bd235926efcddf1ab1379e6f381891bf137a66fd81891bd1377e6ef81891be537b67008d6f031237b2749c18d03163a4a3fcc7e50ff20a546c240a3807a028a0abc11902ad4e6608c8168a71312a429c92cea70f149425492ce9bb7376c72485151c714dfe292817ea23b447416e537586621a5a9b1c5d70d614d2621291a2a68f0e8424a83f6a67300f403d44df8196037c26f53258942491a4e9c01f13a54c8e0e590d893a700d41f246d58e721b524d7c9af0bee274a986c8c511821564467530580a6053a973c10303e14b0e86c815f0196007c04352a1894e0eac20652938baa4b7c38c876d0bf549d68ff83f724bb004400b90a8a4a7156491bc90903ae222a35ac91712e2075c44c463f893e18fa130d2d904c113c637586b509e22d42913c48d0975487e199822d243b46bc19052058952116a8fcc1bf23df040c0f54daf9b5e48da8eec5ad0bcd36be1a88daea37b420c19a903d04c546e607c8491214d29462cf8a510b7d46860318b52a32b176c2ea8faea2eb0a0413c820ca27b03e489e512580ce44925f6c03f022a061c077816917da01ea8a1c10700de07348a1515f812e0b34071512d892a0e841fa5123822a069c0b450fb836e4652873c437020e162c56450df8202128423d80b10046116a3d4c4b50b011e7e3d8878525721e44342801b0f1a1e7c180851f0f5213a418b84ff0cd20edc107859b0b72172c3e150c781e201ea819c5ad242940763a0906902ad1e163e887b10f7a15643c24c4f893a07dc627500b888618520b2c1652215402608d81130a013f963de87850d0e3f927fcc41520113f963e885590f613e2679b85151e7d3d9629f85709e47497403d4f178a2a311a787c30706a60caa528ca51041e09b41534daf85a60e4a13fd21504fe43ea38bc1f70e2e3d326d5c48f1b55369615c92529b3303ac7fc4d9581d247726a4c06b260932de03490c6996703bc9914bbb8d122eea627c5db21be373a626c1a916a1312620f804300f5311e6d5841920d21de400a800523dd30ee1149318984b014c0434c238a5e217a610c5c7211a0f6260dc06107c5301e2ab9092980b402c9864c01a066407420d8d48948b025404980c701a229125fbc66d0cde04b25f9c0fb01650f462d483d10b8d2fc62e785c90b520f8a1efc3df27812fb637a86c297d703442ba4be986b223425eec4a109b92f560669338979701840a74bc9837e068a588c03902e24ea2119c23316212f1e1488384977f025404b834c977b36547b08da1052e3c2a5a9c09916a52e9e0e6834897232e447b28daf052a3c5a5c8cb9105220a5c6d24b919b320a4c78749e186ba0d644f04b87858e185a5bec5a726322dc693d861696d70b1c1424809819620225b4c04923412d96100828a96c30c241914b5b838a060a5a9c3a500712d460898156943319d43398a18939b032c4e64b4d8cfe489a5a5c515196d2c561ac83869623088c186813d06452a7e1ac8a9e961b00fc03d4afba0464c1c8184aeb882e108c6854ad1827a00e2186c30b061a00e2564c4a509b92b1665985151a712abe0359324954712c42c24a8da68e2a3254dc35906ba2a8a548c35312012a365f6856317ed)))) (q (q (q (ReplayFast.packedGroup 6 0x34c0688097012a0df4409c9931ddd2006294809d01a6034404b80950b4a204c40a882f108e2004777866f0bc9200640b836d0fe221541278800902b034c0688097012a4b94401868b1ddd204e04e85a50a52034c068838126d60df2400c093012e33744008c79052231fa400c293052a337a3a7c80106a6175c6764529813a14a442480d3005e204c9b0824b10764e9c41988010bae1d3c6764813a116027429491a926c21cd432a880e8e6b034c017824b0e6a4f7a407c87110e620ac437862106ba34822f5c09d235217ac39a886e9003025c04a8cfb1a2e330a39ac5d70e6914a6294878b90822152294c83d10964a748d48099012e025440083590f1620b4183867f243e215c12e825110b21a4473088150d1217b4138880f10263a6c2d1852890b3083c87a48578126025c5de482da352024c04b882d04e236847b082971e1609747b4478b905e1e2a400c83110ae20bc4004857a3524c5c43b484b907a4e9c40c80d3005e210442a869110721a241ae824b273e20da420c0c7003a210241ed3a7109220f4419483f84ba172241ec849103620bc8d4883d0fe209c4063801d107e210612e8087245e10d42e7483f907a025c42a8691107e1a241b18841107521260498097274e0aac3dd484784a24c62417c093012e4a8a2b4c335226d02762b4809c902f034c06887bb06e9200e33790348ad315a4063801d010e200c19986910d2e19bc21b865904b60c82401c569003a031c04388030d2e10dc32948038ad200b412f83351006205c2a69304902f0074063808701a2024c04a81a322fa4b9a401c33504ae15a400e80c7010e103c32080d1005a07a40a488030f1e147c84e866d0a2210cc8b94803803a00b40a48789012602546c28ddf1bd2175c86287ff8bfe1fe63b687188ad303440638099012600b400e8097012a15a434392b910aa021c84f825f04ba0ccc04f851f086e10d415492e7260a12240d1878f0fcb1fe43f287a68ff3024c04a81a30132381471485bb0ff2359a3f2c0931c2e1f923f3cd570b76358a3f2c0990126122404b88608bdb14f4401456981aa03442f68569266917b601680d10bda0574069802f0d12092c6bc8095012e19bc777834f0cda0264049853b10ca1a5c12f825d066a0ccc15487e50a8e1f9c6fc88470ffe111442b85f110b91ffe43485f110e91f9e069802f0496026404b8859106e20ac424886f1cba1fea3f2c0990cda025429d8d79012e034c068866f1dde0d3c3448093005a212c973854b260a068c3c787e5106e20ac431883b1bee1f9a3f2c7e510da17c443c47e58fca21ac4178817130e1ffa3f2c093012a068c2f8862714fa1f92432c0990cda025429d80d3005e1a24125809701a219bc7778d79018e0074346913710ca415404348659096024c016801d012e00bc2a5854f10ca096c155823502960c8a432c0d3018e024c04b922d04c517b6348868f213e03440638093005a007404b809504be097419982570552021c2f6809f0a3e10dc21a92e7260a068c3c787c90132024c24480971bf2211c70b88619c0e383c6b48f591c55212e5f58861108f211c2f8884a90c30264430887910ca21d4815885c90c317c4436886110d2432c42b4beb90e2218c437887310b2432c42448418c5a3de23a7c097012a339c19c8cb8813b02743a78d268fd30d8c350473581a600bc125809919e2025c39a474f81a600bc1258099012e1d3c67887358e6a33d42e9861910dd1d3e2eb87c88e9b175c391c5d319e917ae94e80d3005e092c04b85eb0e461cd42eb882b10e60d8c41b473599ce182467a472399f2182469045eb81a600bc12580991a3232bc6788d89065220aa04ec0d301a2025c04a85eb013a1c8c3378eee8e4702742f580d301a2025c04a85e50ce63bba1f2c18903b909d628683e6813b17ac693806d0132024c0448097012a4a7442087351c9e0f946528c73194e32c465785270936027486e8cb4813b0af429383390e9e1d343a887230df21b848f8816b013a004c13a4735a66a035406885698a7a15d21f2c689104e4a7442085d1012600b404b80950ad232246648cff06720af41f2873d21c61bd492b926719ca06140c59061193d0f9604c8d3f0742125404a8cc90126322403680d501a2031c018801d07ee103c2098417180234ac6a283e507ce1194272850d09c6327c8e1804503e21cfc66b4569836a1a242e880990062007404b8095093614542b48cc519fa0ce415e873507f60fe41ce840f1a4a0f9c29f84e50fd11cd604c809719fa024c642849b00da022439e90e121c61b6c92b80eb19c6096468145698ba2024c04a877f0e7a1bd42b48beb18ea0ce408c91f08ad31dfc3a0873520d2145424d81b5012e025465d81190a4e4b2c68283630ad12fae2e8877f21c2126c0da806d0112025415e901d0db603ac65e82530bd121062e88099012a346465f88411956407468e4841813234640498c810d1200c400e8beb13be139434783e70b16353c68a848908d621025f5c0d517d540760d781190a2a40743bf522d855a0bf28e1d3a7253544de9d3920b0f7517ae42f85eb10a943a604b8095245917ae19a93e10d16034c0688093012e02541ba85eb049e094c15493510ce219cc5354d05812e025465d8ca719fe33363bf913723e1321e0688093199a31fc8e180f921d2321a666c0eb01da) (ReplayFast.packedGroup 6 0x1cb416f828f0ba6105c247806d0d8a1c4c03d823f18e235641288d570522356c76e860323d21ccc3b786e10ea612fc0e8855b0afd1cb62e984170572191c07c848f0e521c9439690e10ede1d7492a83f923d218f489e84bf07360e842ac860308ca359c9018d6c90af357415c80f908323d6c6ac885710b3093c6af48579aba35bc2e984190c8e03e46ab804100f6212e36488498ec617fa423c49d1ae121060d290d8907b49446a9483b804a190c3228d691aba0b2c3bd483981c61a9c2528656860b0bc41824837963a2d041a98b0e906b2c2c5bf8353167d20ce4198ab706c62c6a419c35d06b22aa2418cb1d06ba0d64555482f93c627844f4835313d920b63e48a91122d20ae746826a8f931f24474481b956a0d8c58c481981de076a3f9c7f31299205e453887b026a226a40ace171c55204e4098e3b08d635a2409c46d08ce359a408c0f32312202a407c39d24a920360898cb69017119c9134805858601f2044c0890559200688384ba8c770afc31d47fd8d1247723fdc01507e91fde1a681c5068d1f265f488d28f6b0cec32985890f921ed434747f588361e2a3f9d345119d1fc61078e7a8fdf13ac29547ed86b20d7455347eb820e30923f2c35d153d1f5e5708b3306a62d723eacb3515de0d4c5b347d3970e19523e4c4a520c615d42a088088f6b0cec2b7879d8a7e148a3c9c1050e9f015c043416782321b4436686d30dd61bcc38190bd223e059a390c419082234b22b4c41d202d154691883e0872f351420d901886774ae46c393ad1eae194c2a992ee82a3168c7964089803a00bc04440d58a7e00b400e8543029502261788234804b022406a8031081a022406a8031080a420c3dd9169004a0e5c3ce80d1018e07c400e802d029e024c04a81a30f1e05443cb830310221f5c0eb8d85067637720a8c0d1018e07c40498095003a00b40a781a30f1e0c64406909910150096012852521d202241cb80d501a2031c04c8093005a007404a91670856147c73581f1029e12240d18550804b1a241cb80d301a2024c04b8095004a3a640a893a7069a0df433988550bce094c12782a882a343a406880c70132024c016801d012a1fac3fa87f10fee08343fe853f03de05443ea87f303ae04d46c28dfd0c1229f2012c28f072e022406980d1004a031c018801d012a3a6410681ef275215a41be842b257115a6874868901aa034c06880250132024c018802d003a025c04a834d275219cc1be85e710aa4ae45dd824f0a3e39ac0a4878f09121f921cbc08901aa00c420289df08190b56178865481131f242b490e901a60344017824b0bda0dd40448833106e0ccc42a88390e9e4e7a044c5690bda1f240448077072e0b5441d45eda1d235ea1cbc7c90ad2022403b83810f260b5606980d121d20dd4017824b01aa026404b80950666215413387b5044a1c843488d790bda15dc6fc82d5207e149c1cb87f48f27034c068856921d20e041ba87c9005e092c044807710560ccc1a982670f2608943fd827110de35e434847c98ad21eee19988268f6b1ed4743881a8f6b1d3c1a988308f27024c04b8da1007a039c04c80971ee213d47b7478b807a18047a787898eda1b2a3b5c20f055115a62b480888e9f0d641ae88188e433a942eb8e968ad31c84742856901a2031c8bd474d88363732390c56901a2031c0f487208ad3034c0688097012a427c2b4866f0d0e3bba390c01d005a05243a6878f012602543a7851f0f121c843d0474d803a00b40a4874d0e9f4ae406980d1012602543c487d324721e4c1be879d06ba35f23a6c01d005a052404980950f120aec20d87a10a3e1ed484c87ac8e6b164432d472188360aea2f5c0d501a214fc28e85708a53075c1c44397906a09c442d42d585aa17542e98f2a85ab3df42eb8f2e813b175c69d4089813a4d84044809d2352034c0498097005e092c16a83970a521c8440b85eb10aa096439a883d0e9a1dac14a87ed0fde1d3c3f8476b99c2175c66d474d99f6175c6734735902e025c41b882b107621bc3fd827106a633e22f5c3970e42205c04e808905aa1cd42f593dc8e4302740448097012a1c841a7866f0ce6266a390c09d018e034c1cb80890a5246a450f90e905aa00bc12580d1005a00741be885504b205240f487c90126025c04a883d0e9a175c67d8ce10e42325a3a6c093012e02546738cdb19221c8614a8c770fa914a61cb8097012a1eec4c9834c872f027404482d52352034c0688093012e02549ad92f505e219cc335834d06ea1aa439a880f10750b5612d825f23b61722044c09d01a6034404b80950a5220b404482d506da204a16ac0d301a21e2c1be42bb9b0237a2044c09d105e14a4400882d102a0db4402833701a600bc12591a901a20264044802d012e025495c815d190e1c843fd874d05aa34046818cf7197a33a46548495057607f40d790a885ab4e8c04e91a90b6e02640448097012a0b5414982d9072e32ec67e8ca70bf206bc24a876a8e9b02640498089012e025463e8c85190631d463f8c7b18e607f424a81af25c11c86049874d0e4220f664185d718f51d3668085d719d11c863a68397a746026404b80951a6233ec6618cef195a0aec0fe8293035e04643fe9109072e1c8422386f902d920b604992e9102d2016069802f1002092c29490e9102a0db440d88050602319c13248158a52)) (q (ReplayFast.packedGroup 6 0x354c92f82c10652023465b47e7881e10d46b791851ac5004e0618d691336355407b848f0bf6356403581a5002635840e28d53011a31e43f386db21c227b41fc47e78bf6356415a8d5d018635a44cd8d55091e03dc62387e698f317ec4f48d588027030c6b4899b1aaa123c07b85fb1ab20b044f480129337030c6b4848f0bf6356402a81bb038206fc6388d531ada3584079851521ad030e0618d5d00ca1f9e4cd8c708187019463880c3086e35aa26fc3291e99030e06f80cb0186138c2a384de818701946388d6f0eb6030c82487e70b9e248a4f0c40b1ac9030e320806518e241246b787e70bf635646ab81f700ca31c415a8d6f0196358c2098d65010e008c82585d113c208fa032cd6f0bf6356403280ef1aaa06f40dd81bf1aa2354c6b0832918fe3e443779069000e42b43638c890ba245b2032c0c30bf635640d28c791aca175c20d9275058235840328cbfa162020263cccbf1ace02442fd8d590186069463c8d70997f17ec6ac80c3034a41942078d71100b0b0c4024cbd84160a32061c0c31ae132ee2fd8d59034a072c0e68d5126263582061c0bd018617ec6ac81a5093e35b40e581cd0e5a358265cc42b1ad532d69508d669903108c6404cab88563a2a2fdcc7d0bf632a607a80f1194f35545f48c708bf7357c12b8c711ade329c364872b195235842fd8d51037a35541c182e31ae132a60e48d510bf717ec6b84065834a07240e281cd1aa2497c0328d6c85c70ae41714ca79ade31f406f80f123ee02046b1841b194b35ac7358d649913457403f80f30842106c6b48d630ae6359263fc1bd037631fa643c1c9038a31fe63f8d50990312448924c75893a124c24c8d651ad2359c5a5c42b20c917ee5a581bf0bf635525a5cbbd18ea02346a981bb1696355263acc711ac20b145a58d55037607046a98d6d093e32040208d57049a31d40788d5c990307046b6849f058a01a40d290c101e231f663d8d5c969731f46b745fb977a07346b6849f038a354c04681a501be31c40778b4b0bf635ba63fd0bd1aa531f66b88c7101de358463d8d5d0c8a43c439488590d8a44646ab4c7b84a6357a171c64505c531d604681a518ea445a5a5cb4b18f635922fdc0df01ba31c405d82bf058a0ae46ad8d611aba08140e481c5039a354492f8d6d049a355c020915d0d821b243738763049602bc2e88d651ad617847358d630b961f9c21089230bf610ac3218d6898f7023488b80431ad639ac6b14c7980ce0b0c2ea8c77a15221763b880071ff9049603a802501c6498c15882d10596356c6ac8d5d011e07f4121823f01e24b8438c81250e66108c8d68d690c1221746b3455f8586122c25584a3094e18f46b68d691ace108c07988490abe12fa63ac041155531ce084914c980312341cf844a90e3358c1ce887097d7095443b8d5c97d301545dec2571abd2e1e324880a80ab015482b8d6a80ab35ac6b88b871ade35642ea80551aae1f9c96f89e18e321db42fc40559ade040c02a927720ba10bc6b489e11ac92e1e6b7864513692d9e2078421080e0e8c6b142438baa35c20acc2cd1ab6023c1648d5d1ae201a415880e101ba03e424986470dc21b6439986f50c7218f430486990d36359c6b685770a4a14e46a9925f067205b2009c1b500d20ca40ac86db21d61c4c009824282b300340078158967f023c0fe92e0966b090c37692ca963b191c99e4b1b8af2077a58cc2b3052244748b8910895df14542ad4ab7810231c255ad1cd1abd2aae6af824f1aad2aa63ad8d56954f01bc08280e2856f06ac15b8770857b023c15e86da953f124c6b84a918756411253ec1a50352069c6a8924f1aa527b620b8d6e93d3175c6b7483d836e06cc41e8d5087230e446af49e381e601ea4f0cd6b20ae358c1ce8d710022190c6ae825b10e126d66ae899b84be357a4c9c0f90c9212fa43cc5d7047d21de0088d6e90eb10642088c711ad6415c6b1487385220b7a438c5d31ac61f9c2099255136a17ea437c3410d32033c167829f1ed60bf430186410c6e35c2436c08f266d21ae6ad924d1aa521a607c82c308323d6a432c47726491dde148877690c700946b741258172175486287190e661ffc30186091ace049483b47ff8c8a175401282b5235a18dc249849f0d3235a46b681cd0ffe001c0fe8d5b059e450c638807b0d921cac879837c8fff19142ea82b50ffe08fa430c6450baa0ad442d808f011a003c6ad8d5320e208fc1a282cf051e1c6414487330c0618e242dc2b500d642a436f90a503ea07f43b2828f1ab618e492590850c060d048a848058baa21444024125834a030409284ad10ba49c46aa81a7035a216a42ec4a700ea19142ea82b524c6356c0fe90c520e21c6485d82910e661b046ab86390c064e3423b8d6323ee31c43adc25d1abd04960608d69002235943ad885d024a358242ec1b90362216e6b685391aa51d6e1d584a70c8a413c23184650c0612ec8d687650eb504960d281251aa606bc86c8d50824b14e46b681b7024a3542428c003001e2142424c091091a01f23a1c48d20ca359a396d0b31aa1156e0ae8d5083a31a642ba40118e5a36942e984170c8e123c00881d107ed004632385d3082e123c00883f903a321243a140118022191c15c80f90ba6105c247806d03a21d5c3b986db097e18f42ad867d06be1a820e8c0170012004432382b901f2) (ReplayFast.packedGroup 6 0x2aa46e7885d18e1178e65f8d51025235646af807d1aca12740d78c89011a01a436f90ad0bb6096496f8d5686ff01f46b2849d197e35440d78c89011a04a46ac85db219104ae03e8d65197e35440888027005a004c07287e701c635a425284a11ada41ac6b34129806604a40958ca91aba0796164824a825704ac65f8d51035e023403e8d65191235c46af82571ade31c42e986b683a312942c58570825701f44238d648253058c65f807d17ee26e42f28671025901f665f8d5100d232240e881e50ba232e403e8d591ae235bc0948d53011a06bc1bf86df0e561d940958d6118f6357432282e30bc30d7431e412b997e35440348cb903ca01f46ac81291aa606bc644808d06fe1b7c3b286d90dea35bc6b882490bc617440888035003e009c0168013107604ac19b830f0bc213e40b6863d0c7233a430190770d3215dc653437f83ca01f46ac8249004e00b400980e50fce038c2518d6882570dfc34c86a70c7a12ac39980e301ca1b82094c1290256178203ecb3f18e207942e881d1197e354401a832900fa35846af80b9036e06a40d78d6d1aaa354c255838d249a356c86290bb0d82338a03ec035005a32fc6a881d10652358464481e50ba232e459f8c711976004c6af8cfd1aba0e2c1ba877b1ad21f9c1be806910da356c9268d53011a42a403e86df03ee103c3b28d5710de101267ecca9197232fc6a881d1065233fc6b04cbb85960b3c6ae8d5b195221b259fc1d1197e354467e8bbd0026079465c8cbf1aa22fa46aa81a9167e32ec6b487e71abe097c6ae8cff9ade21864308d70967f17441658249059e35746ac8d5b19522cfa67ecd6106522ef65de8d58997332e454f8d68997300d42458cb9080933e665f8d51004e00b40098cf883cb00d40f2840c99f345140868d6122660ca46ac4cf780861f9c40884bb1ace11949624c798d8e0202377cc89207a356c047912483cb128c6b487e7197e3544034848b095635b40db8c89094e359c04887710d8200d42048d6b084e10bc6b18c4918e1074665f8d5100d2322401a81d1091612ac25384a31ada359c6b48d71036e02443f386e10eba35ac0f28409081e109c6b18d6f0c86202a0f2c1d1095635b465f8d51091606dc2518d690fce044464484a71ace024487580690dc21d7436f87651ae2033c00f85d10802021c6388d6f0846190c25f85590c79074601a8405081e074483486c718f231c40f28d590dde35746548080954f10946b791151ac51bbe0098aa7059201960328d7083cb31e463881d120d21b1c37790ad081e322467b81e51aba02f455341e5881e32240f2807a99ef431c0f2c007047907462078cbf1aa2004c67b8d6119f202e406081b7035235b46aa8be918e207946ac81d124e2337666e8d7083a32a9c6ae8c89006a004c20685d1048235c438c86470eba1ccc25f863d0af207420f2c2d103c933e665f8d510222055267bccbf1aa204440da8154954f32fc6a88111154e0b2416582c71ae235646b08d5b1ade17547d590ad0dde479a65bc6ed1f552a9e65f8d5119120444013802d0026038c3bd8aa701ca04246b48c711aaa06a40aa8cb720d2000c363807b19db108c6b741e5805a009c00980e3197e354401a81b7035206bc6b68d551aa607940948cec99eb31ec6ac4ced8bc21032674c4ab094e35b42938d6699cf103c0404ce5865208f2554cca90bb64bcc5544805900a35ba671c081081e101266fc01319bb04946b74cdb9ace17449504cc9866e47c2662c4630a821172661c5d51add32fe00990d88bc317842f18676991332246b84cb59ad2041c638841b0101322665a8c889977009c0168107229132d615c8c7c994f35b48f88d669913356459ac2c31ae117ee353866b0c29157e2ea82c3047e1c643ae87330abd00a601980130ab6174401482471ab100a601487e703ea00bc00982c30bf6023c0488d5b1ace0b1c10084a71aae2a9c638823f21761b0488c45fb8586124c3f381f5215100a60178029036e06a40da8d6d1aaa358425591ec81870b0c28a85db16690196249849d093235a46b28d6701321dea02ac493058a1b6a004c71921761d1436083f7001201fa009c06518e2015420780130bf6359202ac0c31ad21f9c02a84911ada322465d8c709913030c6b48055091a359c0098d651ad6321e217906480ab35ac02a8c710026359421785fb81be032c2fd4c7f885e17ee202823b8046021a02ac0c31ad21f9c2fd8d5900aa0234001800d1aa6070c0e28d511ac240948f3405580aa35540618d690fce08ec2fd8d59034a32ec03e8d6d05820ad42bd80810d8e1c0c1c281de80ab030c6b487e7047617ec6ac81a500aa06ec0df8c711aa6358404682c100f91f9e07980f7194d08ee2e880131aca08ec63887e718f310bc6b547e78026359406f840a847717440098d65034a037c11d8c79080e0fac1d18d671ac602443f3423b8bf63564160823b1ac232fc6434c798ba235ac0098d65034a109c6b18043224a024465a47e780864492009c5fb1ab2004c6a881c91ac20b040618d69037a355407b87e718e227b620c848f13d21ac23f3c0131aa21f9c961499b882246da3f3c0c31ad2123c0098d510386354c04681a50bf6356403581bd1aaa03dc0e48d6105821b6c87087e71ad5004e0618d69091e17ec6ac81a51336355407b80130a2a35b40e681c71ac2))) (q (q (ReplayFast.packedGroup 6 0x1b04254873b1ada2bbc1fc455f9ae200942608c7100260b0c0fe86d701c6356c00290c521761b042af8d65093a18ea2afc4c118e22d9c2f741fd858600942608c710026038424586130c7635943bd84ab094e35a46b68d670c86108c424855f036606e40fe8d531ac2356c1a2927b03ee355a31dc41b0d61184e2608c71197e00222f7c4c1156d173601c83a30756358c6b3841d1015131615c86da898326d43ad8d6f1ae2009403784c11ad2041c00984c50946038c6ab8bbd1ade19141588ca917d235542ea81f7047e41c438982910e52356c87882cf1ac1156e194855a898b35c46b284c11ad235bc322875b209221c2260cbbd004e004c2ad82b5195235bc5f48d55035213046b2848f082e4052260cbe91aaa06a415a806b1ade192465484c11ad610bc3a186df0e5643c44308d60898335ac0488c871acd118e2478411230510966ae86491952129c6b88d67049607fc1028d5724da356a1c8c42300ce024415c848b163a449470b803b0746419a1b7c36f1ad50dfe3248d6e86df44ac6768d632542010c6b38d6f18f635743248810802f42ec39d8dcf002e49521b3cca922dd0d7e6a881b50e5909062d385cc817b4a0c6a940099aa200946548d5d0fce35a40098077000a1dec6b2841b01de3554072800923a607c46b685150f62131448e40099952357407783911aa900166388ca91aba02f416482c71ae235646ad85d5218a00146b2841b001100166388cbf1aa232a46ae82c91ab20b2c6b083291ae217541638d5b218a42ec360871520d21f9c6b480b902aa001403f840f0842468c6b1417388364952094c01300e6457c6ad86c90e561b043b78067004a038c89982d11aba35c46b08ca90c8a126475382e306be18ea061c0c31ae104960d6928a8187030c6b380751ab231c42128d631ade009420784a3095a004c24c812501c60394938880514fa3552092cd6f1ab2175424c8c710086004c06681251ac205cc6ad82c71aba32a440281b510823542061cd59166a31c42128d63008635bc2078d710baa030c0948d5d058e356c0b9d0c521761b0403f41299ade35642ea8c7105a632a48fb864504ca1b04364820f21761cac862829b05bd030e2128d63008635bc012840f094601d4256801301c61dec26080e524e235749c6807b1aaa191430186c10d921dbc39587ff21e2358203ed3131ab1009e03e8d65108e0dfc6ac81291ada01f46b280131ad6009c3f38ca906ce35a46ae80e10b1633e416385711ae2356c2ed8fab262a1cc2013c07d1aca32fc6a88d6b06fe35640948d6d0186354c013802d048206a40da8d551ac22fa42c68c711ae205cc8fd8d6910d2357493f838f25a905ce2c680cd01c2455482c836f02e64a22120c37f1ab201f46b282411ac2118c16582cf1aba356c6b8808f03fa4eea231c5ef08c635c22f7c37f1ab209046b0807d1aca27a41bf8d590186354c65f8d5100d23224019886d2152356c0fb8345249649346ab927b051e0e048538d5c848332fc6a8837f1ab20ca46b8824106fe356403e8d651912176c864846380fa35941bf8d590bb604a46b680c31aa600d4013802d0026023c04887c71ab6359c254853908c6038c4e686130bdd09061bf8d59025235b40618d5300fa359401a801301c2090404780911ab6359c29c84631ae215dc30985db0bde1f1a120c37f1ab232fc6a8806919121b6c3898d7100fa359464485db04810dfe0948d6d06fe0b346ad8d71011e32241648d5d195232fc6a8806905a235840da86e10ea21cc43b886fd01c2004c3778d55070606d458d85708e63030c6a9807d1aca149429c90dd1acd1bbe1bf82cd1ab6023c64482c91aba32a465f8d5100d20b446b081b50dc21d446b880e1025235b40618d5300fa35946b5858d0bc641646b3852521b90dfe6b8837f0dde31c403e8d6518f6215a377c07d17d635922f1c4a9279d0dfe0948d6d06ce030c6a9807d1aca32fc6a880691912009c01680131ad247ec2528d5501c606a46b5858b0ae214e46b380910ee21b0465a8d6e86cf009c016801301ca1f9c07184a51ad104ae95b9200825304a46ac8cbf1aa206dc03e8d650a2a322463d8d5d1abe32a412b824f025631c46ab804100f61b2c37791250e8a1744981412b84ae35bc20d8c70825304ac6aa85e31aba01f46b28d710bb632fc6a88c891abe04a40778732825306dc28a81288257178c6ae807d1aca35c42ed8731197e3544009836706fe04ac1948ab51ac11cc603e8d65197e354408882c70596356c6b08329196e43ea1b3cd710bc635740618d5300fa359465f8d5102220cdc0b887df0596358419483670e6243ea3efc5e31aba042403e8d651ae2176c65f8d5100260dfc09583291ac2357c1c581e88e67097c63846b78bb604a22f1cca906ff32fc6a881b700fa359428a8c8913d204a68ff925d07f5030e6b881291ab232fc6a881af00fa359464485db093a178c0618d5d19520dfc1948cbb1ac1030e2f180e100fa35940948d59197e35440d7811100260b1c1658d5b1ac207f419c8329018627ac1bf8d6d1ad61c443f386f51ad21f7c0b645e380fa35940948d590bb632fc6a88111004e00b400985e301ca1f9c654812b01c635a46ae8329094a12846b08d5f1ada359c1c5918b1999178e03e8d65093a04a46ac8cbf1aa206bc046806919121b7c85685e31aba) (ReplayFast.packedGroup 6 0x60a008c00d197e354400280e5019a13046388027002604a46ab81f701a61b04363871b0e06357c03e8d5d1632356c0088381071a35540d488192186061404680bc8023130463880130252355c0fb800501ca033400680d30d8242ec11e871b00fa357458c8d5b047e32fc6a88011249a35240d78d528253003465f8d51000a03942608c7100ce04a41c080d30d821b1c0be87031aaa06a440c8771011a0642069c00501ca1304638915d02b2000c069417d871a357a094c07d1aba003465f8d51000a1304638801101a606a46aa927102b21b0436590bb0eba04a46b288691ae104a60028cbf1aa206a46aa9271036e35b40d78d53019e032406384c118e2009c094817d1ac60dfc67b417d80c60e8c01c81f5047e17448c64129800a32fc6a881a91aaa49c40db8d6d098231c420f81291ac505660028cbf1aa206a46aa9271036e35b407284c118e231240408d6310ea3594094d12b1ad5034e03e8d5d197e354400280e5019e130463880670ee21b6c8608aaf0d821c4c0038081047e103c1f985d113c101f60068d5f0716003c008c08f011a21aa007ccbf1aa200140848d55035204346b480e5019e130463880670ee2430436080430102358c20c8ca4801b32fc6a8800501ca13046388d61036a01f463e800501ca13046388cbf1aa235840da807d197e35446b081b5098231c4033800501ca00343b886c1001e358c008803b008201e66ab81ff000a033406480c7098231c4013824b0ba200e45a983a31ace35948908d6e802332fc6a88d61036a13046388067000a039400690c0801f13046388043002100366b08cbf1aa2000c007800d1aae004436090bb19ca21646ac4011800a0394260915d18e1003616984c1041e09940028d6100f23554938808f1ab640f42e884c118e2003465f8d51036a0014072911900221b04364876f0e5635c46b786450bc2369203cc4c118e202346a980911ace00340018cbf1aa206d400280e5004e004c1c180792232061436086c702fa475c39786e70e060cdc6b6877903be15641b240c18b1a178a008c15521624462002c0c11aca001400884ab107a35b2008c0c11aca13046388005197e35440da8d6101a6004c66e4005825235a406980c11aca00140088d59056a13046388ca902b2358c021841f224a21440488cda82b3034c0608d65000a00446ac82b5098231c465480670746056436d80911ace35c412185d110a2103c83242438022356466187c682b303046b28243080a090c0948d6901a603046b280050022356465484a71ae2359c3238091081217440ac885b1ac1090e2608c71000a103c1b341fd835235520acc0d3000a00446ac82b51952009c009855b219104a60088013000a35c40948d611ab20ad42608c711952009c0ae835e825303046b284a301a6130466f8c7081a703046b28075000a00446ac82b5098231c46548013091632fc1af8d6124c6356c54f8d6901a635c42b98d63008645743608d6f2176175486240d3802603046b280751ae212646b3848b000a00446ac82b5195213046388cbf06be35849318d5b0ba2431483290bb0d822a9a060c027002604a4060815d01a504a62608c71000a32a40088d59056a27a431d8d6e81a735c409485d1098231c400280111ab235440698d69056a32a40098f5b093a1adc00d886d0a2a35ac6ad8d6d0b1612942ba926310bd04a600280111ab20ad42608c711952019c6b885db093a1f1c63b40d3800a00446ac82b5098231c465489ec8023001416984c118e235c40fe8d690022215c6b2401181a600446b8800503fa35a41688d61059a356c1588ca9098231c46b78423048609246ab83eb0251034e0088d71000a07f46b4864709260b346ad808f05a2358415880d300e632a42608c71004e004c20782431aae07fc43b8d651ade091c6b6836f0ba205746a881b502b1091e2608c7100ce009c0dc8c810ee200ec3a985cc8487023c0338041052207e403d86c10d921c6c39582772212090c16e83570c461dc20fec011059a356c6b88005195213046388d6f0c8a21646ab871d0486180c30487291ace1b1443291f71ac504a60ff8005098231c400882cd1ab635c415880e101a601cc0138d670c1204a48fb8d6300c600e41d183a91aca187420d85d304922eca008c073002600446b490cd1ace091c0fe8d64848f00446b480730026128c12341fd802235a4039801303fa35b4252824790c6038a0fecd6f000a13046388d710ba60ae441e9120802301cc00282d3002635bc01280e303fa10940088d6483fb13046388d6f000a32a401380130592359425584a71ae235b46b3824702ba07f41c842c9800a00460088d7084870acc43941fd836e3542014c043083e2042002cd5d000a35ba00bc1f70082278c004c21b0e1a1b22002ccf504861304638800500e201cc03a80091ab2359420d8d5f04b2355c020807b0d82005c6b840059ae200942608c71002613d40148d590bd207f436b80e31ab60014165808f218a358438990bb0d8202042608c710842358c6b5912b18ea49646b6402989ea35c401284c118e2009c0099133005235941268d5707f2057400440298592009401380130ef6100c6b4855f007600a4833455f898231c4164802500261dec6b484230c86212c4f144f58abe33d21fcc4c118e2106c020848b004e004c27a807b1ace)) (q (ReplayFast.packedGroup 6 0x17ec30a91450cd61aa22b5c09b034513ee01984fa887b403c80185271d590fd605b90af00b609021e9c01b0b69036e2b586a681b3006c0a18ad08037006c19a93b920aa21543c240d78b461772064c39d078d01d68348daa80e7123c1fa406f8a4a116a00dd3b9003601bc199879e80df1484037807500e61f12037c81d00de1f0c95c80d901ae0df43cc87cd0fa21e442f8862706ba3fda037d3b9103a01bc03a843f087a0f4c06480db09c2027c335801b01b201cc19992f505fa099410787910e3e1e3240ed3b9103a3f9434748459fee3d2c2eb8fda90870d4c5e39040815b02b415740b9817201ea40ec07500de281a038c1ad03b9006e42a801b20aa1e1200dc0d901ae21541be879910aa01d4039801b103a21141ae80710d221a249cf884280e301cc038918e963f14547404a7b94f639a2390c7211a8e3fe480d4841859e2102390cbb70e4234e258ed32321b64a4229bc20f0a6d2c6e347866b0b952c66335922295df3fdc7f186091eed2b162cd85c8801b3f0c7d7849b1f5e3b6c7de8e65001a344255bc54713192ad604a931c95632ac46dc80f91b512ac607580ed1efd2abe0508004955710a450a4aa9810e033c2024569882615a2553d00d203e10448174a9f81f203dc763463d89260ae4323863c871b0e3477c40a7891a11a425c9107014d29f61b18b1e94f73fb428a8fd493db0ffc4dc44f78cee0e0e27c84f700710b861c182e093d7124c32384be93d33d5c2a9881e93c7121c72849e1958a35324ecc07b100a00fc00249cd82f613e409649b581f210745c349a7811a44c24cdc1f710f1225606580df09c521de4ec8c5490eb155c2aa8ba090e706b40db8e5490e319ac30b486f9f8e46547a0486d912e04d4466486b807e03bc8ae486981de039c6c548658cde19cc2f341e9819e037c0f4486389de155484b48618cf64b1a3b5c09b0ed5217e1e991ce90bb1f94592485b9d26364c0c38d828e0f1abc383821a90b308a417885cf0cb61fa41574857928204d44614851881e01ea425c84b1d92191477f484b8c92190c767484983ae4a7a398c73112d9211e4b7891503ae225a41ad03d144120ce4198834908319bc33a8cbc8a2f13bc2b18516907b0d8c849483ba74e421a1f2c1a707c920b60d38bec8e43105c390481983522062297c52f10bd20ae24a928c8fcf10ac3f3481188ce3002260c06f0981203e247899a900b00f47a747ff830e448a3f5c4370fd51fa608093c48a5f4bac29747e78946188a3efcb9d175215645d147c9905609a23e3c0fd1ca1065607e8194832314e40c843e581d20f923d8c53f0299055e0d781568efb0ad443c40a38526028a3bcc413101d1d6e0dc869b1e251d0e335867306dd1cce95b84f510bd1cc644a8912880713ac6e384030a551cbe2a585228ccf12dc333857c8e5b0bdc0f183988e3b15643f447178d124c6412792e48e1b11048c6843e8ddf07048a946ed8d12169498c8a7b0bcd1b86313864a8dbf147491c46d58be616746fd46b784b21952359c2ed27150eee168903d068d08662a383e0826307dc0358297008e022c38883bb0d9e1afc359910102620862358c0a1053918ee011919e8627049c189463786660dfa0bec62702f9188e2cb912e84eb018413a461b821207c20a7c0610a1a41ec0a743399e520ce479942d185a2092a309c51d0d2d093612686548bdf12d432845e3891e12ea2f0c049078e1b5405245cd886a0f8218dc31b17320efc5e1455f891e311a2adc1a903b914de1e985ce875b0eb42024535804200cc0a544f585a247021f3c033006e4f0c4d383e6899b11b42358fdc898b224c4a381351191130608192ae89330d4c1b18b46884b128422d440388ce15f21fcc49724d10e4608f817e871b364c2358ee887173bdc2358d8e86ff46bc191436f875a10221b3c9830a7e15142a5893d150e259c8a3895a844713e427b822286cb0c3433b435f95362ac21abc5570afd0bd61a2853685c715bc0e6885e85bf12d432542dd87661182166c22726f50b26175865484ef308484682f507b24f02124cf971eda0ce47514149806a008c0a44247813212a493e4013802636c46cd82911b4d090e2aa8c3c847b307c2ac8c4083ff31145ec8c5083fb155c6154191838e13320bec5f10c95056610681298602319c90940d3839a15d2061c4510c3502f607a84c480fb1f24416835d06c623aa03cc11306521c5a032c3290efa1bb48b6402780a64762009c0131ece0a5478c4013852e0a4c7884011838a2f22007c0f723a900360778f16800b003c6ac8c7b001a0012007cb35000900366ae82b91ae10016002800d001e2a7c938400f801a13040078005021e004c6b38d55108e359400880c320c9004e24c8d7080232aac2608c71001e357400280e5019a004c88c86c10d921c6c39580111ab63ed405e8d6080231b2439586c10ede003c6ae800501ca40f42e88d711ade191417182df21e20e041478d61143a3b7434c86030c6d003e0068005019a004c032400d997e354403c81fd000a01e40ac86c10e3632fc6a881af1aa600340088d5900fa003c6ae80e5019a130463880270026034c6ad80bd1555034e94181e3249902f60fc8b1880f300340088d5900fa003c6ae800501ca13046388067218200ec021804100f2358a03ec0270026023c048808d1ab6359c6a983450a6a) (ReplayFast.packedGroup 6 0x2e3665e8b8d083a107c6a54b8d9a8610848174b8b8a9a153c1f0430b865e0c2a490c929123212d4490430b861a0c2a575caeb12de12cc499430d8d220c3434b4b21997e33aa186c66f19010506186814095d712c425b893a95772a1c7e1430b865e0c2c55d8321064e19bc339805318e92aee185832f04b64f4c1cc48298cda0ed2185c30b065e09ac10e830b065e330a185c32f05d220a4185908326ad20a6197869726a6164c4144a5d95762e4c5908b8b14b91c8e39185d50bae3ec2391cf370ba63d0a04ec09d0e4633ba414c32f26a61a4433783230456052c08f89e7210621542a380350a7a0d44204822d07c243941c0882915d52e2e5c98b8d0ac62e2a414cd09196a10844144cc3a1061d32414c4151de63ac44148dd297bb194c5ee8614997f3cdc20c8f3a8c33185c30c809907a50cc61988398997b403480284231a5132ee198921c99733ba47568dc9105234b25eec47917b902762ea809c938711e44e14cb79f2a398c1948f3e98bb260462e897a975700d4011814a967746ec1934aad819a03740f5429f853e4e723efcaad0fbe21d45d54aeb925624749c0891e8e9b09a4168839283bf03bc0ef47218e9a1c821bcc39906f20e4a514c5f50bee2c1c5148c63109e2cea121caeb048532d66d98ed310523a72654c54b09b52ed65da8928994f14547d842439a223ef420c8fae83ff090c0ff4ca58ce60ed20a0c141064531be8d58f5697b3436c99186aa83ff30ac62f856303fd090e5ec824303fd1c9e070872698bb46944ba4c3998ba30e487e8c6e9913018413a803502953206285832298fb2bac1774c298782305691585bc981b0ef483e45dd8bba4ada5d8d3cd12e12e6e1b1931e96bb0edc97b4089812e024c04482aa96b313bc8884ad7a682241a56acad715b62b844308ad490db21b44a549958f3e2e6a153c99510f9098610782a7055e40f413049eb87b6173a420c891270a243a0bbc02d02ed145e07c89ea87cf19f428b40a381ce028a017c02f07cd157e077855e89e31e7c5d843418682210208dc11b09e101e603580789667019c79141678362059a588c41b26c50f9e01083e6856f03d415b400f835a003a119d3a71621035e34080d6828708cc0a142ef9f463ebc2088fbc815302a417742e58fee3032146c2af055a0b941464b2787820efc4964adf87820efc5934a0f941e2b7a40ec6211b5e19321b8c37306e2207252dca5b08712cc63108662965f305c5998b5d262e2842507cc151832283c4278b30854b0a949224739a1b2436c0de8394879731f4002401980321ce41e54ad992f223841ae890e94ff30745f54837951a1a8213cc2e7053e1fda0bbc035003e2c44528827902ee038a418c831106d13e627c856d02f214ea504cb2f15b2302c504931716b108f611e8557185105ee0bd8a7e939b0c444e64325864a234a06cc1430456087406c414386420c9c0a1830c81b30364186832298fb4aec46b475b893e1d6a5f8c53f150d0c9648988a1109e23aa185c30b064902b62008570815702b415780ab17e131ee1a883468e9b1d346a78d23083a34ca575caeb1a1a106c7d44a658202299231dc63b010d2cf64278b3c9163079c10645e79162179a0f4c1e90b3131de2a489e3055931d6530814a98e316942f345cb87b2172a628c21f007108be846822f0071312606680e109c1311e947908909c1311644981d712d53106404909a987f155462d4c21868602d2600c891126a02844574bed894a194a5f5c877187d2fa629f856e89af0f5c22080530a21131e26384d701c516268a7843a828f16243294141828e05025e4cf85178f136432d4bc385e245f25dec1cd01c505060a08038976f0c2483a832f045641e45b08b9f823e052a16fc62105bd2d4e25a924896270d8c6034379837e0de40f54ac18f3e24aa556c7df0aae158c5cf47e58b7219a224cc7e509322ab242ec0411b3d12663f28499162520e696984a723e91f9642e83530fca2b02268c6870592196c26888388f3f1e7c5db8687177a2d4c490905111da24740b2853f123d2ef65d0879e976f4ae4481879f0a3a2d4c4908bb383ae297a5a9cb5311092ea60e6939b06e92e965d28ba908d2119c6d94ba99f3a11b46db4ba59b723ecc2358f9e97470acc7944ba18d0e13925cec5550b0105160a28b60970f099c5b382628f27099c3c9826296cf04140434b538a9a1e7a4d4d3db075914d64d48ba4821707ac085865a864b14d419247998f3222123cfc79f12352ad607f80b48f3f1e7c919401b80362ad227bc01b09ed0e0e00d83829333006c4cc42238036088a123c01b048d0f9e00d83e69163006c458436580360d925a3c01b21992cfe00d91a09073006c41c4b3580363662592c01b27592c4600d93b684ef006c13b4ad180362c4250cc01b143108ce00d823286d3006c1b4430d80360c3232ec01b0cb90c3e00d830e94a3006c9d443d980360f62503c01b255d1b5e00d86d690cb006c93f481d803649ca3e8c01b23d90b9e00d82e68f9b006c8fd47c5803646423e1c01b2289038e00d80e28073006c01c44f3803613ca3cfc547178a1e7c491891907861e64282479f8a9222123ccc13511751e461e189188f1b3f0490780b48a530b64294460d84e218323c2c28d059e1aa2399ca510c9917ee39985dd90ca17a425583ac8b6b006c32986551b0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c2a684370a8613c214dc43b09424a3c62487c884570ecc9a8921f01060e942a68123001a08aa120c31f03c908ae26d8443041207fc22b8833045620c418e83c11ffe0fcc19341ff893208245da827105de42ac7e883c3171d048e2d986150b664d4414d8455010a2cdc04185b326a20a6c22a84590ade103c1d282410a9a008c01a800d041206140af843709e2089430c903d04c60a8403e81ff02823f9c7fa8f1f1e8e190c091929289e315bc0068209030a2fcc31b812f066207fc0a08fd71fce3f347fa8dc30ba6190c2368be483ff15bc7fb8fd91fd23f3c6e28ff31cda01b424e808b01da2da418681ff036e1b34314877088ab0e9401b843b03ca089422a429b8b664d4404183a50a9a136c120800d0412087414d845789e2115c7e4841d1fa513c67ec85891fd10a6e14d812f0c6d0a6e14d827088ab16cc01b8c49167910062a685230d2909061168240872f02641d580d886ff0cf454686a286f3153c0414363825e0cc21afcb3916f20d4c582434da35e054a19ecb2f15c10cc61159099064f1f541af836315362c5a192cc1916c6305a186cc3718c90c1e1cb8423260e34da177cbad175e13c455f9301168909d613a8aa6853716cc28085051bca139c1da84590a6909d62b49005082e3fea138cb97173226545a19301157908ae3eb8a7906b20d7455041e584d60794133421d86621262091c56f0b7605047e640838106415413a921d041e0894115812306122d845cf907906920d341a8826d043a2134116822516c204bc1a8821d0456170c136800d041e09c42a082990536300417791a505b22442177cf870a0a252a138c00d0b862a1c3488679067a0c9c22a421d861a22d2091c37f001a487403e82250456087413a814b17562e7c1778123060e0a2c19286910cf209c42de85530d420cf2138c07d041207b42b78a8716523b847ba82710e610c96006807d0f76100403e82ef06f20c34192884f12f64c044c04379922e22d498b8982867b1ad42bf8970860f48741158275044a087400685c306f201f4200807d05de0c1c19e826d10e21a422e1c6890b5a31d22dec53b1386194a193c6a1064e167411e413d827a304a22acbd714fe1a82193c5bf02821a84849867d064d0de6348866b0fa62cf2197c67d0cfe0c9e33d8ae8861b22b487e88a885df23dc48090fd11e509d634b851f01071a5c1bc832701060cbc59d822506f20c9c065800d01060cbc22a8b3b045a041c0678a1d25b20334082830d24f21eec348866f0cd60c8c5d582750e6a0bba2c4c4111f9d115e20b84131f950bbe20582ef0a8e12647c9853d0aee185c22d8a5d176a36fc7e8445586122d845cf8c4286f30de434b440191ce238c98f88e885ef037417b87c887a73f7c7b986091fe10de61bf832f243e32241868547061a1eec90f832f0d2219bc190822b029600d420483791236248c48c939312390de62c88c7c866320cc418831d0b3a16f436a83c115be2b0c1a98b48865f1514186431f864e4b6408282ae861b0c349a9431d906217cc41942ef85de3e5c7c784171f250bbe41888330be60bba17bc0dd01960bf2174cc45122100365e2800c833b37842e18f7b247a0f0c607414197d607fa085c1b71d410036006830b065e4152006c32f06fe0cbc0069219033a0cbc00689a1243206fc17c810a801b0cbc0a0800d033a0e620aec43504d105060068cbb063a08ac0a0814b023e057465d821d065e0cc41c983790e9a41b4260834c82bb0cbc41341418a1648e209ecad51806301c5fd400d8bda32ec112822b05d20bdc0a0813d0f8a0c7c10683d308020574071923919760c2c1fe8225041a1154116832f104e1a443368543076a418c218800d24820d4462a8c1d08ae17c465a445792fe43f44aa400d9976096c197819d001910060b7836a863f05042a1832f1976050409e927b0802115c1978cbb045608b4413820f01be07844f3835118aa2fac30c8c5d065e1a44831854f08be0c7a22bd13f24811006197869120c62aea0a0ccbb05ee0ba412d85ed045a0cbc185838121ca2f7c32e8123023e050422b901106d60d441c783690ef6129c20084ab0a7631549ba8691084e19e462585888e4f43f44bc4589950e32e48148d4d1d6a375c781903108ce469a22bc14117be0cbc413872708190dae1b59010828332ec2f68bdf0cba0874197822b0282096c116830b08ae1bbc2b793ab0f8615042c4445799760874197822b0bda2f7c0a0865d023e048c112822d05ee2f845db901106a20da465e84570a7532f63488679104e2aec62a8c4b97d630746258cb592f2320687e8952989717c4350897e983b25a42f8896a97d72fac61b85f1183930de11e8c4b0aaa30da5f5cc650be22faa632c23d18b531564ac898521fa25ba5f0c32f197617b45ef86910cd6209c32e811f024608b493d87270c2e331429d8be0983b30744bc4be1a4f6083c543831f18b92f7e91c8cbb045600d4285814a967b0a1430b4b37a5420e9422a84e10871296e9508a5a9653227444f88ad11562c4c45a4acb8aaa2f42193d277010e014c19349fd96522b2c5ef89fd109e2f82516cb3d1459288e57e8b3718a6288c9558c54967b2cf45844c0b98160ef45ef4b3d98d22cf463247278e4e41b44f3419983320d2240ac5271a81204e40988151c510c2e185854906164dd45c9c54d0a45) (ReplayFast.packedGroup 6 0x411c23b853f24610bbe2d691f520ca4d42111c67f0655080e28a8e7e840310644ec417982261e02031c6530132128491085a72426473c96783a500c605e41118201239e484c03185a70405088e111836484070bbc187820285df087c27b420384060c4a100d221239e05e490985a700c60e9404c820114c23142100d221239e12849679213043e2cfc5108655139a49ea0bcc2012442169c8e79213043e12849678099167e05e48a08b710ca905e60bc87d3098d080691091cf09424b3c2d3816f8a7e154202fc06d0122125436d405b8be20f22008c54f0aea1c2c1e7820100be016c33a85430aea1a2c8ba8023012e0bbc32984c702de00441a486730c290f3e2a485750d16473c1e7854305de4892349cb8d23c23012345c20d16c915d62a485748ceb49ec32a45758a9a1adc9a942358aea104c2108cd084030804006823488a7187c229465d9352101214ec2d9053919462a18a648c6f11b482984628bdf03c415a8b108bdb106c2fe45e5891a119c88945e38822178a2efc0f9214a449c147846517e517363a38f208b871b9c39d851509361fec05745bf837e070494845b392e2237c1ae890c8b1348dc4a844f5a11613d47ab45759dc6106c66741e9a356102c74581e88ad341cc2884535833a05fc8a84501819a471211dc40b0812033c11d44f1925625fc1f9895a89cf00cc00f8234899b3cdc24d8f3e88b321b43f986270989115e4258efd1e0e191c7664455910e24bc496932f11790c7e4d6831f139105260a492d684d71af455a898904d50c1e1838afa88830a547b1442d894e1852212c5590cfa4e3c90386a0880316142be92530d690ffe98688c5103e22f21dac21707690ff69a188ca810327d404043d381d246ca1dad2b50b7d042e1da810b1c990ed60d781b31cc508ce1198ad087633f642ed8f4884670a0c11943af8b5a02b21d4c2d90bdd0e9e292904e872f16745ac4391926a25141de892281072c9c041438b963242721c1c67d0e39046e034811a80f30b143ad404b809601e21bfd3db0761029e07680a686f3402c894436390ae22321afc32709320fcc418413183ee04c46e7434d81962db219ec85325290a9602d82a4815b1a2c95b86a90bca0734056420b84161e12199c10d09b900365e2800c866317dc614432585b2285a191c38b1dc90c867ab8ba921150c7e25b84b313610c6e6bf8de700090c2612f8bda860b0b4435442f78b6a0bbe212865285370aec20d8c8c83072d6c0c1828b838e1ab213dcaeb124109c61d7861484831aa435386530f861952116c59d0bbd08ae1278c22844b0d7c3f6881a843b150c82741ffa2a20e440cec0dd050e1fda006c333001906669288c4303920d220a9c18d1b3d05167458652824700840f240d9a4ee096c5e3408392361e444914037886a0792006c0830a92020c00690e9061205145b080d902a608342d985430c2a110c1d8867903320d4454380370d42256c81d8966806f250c3f7895c80530384636400d81060034104802901b2025c00e802d0132009430c807d15de1f2a014c029024600dc0ce822505e20c149568262833b00a409181ff010600dc2a6800d0412067428186910cde19e43448321064604bc7cc820f043a08ac4c59099185e30c494b8c32845708ac116862d127908b684c8bce84572f8c4ff8b2b159a213c5f3421d867a1a842a18a8c83ff0f3c826419d810600342a686910cde0d8c1914037804600d401b8619033a054c11282f104f627b41258262833b2dac32a41238246020a09ecff71fb6106c69041238d224d4c3378bfc80530de401b8123027a07fc0148225045500a601b812307460ebc56e813d03fe0034041839707fa185410e803104120a2c0ce8a2d144627f425a822d005209042168bf31f9613346e0422d95de28ac328419d801a082409183af07462b7401b813d03fe020c1cb83fd0c2a0874145819d005208b2120c44105ee31243bd87c8845b0f4c61c85f112f500a6217842b05ee15d42a181411fc23f9c7fa8d1d1f9a190c014422b84560c820cec00d0a9a0e5c1048fcf1fc608b45f7866f0642083c0ce422d885e10ac0f28fe9041e119c7bd422b8cde07942178bee843b003403e41ff827a048c1d783a315ba020c2a6800d072e00dc115821d03fe089412041ff84120a2c116854303fd08b61168271145a17d45148c6084e3136c2fb85f317ca0c6c62c84b11f9508b67e78ff715de302c506934b06490876006821c8457048c1d78083072e185209ec12301060ffc2004123806e0a6c09e822d0246054c112866f03ca10d45f74123824608b401b822b001a0824145827100fa3fbc7f883d31faa174c4bd4271806a00dc14d8031027a0f640918083045a0edc2a6800d0b9a07941078271235e0c8c1d3812f0cf2150c282837f106e0c92138c833239220c2116c13d07524d4209ec083045609c4190800d02a60bbc091854d045a0c8c097820f066204f48ed83b4863b17542e98f44827b00dc011803109ce0e0c280813d1412469450742ef8b5e20a42f2429ba43e020c5c5822b0106153429186930cda19ac1da42718cea32920ffc20909b62ed40ff8feb1fa23de413882ef141a119c59189f68457048c1d983a526a208ac14d8085063e0d3418e44538be21cca18fc3a514b610e422984e0863b0e941d9935104560a6c90f803502be)) (q (ReplayFast.packedGroup 6 0x96c50940fb801a0532064c46d0ac22da2042c5251e41002e05e8f428007123479c40019e7a043479d80e500063cdc07d8d9d00020414798800b1e6a11b47a08649001f178c3ab90e10e46118a005c001086a041479886b7021a3cec7a086490a2d000607d8d9d021a3cec0018f37091e000406780cd018e33ac0648ebd10ca3cc400780fb19d6367435b8085000203ec6ce810d1e7611b479a80c7019e03340018f3701923af44328f310d6e1d5c00584b50cae0574494400b821a3cec0018f37091e1adc00540c99b3a33ac01e810d1e76123c35b80e5039e0ab408786d10dee1c043a5875705a6201436080c91e6a03f425c83e508ca11a408fce9527123ce207ec08b021a3cec247806d01ca15e4837852501fa11a479c85391d2a06240d381db02d61dc41aa838481fb03940658e71014a20ac08f40c9900a1b0c38486c10e7600f4236880f1ce2426406440fb8d6e03ec07e8ceb1d7a446c0868f3b0002000c79b80fd1d7a03fc798848f0d6e039406786c10d921b2c3b7872b0eba18ac25f85791e8243c479980d30d323d0c391863c8c5703fc798810d0f023cea001c62b00063672315c0011e8244ac79a86b7021a3cec072846d0cb23cc40828ceb0c560f3e7a18493079d1966000912b1e6a043479d846d1e821adc16986490a2e10bc675800f0c6f124c7a145178cb224a2007c6b7021a3cec0728f41100a19248e540018002043479d8f3f0af63af4081810904d1000679f80011e6e000c6ce810d1e76124435b80e51e86145c798810519d6003c79c8469097218ae1568756801f3d0c28b8f31020a33ac0848ebd00da1adc0868f3b001e18ac38e90d08c57145c79881091d7a06b40828ceb021a3cec24886b701ca033c314862b0c6e3cd415687570ec212e42b284650a4a4b3a156c6b70109003e75e808b021a3cec35b800f0d820ab228bc08b00da043479d84910d6e039415c85170ea61dc44d381b70d151e063248f40800703fc07d8268800300040018d9d01fe1d6a001cf3f0002000c67581050eb73cc4399c2b91e851c763ab80858d8a2012001c10d1e76124435b80e5019e000c365875d0109000e35b88048003043479d8f3f09221adc0008d9d01f603fc07e8f31001633ac75e810d1e761adc0728002814f494474a400380ce1d5c3a986c5001e000c03d4001821a3cec79f84910d6e0394067808b0002396403481b70ee21d4c042c4b908da3cd47358f3c8003043479d8f3f09221adc07280cf019a031c0008ebd020631cc6758f31007a01ec365875d0017264c7a040018116043479d8f3f09221adc066871d0e8e003c0338001001633ac0828f31010a3ce423480a708960a3c14b82930c063c249068f28810b019c675808520c91c7635b810d1e7603943608753097211b42348f351e724194214933919d51ade35b8f3c823f382408f8f388d6f043479d80cf0d6e3d0420e8e6b1e691af60c690b518991ade0868f3b1e6e105c7a046a38db21a560d381a90d173a542b6d2511cb113d66758f370903106c7a043dd88423d0208fc18503123a5408f87b6821b041c0868268855b2014675428d9286075c44441f1a5723d5c84584f50bd215b4932842f04c902a62df81f0802f08a42e7868b07ba4bd433989eb242608849b2854f10b230ec14785b70a8e02a42408487055a0a34043800d029a07b41dd86a30d2a21b442380168d4705340f684c505d2005e6f88dff1be6323c7008423002d1a5613693af029a07b488287311c0237c46ff8df3191e17d400b468b85da121c157427da1ea083c1c2827d233519c607791928b973f146538e668aeb1e6448d44fb84b21a5a16bc51f129213ec1db82d70d2219ac2e389750786140c49c42d7866a244c16b89830a4225b44ab90fd06ba239227dc51f129241f44ab42d78f962c9214cc8df11ae12d4473426f927a261425a8970842314e490240c58da6125c04880e91b2a03140ed821104de0b5c14c4499894a2ef21fec6710ce604b2118c50d1795081e24c865a82fb231c467817d119900be118802f001a1a2a017c207066a00340178025049e08dc27d83fd1532293c51d8a430d063c3a1fec00d049e0cd4118921307fa15d451b9379149115d633d800d0462093c90983fd005e081c19a802509f601f434f44fba11a0eec33983110b9512662e78431245d00be129824f001a00bc27d86950aea126234ac24f04a60cd4103802f09f6095c006908d2426232c12582d101c2102c34a88c90bea22ea27dc00d09f617242e7865b0b5642041ed8501049513ee27d88ba805f094c017800d0aea195424c45758aea295c2f88a548aeb17dc2fa8a8e89332a4c2ba8928805f093c2e782530caa093c19a8207005e092c07080cd05a2003490988cb207a095c2e4866b0b521a3c2038695093231dc29144998ce600bc1689213119640f41a386a30bea29644eb8a3d0932490a351ca9913ba20c49218a408d2b2a7451c8a4d152e24a4316835d02791a2e46388c90be223322bac5f70be62a5a27dc8c90be6231a103d08b05a215d434384e5040e14f427d4575a1160b4400683350aea1a1c10392b91726147c2a184fa8aeb231445c84f7854e297a047c08f238d131e1f684c704aa096c3918f1d1e82313c7e344c79a26174c68843cf8c8612ea1b2c5250add098613091a4862748942d38653239e) (ReplayFast.packedGroup 6 0x1b0c37986cf014605a20b9c0271c123a540c58ceb1e6a474479d8f3d16963cdc6fa839d100a3d04360873b02e63d0a051c0271c12062c00081b303623cfc79984a9140e1f4405142c7804e382472c81a9018a0b1c2328e71193a1b343a38f3d086e442c4158f37104e3a2a163ce59018a06a40138e0920923cd42358c9d1e7a15e421b821d800246645648f88818b06a40138e09022601a40c680e9008a02440008c4d0d7a1ba437590690af21b3c37187011ce204ec09c846508d613f479a805708660f8c564839b1e7e031435c41d188f60b1c6ce86d10da61b3c04580e90dca1bac381821d1d2a2a440e8421d81d2009c704818d067210dc7378d2e83a308740e3853903a1087679b806d004e38240008f3f099a06b40c486d916a20ac472c81c3168d07ae79b84a1000208741678ceb086e439c26e8f3f03d636742a4898c859f087479b80271c1201dc07782310d821b1c39d8703059e06140c68d9d21be1fa429c8df51e7e170c2b642cf859e3cd47a087791e850ce62bc858b03ba06b479f42cf894200041d284310422137479f857900e108c6013886b1c1108760138e091d2a04540c381a7059e33ac01f80ef043a1c0437f86c50dea01ec0b482311be9087679b82cf19d603bc0138e09007e3a540d381870942110c00081dd0af21374207843100f620b479a86c10d8a40ec39d86e7043a055c8db8e5903961332167c4a1000210dc71b42c7804e3824232847b054739c46ce421d80022d1c25080271c121bdc8b2821d1e621b5c1658338843b009c7048115034e1bdc0b4852500022d1c7a1821d1e660b3c79e82a31e6e0eac215907724c216b48f042a3834e0234036849d017908c62929046843b03d489d41f3822614542b380ae83d715e40f58ebd0b2e3cf20f5c08b093601b40138e09000206b4074818d232607741588701168e1bac0e18e590a2a2d420c4c5150ad90166000818903d6015c02c41eb83120e8c2bc8f3b004e3824675803f01e607cc202848b1e82108c8c481ea83e7109c79e41eb808612fa0ddc0271c12072c0e081c71cb23af474a81870ab506262bc8f3b004e382479a8f3d037606940f58ceb277a03cc36387030312124479f858d038e3af474a818703b906267a08f3b19d64ef4365875d0af2107c889899308ca11b479881891b3907ae06f800118fd06ee79e8f350af23cec0dd858d1e7e12440de8ceb085e209c11d41bd883e4ef407986cb0eba12fc0218f4083773cf479a85791e763af40dd8ceb02da3ce429090648377009c2179065037639640c99251095600b20ddcf351e763ce4233848d012203dc2bc80271c1201a40d48c9d1b3a2adc0c2855b23261bfc38287490eba204425e86251e85068696c8d9c83374c8c72c4193885e46d20b6d3bd13ea1792021c6431e85009e01385450085052e254920525a211946ce80ed097103ee9a48f3a8087010c07d410fa09233aa001c46508fa000c25c403d81ce201401e86c71e7e1c0c03840a39e52028c79840598852021a021c549004f009c021847900b101d640280e7221d01667a08027008601646ce8075021e3cd4163840f043a3cdc1ce8f3d0fd633ac40286c10e7649547a1405980b2009a021cf3900863cf20a1c0ef0e4647ca021c027058e10ac79b810f1e6a1fac67580431e82103c08e86c10e76047e3919346823b01fc675410f804e0b1c2188f3c804f009c79e403d81ee00f440286c30d8e1b3c38180a524d60f94232811e810303dc0404085895606440e38f39010a15c202dd16f19d5009e79d82c7081e0a8c000805b1d7a043c67580271e6e00340a69305030a047472c81431e7e21542a1856e828703dc2bd85c30dfa156a087c075021e3cd40c291d103423672087cebd00ea050c72c800d021d050e16384271e6e10d467580f7081e157c28a8f3f10aa31e42b785250352061437c87032732206474a838102ea0dec03e8f3280eb0a8c07d405b9e760b1c20782a30002016c79a8061086a109c6758f370286456c0a581f31e7e044472c851500ea02ba0a1cf41004a3cec67580f31e6e06140cd81931b3a3a5401e88050d821b0c37986cf014a49ac2328f39074a4b040a18231021e044472c81af0b8605a49c38f3e80b70b1c20782a3000205b467580271e6e3d04006839d091e05340c2819b1b3a01242368b69021a03e436884630e6e016a0b6c2a30002019c07993bd0d821b9c37983c522b605340f681eb1e7e06940de81bb037e124472c8e9506d63ccc0ab8119217a269c1b088f70aaa05b21e2c185033647446ce43558d8a44547a042c79e7a0a8c29140f9873a1cf487087090eae3b14784825b1e6203e432485e2855b4e844a742a38a163cf2133d1391009076e21b927703b6165c5c941db8b2e07ac0f68def11290626152826682d7067c75e415d8fa209a20adc1611cb1043e08e8230821b03b440080a4820b10747a0404f82b6396200ccf4100021194059828f009e096c94280191e123ca41e183c503f21c1a027cf411e62098c32485df05462e8a00cc25b250a3c24794804f0b7607e400c40c988da1782016c00102be007c043842f1e6e01b421b8f3b091e03dc7a0840f006a00b401980fd1e6a3a547048115030e069c79f857b0192367408290db1e65041604683511cee42e47988f29058e0a849ea8ad1050903f621a8057170e))) (q (q (ReplayFast.packedGroup 6 0x16600080c1094a009c7048f35009a006479c80751e6e12541d0800f014a010c361807b19d601b404886950db20ac407c8e5909ba11946ce818d058e153c3ed805881f3072c86a40c180323ce403a8f37092a0e840078f35014a010c3aa808507ee01b40488f3b01ee202c35186291e85029679a800f00323ce403a8f37092a009c70485790b163cec07b846702da12e467587550d9e39c40d04085801e006479c80751e6e0e8424a873d21c21d5c02185790b163cec07b84670971010e3848749004e382402680191e7200040408f3b094a1374232804308910206384874908ce3c84021c3c90a4a16dc3cf856e801f003c20780191e7201d479b83a1092a009c7048431086a3cec6758f4101ee00fc03d86c10e760302007c0191e7201d479b84951e6a003c21b8ceb02863d02007c0751e6a006479c8f3b08ce03dc79b8f410086003a03ac0191e7202440138e09000244ac79a804d073e01a479d80f7091a119c03a840f085e33ac7a0816d277a4c2c2bc86c10d9616ec37987470eba3c242258085136a180c74a8f31053e04540d39165222e2ccc1398f2880eb209c8d540698956162c21584dd0a820b8a00cc0271c123cf400c8ebd00d236740c68015169601a46ce80191d7a009c704818d002a029479a804d1e7a07ac23281d119d637d403a406988fe006475e80a51e6a009c704800100d23cec07b80f901be122c25384a91e6e3cfc0a58f43082206b42bd81dd030a061c4c680b11d2a33ac00f93bd23e602040bf86c121a214943af86270ac903e60ad80691e76006475e8f3d004e382407c815d1e6e413c83292c50a4a10bc74a882d19d505760ad8f3d0b0e05746758bf3051e26340c2805100d23cec247806d02b6006475e80f7004e38240c88e95011a04540d385430ae2073479990b91e524a147a18f31058a191c170415d80d23cec0528f3502b6154c00c8ebd004e382422193bd0d821cec379880f02ba15e40c88e95022a069c0c3903902d105760348f3b014a3cd49de86c70e06123c036815b00323af407b8099004e382400081bb01c60ac40ae8e950a7208442bb845f006a008c1d98183242a02ca0aec08d034e061c338415b80323af40348f3b01ee3cfc24881ad0af6052c0ee8185131a33ac79d80a5037a3cd20a5c0a51e6a3cf438086c5277a33ac0a58c871e6d052e37e80f9014a3cd438086c5277a33ac8708f3f00323af479e8027101e06242e1802d805a396207cc0a51e6a103c20890651e6d01a600c8ebd1e7a2d2c0f54019804e38240528f35009a3cf40348d9d0032128423d87e70c463cdc20784371e823d0c3bc93c719d500660528f350132000479d801919d6019c07993bd0d8203e479b84a70296038c123801b037e3cfc74a8f330922269c1628f428297026479d801901f23cdc25381611cb2029479a8ceb277a1b1406e8f3b19d603cc033800102ba3ccc0da82690c6e1b5c15e8f2881f303e40ad411d88ca4a1207cc48f1e7a013c0528f35003233ac9de86c10dce1b140798067000202bc79f858d0322091c74a82b1011a06bc36d404f804e38240888113009d00660348d9d014a3cd479e800100a2021c207842f1e6e3d041ce848f003203e4060c72307ed006679e800100d236740288087085e3cdc24780a51e6a0e74036840f004e382423281951d2a023408a8019036606bc0cd8f3e80d300040138f3d014a38240348e95031600540ed817280d3029479a8f3d004e38248f58e590226030479f8069023a3cdc26680af0a2a1bc43a291b70273104c7a0411d96963cf2034cf3d23d639640608f3f036e009c704811300d2022c0528f35009a000479d80ed0272124479b84a720ca006c207842f0562428c08e41398822123c064c0af0a2a1bc43a291b6814b3cf40138e09014a36741b58f3701923cec00a80ed031a062c75e8e9520ae33ac59089d90d8247ac72c85c301823cfa064cf3d06d612842188360814b0174000847d016202942a192d0814b04e479e80c9081e10c479d80a506d63cdc67580f300b61dcc2478f4100ba000423e80b109523cfc2a18f430e4617a49958643047a180c31a413980ba000423e810d8a9202c2064c05d000211f405883a50a9a0f8a052c00101fa3cf2051c115030e32848b2409b883600f69a48f36802b009c70480c91e7a3cec07680271c1201140528ceb002a3ce48b5926a802b029467580151e7603b40138e09008a026c1b58f371642080403a86c10d861b2c37386f30dc61d7409d803d1d7a04340518f3f015e056a051c02701da026c1b58f3704021b2c3ae848f074a02642c6814b0322028a086c36b1e6e12d41bd857e807b3cec0138e09002a0edc167803d1e7e15e40c88dc70ffe3a52052c39b0029016603480271c12011400080a50e7e059c1588bbd1e65005679d8f35020a3cec79a8b690da21b948e88ceb004e38240228f3d002a13f41d58139021a3cdc21780590a4504365b486d10e6e4384366846d011601b4086839d08c60f24357821323490eae0138e090193044c08a868a802b2da436886e501da011406480150275028e29280a31d290436247810c85c746ac25582e30ae10436236841102190e6e00080fc86f743442e1815b1d790dae21390648673165c19c8ebc86c311dc0f586231d790b3e0138e09031a15ec01e40a3804e38240c581150d82) (ReplayFast.packedGroup 6 0x3cfc24080271c1200fc00c8f391e6e0e8424a802d1e7603cc03d86c10d961cec3a3875d268e112c25d861f1e8500b60018ebd1e6e006479c905b0a4a3d04415874b21c2047a005c0271c12396408980191e723cdc24a80031d7a0004232800b1e7600b479a846b1b3a024c0628df501923cfc252858f0f9a138482c8651137d00f63a0874520d21b2c05c8b50805b39640058f3b08ca3cdc0168d9d00063af401e8ceb20ae3cf201ecf3d00323ce40018ebd0862165c10e848104cd00b60058f3b00063af40cf87e88017119400c8f3900063af423484671b3a3cd40cf87c6800700f40428d9d0006002c033809a8017002c01e8f3b0af603dc00c8f39092e06b404880432326061401e80851b3a00b479a800113c5010e7a182b91e6200f40428d9d005a3cd402e82bf1e52121c942402d800600f40428d9d00163cec2bd80191e72125c0d680271c120e7c233816d19d60414006804d01ee12e43ab87590e6e1c0c1e381dd026a061455b8a528007002c01e8f3b0af6006479c802d1e6e000c79a816d19d610bc79e402d881e00b479a800380063cf2016c0191e720e84005803d1e7615ec07b849708ce05b425c8ceb0eae00b487080728007103c01e80851b3a002c79d857b01ee06b4000843500b61c043ab800303b900f600581ad00323ce40138e09007a3cd402680511e7a010c2078437085633ac79b80ef00f61b1402f40439e7a014401e8f35001606b400c8f39004e3824052804300b23674074846b1ce201d436886cd0d9e1554375812500da31340338f371cb233ac25181c30325016679e803d01823cdc02c8f511be9016602880271c1200f479a804d001606b400c8f3900b2017c87086c501f9010e021805100323ce401e8f35073e009c704804d0016125c0d680f91b3a030479b805900be01b487086c50e9211241de80fd80f644b40168cea8183000406040f9873e11ac73884d5089103068cf8023090a02fe086919880db014400c8f390016125c0d6809100da016436c40a58086006479c803d1e6a0e7c00580271c123a5429387ff0df61d441fc846b077a3674416809ba5b233aa021c0271c1200f479a804d0016006479c80431d2a04540c38527013604ea03ac46b1939010e79e85911e7a014400c8f39007a3cd41cf80271c1201340058497035a0244000804309b6138c23284a31e6e01b402c86db0db21cdc36783c71ce237d47a88d9c80b33cf407480ef1b3a3d446754043807a3cd400c8f39004e382402181c3101239640898059090a3672021c051007a3cd400c8f390016125c0d68091014a01d405f80c1008633ac03383550db5010e0218d9d018b3d4479e40c181ea074c0ea8f3105f22d5a05fc0a5007a01d4444404380a200f479a80191e72002c24b81ad0122009c70480e9031a11ac3c1804280eb3cd400c8f39004e3824000853f02fe152c00f8111016201d2052c0bf0a9a029205fc051004e382401e8f35009a006479c800b092e06b40488ceb01de445a052cf3d007a3cd400c8f39014a130c7a88d9d08d624b2052c0011c4d026e3d287fe80a3026c6758051014a0004016863b1e6d00b60058553004e062428a802d1e79026e05d803d1e6a006479c800b092e030404d80bf1e6d030601e8f3507ba00f479e80bb004e382479a804d0016000403d86c70e06030479b84a3018a0ce42a28185001a15d2062c72f09b9030605d80191e72125c1f680bfa3e6029e3918f4080a302ec01e8f3500a233ac05383dd1239029e0138e09007a3cd402680191e72002c24b840f00f61b0439d91b71e6e026e2158f3c80a3014479482bf1e8501460288e590e663cc4158803d1e6a006479c80271c12025c7a182c51e6607243bd8f371e7a3d446ce846b1e8239c48fe877880a302fc15880191e7200f479a839f004e3824026800b092e06b40488113189a46743748749013633ac0628d9d0eb601440fa80191e72096c78481f91e520a84942828708ca180c22540a5886e3cf204dd0690d8e08c201ec03d209233ac04d8f40807b02940538e95012a00f40e1810f00323ce40058497035a009c704800100ce00fc077807b0d821b1c39d8747024a1c0c15881dd01c6128c7a18f37074244b49a385550c5e113a01ec00b004e382472c904919d600fc077807b0d82170c01e40a78016006479c80271c12149c416810e814b009c7048185031a1fa46ce407580b23672005c00b1e79000e0c280031ca101662358c9480874f2c36c400fa1e20adc392400b80163cfc03a8f37001e04e479a400f9e7e000400580751e6e03f42408cea80173cfc00780271c120004021805919d600fc077807b0d861b3c00584a50b16137423284830545002e0138e091e7e0164675803f01de01ec365875d0d821b1402180751e6e3cec0428d9d00ba029472c81a90015029679f8043010a367402e8f3b00ea3cdc0138e0900b233ac01f80ef00f61b04365875d0d8a002c0d380a68017006479c849507421cec1fb806d01221dc40058f311e86023c3148f29023a12ea042c0271c12063400a4059800203f4021c0191e7201d479b83a1092a3cd404283f7008603bc07a84c71e61010e06084a500323ce403a8f37092a0e840078f35014a010c37f86e9004e3824036809100021a5436c82b101f23964089815500b2024c0718499038e3ccc74a835b21d9)) (q (ReplayFast.packedGroup 6 0x26c047891d08360ab44aa85d719e1031604780d907e61c2c05f800d01890366385800d0a9215d2060c0d9124a249c2d185d30c15026e04783ed0a8e0214057932b0e16051c04d8579017e03042a280e701ee03a407d80d901f240a207dc3f312f6258449b9147088a03e628a8e7c81d303a448e40f7a0f6057a074c2ad12aa255c8148ef91cfa0fc40d6932103e5039e83d932b1c7a057c6ed82ac81b715d426283f32769023e2a38085015e4cac047870b017e051480980c11c720ab42a2800d076e15248828455088a41f44a040bf8a8e02fa047c5470e16023c05fd1670a3a2d52047c02500e2172410780af014a1c2c0a38547013602140a280c10a8a02fc83d93c3001a036c2cc8bc90d1e13242a489e30cde15d4047829b030214d413c865481b71c2c0a280db00e2172412c873481b702942a38085015e4cac38586971f4e03642c8824281830034053c549014d02fe052870b028a151c04280af265638c464b80d90846036c71a40718a8e02bc385908120f6057c05f80af2102151c339870b0cd6478c02e868f0b52306c2d287430b8a02940a3809b010a15e40608071000a039c0748c9f1916145407985d3194503ce61a8c1f088a2f32074c5b70c821fd2073cc9701b2108c06dc5911c6501c62bc80850136151c0a380a50b56169405785c50e161d0c33585a92102306c33991e30076017405f80c1001a41ec2db8070818b15242624071855a036403880c507e625ec4b08445126d03166418cd1195a33840c681a923620a3c14a8a6719f501c604886410192031420d807101ce21740c2818d10ae44146e8844701b5039e0a98d9681b706a420d886b10ba430c36086c7030a0a6c0c686e70e0605fc0e28dbd02f20d6c0ef40719aea063443586c51cf21c0403840d9923e249c2228918818b032406280db01b21fd472940db8fea3bc206cc091092e14540db8eb7222e457415886c10d921b9c3b181790bf235241258ebe818b36440628d8a819321a407780e71b22031628a8d7281830ab44f08ddb01823c0c6eb8e83018a3c9a060c873018214546e98ef31e4a03160c6885c818335dc72a8e57031a32ca05fc70b0cd6003405790810a8e19cc8f1805d007641ec2d48c1b0b4a1d0c042932b014a051c04d85b70af236340af80bf1c7a40a477c90131baa39f443980c0817f363432080c50192061405f841b1dd638c40c68dca8193032420d89d90f121802064ceeb1b3e39ca062cd8d19a634fc64c8d31190a32bc0d680c18a2a1af2057c5c70cd61a3c2c880ae817f05342ba80050f16326205cc8bd0e3e235a057c70b0b8e003484080850a8e0b7495381450b9e029432d85490e420a940a6857510262462053c54502990296385854701b217242e785a900ae15141f1409b8b2a194a042c5470109023e43f871f10f9021638592250b4e171c2a28550810319d4510407f96fa195203dc03302f501d6391886e80e70da41a3406d837e2ab48f787c880d3473c106405f8cfa1564274938f21324df434e86a1035603dc24982c5101a146202dc8cd00b301649968687213e015202cc54705f2015646288b90a9e13da028cbd31135013e1ae88b6809b16942e38e6b0e2d009e7ab85530d0e2eec4638027117622fc02680db11860cc446684cf133a22f2026c52322cd009e4ef88c1118a009c2bf40438a9e4cfc43e403d918e30ec464402d918200b446088c5119e4c349be881f095a194c466402d918a297c013c8bf054e2e544628dc70aaa40ec2be84670033153c45e40158b4618b4306400b866a4d4a001c0d1038e0ff401c40019e7a0004207801519d6002c00c8f390856109c79d8f411e6a03cc9de84670d961d741e740018016000401e8f3b0006009c79f80691e79000e0018f35002a0f746754027804e382400a8ceb007e01fc48e80191e72125c01680031e6a0e7c0138e09002a33ac01f86c10d861d1c38483c9089216dc2b18ac0805b00f479d800b005a101401180031e6a006479c800108ca11ac05f8d9c807b006479c80031e6a0e7c0138e09002a33ac01f80f3083e4ef40b6846726161b0436185790b6e1d1c040879f1e4221d479f402d80063cd400a8ceb0016006479c84a309563cec79f841f277a05b448e86c10aaa1732001c00b074600b42028a1500063af40278161001612ac79f801519d64d2479d80f31e86122c2e880271c1200fc00c8f39012239640db8043007a3cc415c9116808706dc00a8ceb01e63d0c03380191e7202440138e091e52378c04782bf0d8a4b2436c8b0d0eca1d2431f86390ac612cc226403d801612ac79f8e59036e005467580f31e86037c070806700063af400c8f39012200f436086c50de60154799838f02560dd46648e94807b005467580f3004e382401f915c805b002c07d8f41002a33ac211891c802b3cf400a8f3b0016000c75e8019085e415c96c8f35174a12240828918802b000c75e800103b63cf2005c0031d7a058479b80031d7a000472c802d0016145479f8f3d22b606140b580031d7a00046ce81db0029002e00c8f391e6e3964005803d0742125405383fa807b009c704811300323ce41d084950e7a1d043a49069089602bc0ab93bf0c063cfc74a8f331bc60bd490083450d4a082a016ce591e6e006479c80271c1233ac01f802d09ea00f4896402d99d6002c72c8f370a2a) (ReplayFast.packedGroup 6 0x23c4006802d11a20c0498d888111e613a4544811d8a9e23ba08ac5530ab24adc4804113822623e408a88ff06762404479811d01ee1c2c50588f6823b103c2f982ef11f5045608988f911e217dc2f880f711f6420c4ef8115120221541d7822b03e1045647d89df11ee420c475879501e623ca089c00d005a04a446841118222150c47a4111a54a23ca087c579021e044447c88ef0b3e4aa4478853f11ea23cc5369146822300b40878111126a271c45282d50225044608781111122167c95488890a7e2234589887e8223043c08893b10cc604544a990ab088a14fc46e41118c5a044408a88e10b3e37ec07b916911c5045601681150b3e4aa446c4115a6e62512088cb1307061684303811112a64aa449f41118a7e253a087c10f041e1a64301811102260b7c08a931921a504563318958822724ec598892e822300b4087820f2632044408989370c5a4ec446b4113841e4c6408988930c5a198c4454113841e0c0c32985cf245e12b421883b701ee11d4551818d0631044644088ef263223ec2e7862d02a20edc47a92e30a7e23c2087c02d020a43d447f82df11dd041601690f501fb282c47940f981ee03e418a85470a92151429e8b27102e229c9ae88aa81f315142a485b701ee0bcc07c83e105e2196c26c859122ce07a460292d9059a021a07cc2f1265903de07c892701f624a407b8313124503de006802d01ee03ec494800d005a085c16a88a281f7235407d83352106249407e88a3014e0bb4130892281fb03ec8418925061600b407c8927149604a449140fb9206235407d892b01fa4c0449240fd9206003401688d501f624ac07e8923130e228c70182d301f2249c0828a631cf504162e88903001a00b446a80fb12560d74701830101f223b438f8a6f0eee088a07ec0f90252249a07dc8d5001a00b407c892702521e7a07cc7a101fa24ac07c8b25125103e607e892b01f203ec30f8bbb124903ee46a800d005a298c07c80fd12561a1c08280fb114630ec110830481f703e4562800d005a03e407d854f0b9e27ac44283b725c6246a07dc8d501f6240c006802d021e14f448f93d91239043e320827b0c9d041608280fb120603f44958687021b29cc354410581fa24ac42a80fb12060b4c16c826511464b649a640fd81f6240c46a80fd16de24a207ec0fd01f2235407d890326f218b432a8d35124903f607c800d005a2354348866b14c6172207dc0f9001a00b484f83352106029c3378687124a228c46a892b123a168c31683010c1a23b407d80751d1646ac50a906504763efc7e28fa51f6e344c2ac816c81f708dc81e8c7b044503e63cf8923125603e407d833521060bcc49289290cf617c440e40fb8f3e24ac48180fb12522dbc46a40fb85aa03e6491800d005a228c10b80f78e3e2352062c35d1c060e1c16d80c481e7267c02f4059846a0162039cbbf00e503a60d7939881cf28841369036810b08a404240c586024de4978871f20fe127c0d692f28103020490940c18a120f82055cdfb077e166c1bc40a785da1acc11491bc814b1a2453487fc81371a2441c804c810b216417882070155016e02d89af1395016e2f985f5139d01667798ee9082a336202ac7f1062d0146028820d11f64bec468405191264bec43f404f801a00b600c90a100790066013803d1172006495c85210a9e026a013c0270a8e0062013c8bb007a006402d854f0149006601e802d118e009c00c88cc804f00f401688c7004e013a016c03d005a2334038804f86760162016c03d0c821a1c016838b09ca1bb445d84db04f62304637923f119100b645e804f007a215419a802d1171013e01e92b90d0e147404f88bf1176303446040438d12139201ec0c5119e039c45e803d118e0154027403d81ce22f446780c5119a00f402188bb010a226c02888c9210622e416c8a3080a3233c06288cd01ce22f445d84b30dc1010e01e80c5119a233c06089df0a42027c46492390cd6189c45c92f500a100f646780c5119a029c01e88bb25ea19ac04f8042814f0314466889b01d222ec2fa80a681d3031446680e911720b644678e03116d03a646780d90085039e07388ce818b233c06280e78a8e010a062c8cf018a015402140d98a4248e2062c0710085016602c80c18086233a02cc8cb118a016445e80c111864a9446040c18a86026c85088b8817f150c42c4043918a23045058699261a23144668043117602be25b857c814f1bb44644043919a02bc46088c50086231c9b780a6815f1a641ff4043918a233402788bd1182010c84180a793662322021c699261a231402188b8809f233446284b50b6e1a640be88c9014e420c02788b8814f230433e8699261a1a8202ac8c7117a23042a29393117d009e85080268033428400c8547004d0066343868f00aa23144f4801880ab22e405288bb0a3e00b402a88bc814b231443e92dd1171009e05288c911722e8401340a5814a11c445d40a58daa22f204dc4f71189023e3b5818e810b021401ec5f50bee00f2042c4b30dc2232461d88c7077e4ac446585ad06f101c629e870b017e151403885c9015e1c2c2a3824d018a021499580f70136023c05281470b6e190400680a701b2039c2fc87690e76030420d8c99193e1dfc64540e787e6030206cc91d0836326464885d701e5031603885c9049a1c2c05780a50a8e021499580c5017e)))) (q (q (q (ReplayFast.packedGroup 6 0x371c45580fb1119004695c80ff00e2148c2818011001a00b4472889d0d0e051c07dc20d01f6010a0a3c00d2572148c9e8814d18420f2a071c27709f2038a07fc68700e2020435486a7039a3d92062c2a501fe4a642e7408197da1a9a031c66b213d0046008922526ce473c1ed853f05ed00460068a2100c6484c008814c80c748949b392250b4e46a490985c70ca603140408655045e11dc25089cd1332072403140c58b8e411c329408b81160312007c08b001d017e045805e80f3022c03c40bd811602f2025c08b0095050e04591168237022c08d4141811642da09fc08b2371044e04592f28223022c3b3410b81161aea073d213041e039a069ca7d171102b601480d2804f3d5c34c8069081e009c0858c6f0d0e1a3c348825f015a17ac59a85090e4102b6343868f0b0e02b2085c82704a6044a013c00d005a042c541810b004e1c7c4f240278d3201a4013813f130e20942688111158d04fe84581cd1ead02b634c80ac8277071414541138d0e1772085c69905aa009a056c96700d2103c919409fa142259a013c965013e25040138069013e259c0068113015a257442b8549111902b603483c11345009e05680690702103c0068026815b02b4034809f17fe0f0450084fe815b013c485809f0b6e259c34380ad0276414459640ad80d24ccc4a7409f80d225944b3809f0226257204fcba112cd01a6034896512ce02b43cf8687213e1a1c84e809f129e257c49893931281027e343809f1216257452f81d70a9e2232056c91f010b4f2405680850b6902b634380ac81f70c0c19e40ad801a00b44b18071213a02b44a78961128213a434085a31c5a2372034c06912cd02162d391cf246a4b3a034c0fb123e1a1c84f890b001a01a44af8941129e42641b193930a9e24c2034c00d005a1a1c5ec800d00d2021446e83531c2609f44554069813e427c9eb810b025e0d8c0348a4507b205c41fe85c9041e1c7c46e410b9282477c84c8ae280d34bdc03440fb8cbe03ea081c293052e3c32024d23b027e050c1768049237a0aa2024c6910cd64bd4176920b24721ce408181430092209c42a82f3044e49dc128905d081e41542178001156247e41558543032e13042b781410916042c7c0902d1f59050e09f81472415012609f923b2472209c1c090571f46482c17681471b7601240a14147a5b241540cf91f882873e0c1478dbb02860b4410282510551050e081800114260ad482a90cf030a47e209fc82705da1f243a6824504d104ee5fc8337066a420c5fd91a51496083c50282ed0f7a48ec0df8855217e098a048c00d0e3e00b2046c69301ed022e09f80910276022c04687e10fc640ec3ee408d811a1e6c04592090f7d022e2a2800d027e022c3c3408d811a050c29e921b0f71050e04692390a3a1eaa09fc549011b04ec3df808d0f72442c3d9413b801a04ec2a18786827714fc045c02d0f56023404592168187169c2e38675244a030c0b74139943e0044510412ba1ea00b2056c5a5015904961c991f9073104867238a151719047e019813f024207fa08ec87b1142075c4564115851a241a088c3bf021f19942e040f38ab2207c079854102ca0e0c46e41058a8215ba07ec4b701ed03ce2ac883d11ad035e0068a70815714c462b407f856607e4937404380fe23e407e8043001a420c01688eb015623fc06b889f014a271c47e40d781fa420c47580ab05aa23fa055c8f301ae02ac47b808512021e54079937d11e212dc28f80f680ff03f405588f70086169408288ef00fe23fc84192f511d60ea444f407f820a23bc07e80ab11ee0214480804300fe23f4088800d021d041607e939726de035c055852281fb23ec08288ff015623dc04280fd1201041605588f7010a2404082808525fe2402082c55911e5035e06b923911d5035e47988d1015623dc042899f120102ae0558521247202ac06b870b11fd035e05589df11f6021448088eb26022342055c54711de03dc08288f9077e035c006802d00864cec07c80ab11fd041607b80d711de0214480804300e2169c47f84b30dc223ec9b6837881af23bc0428901008623f406b88f900e223fc310882281af010c1df92b0810b021447b868701ae23fc08284e511e1041604288f70d0e027c07b807111f2010c959833b11f9035e08280f7022a23c4479933320fa23e41db92a711f6035c8e788fc822b02142a288f6820b021423888f6810b021444090a1176623aa042c08511fa0cec479810501ee23fc089c6870ccd041608e808511fa041432f88f0820b4e4c47c85a725f2171a042c54311ea23cc2aa84ef20860472028d3b308b9010e028804311f20e2c07b810511f617d447f807111ee23cc4318084820b010c47c800d00a21e5c34484e511ee044c47f852f2632240410781048227010c47c85d1001a00b43ca908311d623440628bbb1201010e02888f3022603dc2f988fb0d12010c84188d111ee1a1408a811f0bf64ada08fc90100fa1a82089c05111e6147c95c869712020cd403e9381010b14fc47a4051801a00b447888f300a223dc97c811311fa23c447984e9010a03dc4ef88fb0b462a144684085810a23fc08f88f90bea4a9c47d4051822623c4479811f11f213a40169327160215e401688fd25ee23449c88050810b23c447984e9023e23e408988fd00e20034042802d09fe4c9c9b68050823f) (ReplayFast.packedGroup 6 0x44695c85871ead042e4489309112502d62a18018811f14f400c4085841202141938225106215547af4073850201ca013c12b00850066013808f003101a663e80f6803302d491c85230216103c03480270032153c91c8521000625744a78965159e24c2085c0272472147c4af894f128213a400c854f151224c2013c90b004e013a082c5f501ed03562a48b92817f287c02140278032153400c80bf12ce01a4013868712be1524001895d0cce259205fc941003215244ae80bf06020d744ae8941169a41fc1c2838725e2267c15a855d2012044205fc05f129d02d62a68018813f085c087408f8a92006202ac4b301ed0066006809f0032242c04788ab00aa02fc4af800312ca223446e804d12ce4ae428e894101aa4bda047c09f1216015405f895f0006259416c808f126202d428e838b22ce03dc4b084b3272902d6446808f1262028404f890b017e257c001896505b20a3c006814d10ae001455a80b507ea02dc06680cf12c60084011828708b6383205fc09f001a006446e8987017e2594006809f003201544558bc301f102fe006809f0032242c46e8027017d03ce1e080f6817f01344b3408f8a8e015602a8003011e009c4af408f91ba259c0478a8725e102be05f809080ab259402a808f813e242a02ac95d00aa00340478997147e075c53b80f3259a01a2047c05512ba223405781d7009a2c54552405592ba223402a809f1216075c847835106ba259c0348965252212dc3ec4055911a027c0068a3315662bc457c81d700aa2bdc294908f071227941a882d3011e09b49d78af51876297c5798ad312cd023e1a3834b05fe058c047831680ab0034519809f15662be40eb908f0a520d444f2921107120bfc1698054815f4b74034409f929e48e404f851d1282027c08280f7181a151c498409f929e027c4ae81050ab203dc057922912c9041691c851f0a42103c03486990ade00341b1814d066a253c4ae85591c4103fe0068a4681f7003454a40e392864c4401640c981de050a062cb0b0c4e2c22061c35904f902fe33d859d1c5a4de48ef835d169a4bc41c38e03022e18cc3188513022102a6313867b0d3e192c34e81b9045a1934160813e813b16fc8c380a8802307e40084071873e0502026d3010115012e00688cb2206003446591df11c900461dc810a8007003403882d5000603fc85080fb0022140c0264003809601c4001910d0ca5000e04e804b0396071c068908d00e20e2c13b856f003e00d42a1814d00062fdc403409d8096037c03881050ca601c41998654810b29ec4aa80851089019696a914c80971954089809d00ca195416a809d0a060314207804b022616dc320825904b61a4433585c7084e342c7d7878b1b69027632a8113013a01c43ce409d8caa0be407d80bf0052044c17d80710a464bb404e40bf817e03ec37681450096423432a82eb0496044c17d82f905aa01c429183df010e027407180c321b2152c40440c3950e16cc69b8e791de23d548bb854d246e032473a409d8caa1bb417d80710226148c1ef808701f6051404e80f6817f195417c82fb022602fc12c86910cd6030a071cfdb1fae021418640c380e24b54291865321ee137205fc0710b9e4b54291865307b61372025d08d0caa0bac376824b02260bec17c82d500e216dc320804b017e484c2e7905703da186c0548a1f033e06fc2a1806501c502fe32a811304b21a4433585c702a2195417c81130096096442a81390d2219b417d8071025a051c061813d017d051e8a0813d8a864a22096c65502260964348866b00e204b487b8522827306fc4f8412d8caa096442a825b211a0bac376824b05f20b5403885b70c820314096820901c70d7c071412d8caa0b54089804b05f2194c03881391881044e27d922e8097012c32a82f9022603ec4f881c501a208241758eaf211a04f41ef83d109e60c3c01c850b025904f60258113028d03ee03880fb2571044e32a82f905aa01c41c5850321b6044c1c5865505f227c410480d1038a09dc09e8065245d04f6006865505aa09643488bf702720532032c1510b9d012e32a813d04b248bc2e7815105aa423432a813d04b2484c5338e5b0ce6173c917825f25220fb417586ed04960bec17c80710b6e190429183df0a1a0f6c059853f01c60d7c1a7925101ee2a1c7af895507de01947938e831c92012c7ae406587da106c032409d950e0c1a032c09d061a327c6798cd700ca32c2071c3ed01c504f60aa814a81c7038c09e8085061a054a071c7df01c5055632a86910cd61724107869725221bb417c82d305aa01c428f90f70a7e03dc54384f1261e4bc42a688d710fe1ac444e41539a3a106c7f9414b8d2219ac2e3869702960546218865282971a5c0a3c0710a45044e026801081f703fc29140f58a9e0532071cdc31a3a1e2c7f940bf8b7a4d9c29d4081817e4bd4339866b177e020407186ab06e60dc4173865b02024ba2071c071174e15c206ac3b725c502469bc92f1093e0d741808385070e1c7c83f80f5035a044a042c31d07610136164833b001a1a1c0408a8b257221540488523009a0d0c239859b005a24fc3d6894701c62d64042409186764ae404882d70a450246006802d05920cec006868701022a2c95c80910a460d0c0718093004a035452287a70f1e141471e846b0009024619d86870122083c2e783b725c6)) (q (ReplayFast.packedGroup 6 0x3a420a4c1a7021f155c4a8410b8d1e153495c8545247204fc1b28689018615547af808d0059030e9c086b5070e2de2042d2b906ca48e411d92c30102274c3a780cb143a4dfc1a4808480c30184329409393b61ad2030c68f0d12152c2a680c30f1a000c91c854503da04fc95c83650cde00340878093076e143c04b80610332042c0a48ddb1e02063435a85631bad0526484895b11b616248ac4093801a030c001868f0d1215340a48151012600b44548953130e236a087d3490946052482f40c38a9a1a3c33680530d2d018695c9239021d0176353818922fe4792029c05300ba1514006813f0a960edc347866f0cd61a2497a80612692025c16a80c2821f08240ce40c3a5720d9491c834d18920df40ce802d1fde0d1c04685b3207a3d7c2ab81a680c31a3c33592f50d1219bc95c9239001a4a1c0308051087e1c34067842d016200b404681a7033e068406182d300860abc1bb820f021e25d20d3c97926be26120d0c19f070a380c56c88e708a623920cfc909121a26cc48a408d92fe244404888e280c326349a7405d8a9a152c00686970292017434786890612054202ec25d0d1e1a240a840578716000c26d40538046015c8b383d70a22014c8c0405780ae1444029806080af15142a5805d00ae0b3426d405780ae0146347868900a10186011806122ce02320cec07d1fdd066e10b8661062d065607e858483230644123419386ca3eea0c8c0dd2129062e079818a831f267c02f418b827230520c4c6a906c9061e4aa8563187d060e0ce937e83033acc8188527204d055e64d8e4302ae38ca0bfcd3d0a4e351207fcefb1dee149c74740ed828213fa01cc0390506186205bc0ff1f6502ce05b872d016503ae07680eb1c2905f64b988af12ea00544bc408381060e420bcc54901b21b7c8418335001a05e40a6817b9c4605ec70d8a151c3a055c0b48c931c3e041c3a7417b82aa054c70f8e8b1c3905e60bc8593247105e62a48545066a420c088800d0fe6131433d9219072a11649b8417581e641f20b2cd4d102a332a097c12f1dda3bf40ab8cd4825f04bc0b2816919b104be668815b1de503fe7dd85271d3d03ee0f6811d105e115c6be8990814334740ab8fd68133210409c8846812f025c34485090d1d025e2a283b70132025c050843101f603fc0978173001a48e40ba84cb095a153401692390ab2241444184750b0206348ef4175921a05ce0068171815e00b2097c097003a15144b8854d012e03fc0508431247200742a284ad0d6a2e7409f40ff812e0284218801d013215144aa895b12a248e4484835d10c204fa07dc097014210c491c8545000600744a9897915b243f44b440a1812e000c00e80990a8a12b491480a112a625e448780c5933e25a2050c14312aa00744bf896b0ab215341748582812f151465485450132025c2b9854b086248e495c834d18920df488690d9014224541ae8984814329ec4ac4099812e239c914854511be0074256854d11d2236c469887f0ab24d5204bc545013203ec05085f10a964ae491c8aff15722b3458789550ab2025c2a689a4814303ec95c80990c82151405083d5160e2bf458580c50cc62b9a050c0990c82151408280a081f7026432085450a3e041409c80a189b60f6c58340998c82151404c81050272136c1ed8972813319042a284ad076e152c21883d5069a312495c923906fa03ec2f880ff1706316c5f3800d153202640508831168243fc94f833f109211d409781cf02c615ac4ea409998d602643ba40a19706153413f89d5145e085c050829c81ff17c495c86412472152c1a68c4906fa19fc07f862102e62d3c5ba8b8102e220c42a6827f13562d4c4f7417182e21a820b9d2f102e325542b1813e81ff17c49bc923916ea198c48440fba57248e407d80ff16e62dfc5bd89b3121103fe95c80ff0122318a07fd2b9260225e207dc0ff001a03ec9808a8e82df23840a188e282db103c2fe416b881e17fa07bc41101ed05a620b80f682cf105407b4165883203da0aec41f01ed056e21180f682af106c07b4155883a03da0a9c41301ed052e21080f6827b0fcc07b41398bee03da090c52508c100662288018823f05d400c406597aa019203dc07b023d01ce066807282070e3c09c40838b6e020a063c5d70bd90266222813e812f075c3d44095829602546d182911b5902560818440801301043e0829103f20022049c107095a007432a82f904be095434886970c2619ac21b854b04764b0c199853f17ba2b24014801906ce158c7af8cb726fa2bfa044c0930112174c1014093963e4082044cf530baa407a018c3bf01ed0076018801c80b3016407b4081887209d407b4051824203da018c65300620dcc06882410d5a19bc5d3403180622cd432a40318062003404080888063025c04a813d1b0e009406380990222003410681ef0d0e1a3c7ab85eb0f1e3a247008e111c9638f43048730803b044400e90a1064100762a181530d0e427419d854100a2000c00687b1164a00740188093004a1e3c1f48e3d0f4e00142358e2e82a71a1c34781110f390146343800d06fe01420a8d1810119052e7868d9705263c520a3c4b101ed050e2f980f680e703840394141877a03da09fc53f003104f61b6834a825b210c87a410d85b20432095cfa11f3a149c74e41179982149c692405b80b603da089c72101ed) (ReplayFast.packedGroup 6 0x2a470f800d01b628547d44083816e02a470f800d010621b47de8827020a1312041c0bb016e000c2a380828177148c05bc51d10aa04fc059c053032502a605480b7104e02ca05bc00d26ee209c20480a8816714748d58c6f17e23eea054cfa9001a3ef40a98f9f0a1a03d40a740a78a3e00e2031c93f00c6029c00589071286267c46c40a78016018c4a689071766250a037c19505aa3062031c11100422b840068a7506021fcc18c40218016241c0108003009e2364057894480430034016894b11b2002c026890680170cd403781790016013c010888f2652237a010c06300de420c42a800b009e0e04059895512b6222c3d781350042254c2f883b501510086027806f01ee002c4458135213e19ac0068021029a029c91a88a904d62abc49740b380de002c006802110aa10943f9909880e7131484c406f80c600840bc908310aa250c4a3894d136624fa031d2290042252c005800d004221b484c89588093055c7218c9b142a052c715401586360aec0a9885b1bd9002e85080150016018c0f3854f039e48a41378584802b002c03181e712e1002e03181e7002a254400585630169002e00a800b00c6079c413832f25fa25aa00ac06301f627e2005c0212452252c03181e7004248e4291922912b2012400588270d2219bc03181e7245222c403980150f920e3c0378348802b018c00588b10a9e48a491c8435239e0052037c163023e442c848856318bd00560108f8720f9002e41392290016255446d895b00862e6c4ac400b8016018c0f3810a8017002c024806303ce013c274806f00860c0c05980b7002a0e0c4338982802b22b44b8801512d902de91480630d2219ac0248827207a013c059816103ce078c0e7854f106a187405b92a10322172c05d83830c4e25ba05dc97914962612059c06303ce23a421288de80df209c03181e7008625ac03788e28017000400580b480df0e0c4bf400b904e002c03181e724520d940298fc31f763f1432185d512f9002e03181972472002c21886910cd6171c2a7922900c6079c62384a10c2a19bc0598349189202d40f08855221a209c010812b00920a24037885500863e1c12485f102f901be03181e72452153c42a882700dd02ce07092390016215421b882700c6040c3e4400b80c6079c00540ab89564792031c06301ed002e010800a80c7153c1cc88272476018c5f982a5024602ca031c0d910aa02d41b28739073206141c08063022e014c78d4063872a0e64165882700c6068c05d824b0002036442a80b506ca1ce491c820f03ca10bc21b80ab1f763ea47de85d7030d02ae000885506ca01d44aa81870b963f0c32180aa80c70e641768395021e0d1406c820d00c6185a08bc36500a6343c76c8e6301de339c8778818821f0e541cc82cb10aa43e2085c021128610944a640fb8aae02d207bc021247205e429140c3904e05147d740bb801a008430740b7916622b45fa88a48157175496f87f902d502163b4876d21761b2c11f80bb10a1008691c85090041020601984e703c901be03d897d12d6207c49b4055828e0154512406d96be25ba010c33500420e6419a88552472147c36f82f90a9604fc1b284db04f6014c7dd406984f60212010c06d213e19ac33783352106153491c851f0dbe41b420580c3226a0e3c81982f9112a0d24034906d10aa1bbc819813f226a22542058b6704aa152c010802316d601bc30b808100ea02dc4be80fd0155030e2a686df155a420c19a81250f9101b684183350a9a1b7c176923b00da482a042c053010902260448093018603dc0a5817f198d03de80085271d55030e0ad8155022d024e049815b02aa34aa049cd450296401a044c165087a05740c04085a00e40c40a58d4481033e947df80f71f61018650a8e8b00c23e3203dc96b12fe15644aa406182ba3e4a029c053150225c2029c563021d01460c19150807348e42a585450a9a04fc34b868f257219b433c868906ca07b40308053007212b402b8bc100a201ec04080850ac615545bc8ea9144d02167818ecb0c8a3c12040d239130a02045ce8b768103158c9788b9d160501ee484895500f630f48ac8aec80f701ec3138c3314362f4461685f1075101ee7838ecf0be20c92028c841108e0ba408e86b5010217c43138bd3121100e6347866d0d2e153403080532472151434486790cd64ae409f854b0072014421f870d01c2033c21682fd00f602042c4407ba47207b495c836508ae2564869807b12dd020642382e90d6a189c049407ba47207b42aa8efb0d3a09ba01cc68f0cda1a5c2a6806100a648e412e825f0a9626342a292b90cde00e492890db22c2057c0cc90d901f600cc06e8285172100e6347854d00c248e42a281ed027e4ae41b286890072082403d890912aa0c9c76f819c80f748e495c82090a9a15140f6813f06ca01ec03e8ede80f7089406140398d1e19b42a585450a9a04fc33786890cd61a5c41f8257010a135c0068053007215a404092db074e185403d40398d1e19b42a585450a9a04fc337868900c219ac34b883f04ae021426b800d25720edc1e68aab0072058c08584ef0a5a02240c3410ba5720d944aa81491ebd00e6287868f0cde2efc2a68061247215140f6813f25720d94344854b17ee294401c83510052491c085890912aa3d7c6fc852702a206765728c2d260230aa0a8d239246e))) (q (q (ReplayFast.packedGroup 6 0x8434b800d10aa4b0c86c815f0a4210dc21780dd0066020c013854f0d221a24125807501160182013c8270d2e0084961851f001a21540af803321b20374217824b00ea255403980d680431a5c01080470d2219ac2e38427006e209c337821f041e2154006802d004e0eec03a808c80431a5c0108523008e000c0144037808e209c01b908d0b9e07940378792806f011c4138697211a00dc2e7406f849603343a74047804201dc413806f008e236c06d88de808f011c061817301b2282c03c4047808e03a406280c38186254a074c07f12b2267c4b740c58be2189c7e34047801a00b4048804680ef0084014806f004201dc4a988e10187031404d40778d2e147c0378699104e008403b816f0286011c03d92f080ef03a434b851f104e008403b896b12a204f406140779db601dc075854d024901de2a6807681d71a5c28f91ab1f5e04f42a680ea81d30084074406f90aa01ba074c54d015101be4ad802101e203bc09e806f12f2050c06180298a9600a2037c0f100de2c2c0ba8ae080df008407880ef01d2013c4b880fd128a261c508806f03ae27041cb80b481fb008407880ef027a25c44138697024605040a480fd010632ac7d7414982ea31a20a0c1051771048e027802101e2426409a80ef027a209c0ba89d1018602d41b2805d1f5a41f47458155010503c6006802d0d2e147c42a80ef129a25e4474895b09d24d62077c855104e25fa074c85500c9036e02f88d88117036c25a826f013a00b4045829881b700b44c28299012201fa03bc8551db63f0c07880ee80c300340168bb100f2237c026896e808b27ec07e8a0280531a5c28f84db04f6020a010c827029e1a5c2908111004208ec205802900c2341a010c6970a3a00342a4814d02221fcc0a785210af2011403b803d01b6342c7c7803f01d2048c76a8d9f026a008203bc14d0a921a5c28e8521001a036c72f40458d2e14740068549029a053c29080db0a921a5c28e8521022215e472f92d900ee3e3c6da80e9008a048c0a48ed5031a06a4444814107a5053600686970a3a15240a6852102f5053e00686970a3a15240a68521022205ec3f993d106ba042401640d7818e2b6c60980d7009a30420a4cf9b0e9e342a0a3c05d212104ae18f814701fa26da02ec5550ac625c2005c00b00b90236005808c8133002c04c412580160ba2069c00b01a5048e00591be823b002c08e411f801616ca08cc00b0b11045e0058ad8822b002c2004029801600a2087c00b0449042e00582e48213002c56b410380161cc207dc00b108103de005884681eb002c418407d801601f2078c00b24a503be00586b481d7002c91b40e980162872072c00b0c2103860058c4281b3002c48440c78016241a05dc00b041102de005837c8153002c0f6409d8016241204dc00b121d0216005888280ff002c48a407980162432033c00b1225019600589168093002c5c2404780162442020c00b11a5006e00588a0801f002c4f9400983fa30f2003cc330aae309a002ce430106001c719800904ba00142148e07085e15a47158b1b0b76254c84c89448013001c719801b1936002471f814b0a4638ac09f912b1c823d5c02940098016326c033801b00123854020804725721c3424592d5005239146ff8e250c8a003a023c0091c2a326c0038e330106109c71591f70d821b2438d8763008e02ec705824f009216ec7034047801201fc70a40418012385464d80071c6617448b384271c5647dc364876300fd001e0048e1507da010400381568083002470a808304ae09740028e0b1c0e0ad42eb899b0e321db40b685bb1c5610d471f401b803600142908e3e800b020c12b8e0b04ba381c0fb80091c2a390c96c800501d60a5c8388e44805f011c14b87110e261afc394821b02721c3a00dc00b0222002470a8c9b00ce03c471f85211c86055c0a58e2b142a44ac8cb85d11c8200a47228e250c8a01e2004ce3f0106006c2a2825f1936390c004852102960864715401b8106094c70582591c0e390c00d86c121764cc4722401b8036020c12f8c9b04b24464703401b8016020c721802504a6382c12c8e0704be326c07280ef1bfe019430d81ed25aa2f54054801b013a37640e081851c4a37ac720832909be046438887150dea41a40749157257d001e7218e331936001c70585ef093a3912003ce431c66001c0788083049e381c02088510d821c6c01785d100ff05ac3228e44805f020c127802f1c0d0126041824f1c0e390c0b685d1005f00bc81e90ff00fe383a004c0831c86326c2db80491c2a02147198157000e05b406385d11c16093c81e8008800f03c404187690eda42ec3658851000e01043be8e07049e382a042c0491c2a0214041868d0b6e390c0a58e2b142a31c461d809b049e3b74004ce070012383a042c00d005a0e2c8ef928111b10126024868918e2094c04140498b6e390c0418049016e326c12982591c16381c02081f71c8a1754042816c8177175472240b784be020a024c08304be0122059c063137502b6031888880cb002c08480648153002c8b140838016020c82a885501661a5c28f800d005a02a40568f93016a07b40a68ed71c3e1ad49e8835d15ad02a6041905510aa02cc34b851f1f7602d4005800d005a020c42a905503da053476b8e1f0b12045435a85592621020e7dc80bb0a92209c0418f9f016e) (ReplayFast.packedGroup 6 0x152c01182ff0162004c0038373027647d441d82af18ce00b2003c015000200148b480df0012465c2a5868909ca202409f800706ca01a200ac0050d1245a400080df0012101427291970a9620242a683d1027e001c023801d05de4a1c1b280150092024c02780fb0206271c08e4015800a1a242728bf080270004068800522d2037c0048405006a008c344805f0bcd00260038001000a1a2434784e522d2152c4048076800f000406f80cb000a45a4043802300e610142f440018a96009400a854d000a1a24347916909ca011c01b800b027e14249538031000e011496c80550002009c33b85af0b6216b40908051003e021c06682870012004c45280210645004e0029169008a015496c8047012a004c0a981691dc9009e00280731005001e09f854d000a1a248b480370016419401792d900aa000401c937f000e009c8fa802b068229aa015c54d027e00bc01c937f000a1a24347916900aa009496c8001005641940188509254e00542728047001209ec07f40098a9a001434484e522d2026401e4007800a1a243479169005e153402a802525b2000409f802b20ca0fb428492a7002a139402380070092046407d804f03360472003c0050d121a3c28492a7027e15342729169008e017408c8009000e04e401f4039800a45a400f8035155100be09f802b000a45a4344868f0a12009400a84e5005d00c600286890d1e142409f8025002a13948b48061008a00ac017cf5700d100ae002868909ca02aa012c653002b1534002868922d21394005802f003a152c2808025002a3f0408091990caa0a844dc810a804b00bc0308654802b00148b4868909ca152c280868f005e0074177836700ae0304005813f095a153401283ed233e128c01a833326fe02dc41d82af041e00ac00a80fb06ae21dc613914718a500ae00680b8802b00542a6800522d2011c018846f06360f9c4e24025800a45a434484e50a961404347802f003a0bbc02b80c100164434006802b027e1534023805900d6046401280e50072058c0a34039803a038441d82cd143100be002868909ca45a46544015800a1a24285868e800b151400280a7007200bc0308014805f041c97640158072029c02a92d9000a102c2a680150072029c02a92d9000a102c023803b00a63ae47648eed1b1e01cc01740538072029c02a92d9000a102c02381691b163adc7638a9f052e01cc75f81f720e23bd201dc039014e015496c80050816011c7798ecd1d76364c0398ec302623c1a017cec1056a07dc0178878802b0464092813d00763c946e98f8b052e005201dc105028603dc00180fa802b0abc08e4005814e153401c804700160cdc27e80cf01be49dc043874f184a4b6411d85cf003e00ec2a5813f00c24dfc32a801509b604ac02d80051d66028c77e4039801604fc053803900de014c1b78e8b20ca28548d5840b0622022406f854d26fd014e01c805300ef1424022405380a6029c6544053814e051409f801d06ca011c03b807b025e025c0298f0280f704fc00e83650a9a000c0538119024a03ec02e813d0286408a03bc54d003a000c053813f008e01ac02c8125028603ea023c54d008d00de33685070d1d002e09f80370d0e1a9c088800b039a1aa202bc54b00ad01ae1b2805902320174811900f02ce3532024cefb1e0605547734037814e01242bc80bb006e01dc0359049020e021c09f8023233e01f40298ff31f9a054c7eb406b80ee00dc01c806f017601f4040806b00f50206024857917e101ee0508ff280d700340354077809215e45f44037807201242bc80bb0a9a152c284807d006e018432d827b022901260248545021d01262a2804912a101ae251865c809315144b8813f0cfa0174350403f86ca3c0c1c6803e807b004c08e400f8092003c01e86990ca6195438584ad05a60e1434d857d023d003e007862711cd0126007862711ce003c31688e5007a17443da86530caa01ec169805f137a3d7a01ec041001f003c00686990079003e03b800f0bb619ec035869b0652012428d80d880d701dc180867b065a036403585130d4101ae035859d0db901de057806a801f0c0483f800e8093036427784e9027e031a007c3010cf60cac03b862d0c4e1a6400782d50035003e1a88049001e09fc0694077930e01ae0358077013501ee25183eb04e2101a03bc06b0c4e000c03f406b86ba0e1403b867b0c62263c38f821500d6176411c8b4d060219a48ef835d070e06a408d80bc80ef18b4313807700060b544574077930225dc51a88b2807f00fc3024075865e1a72000d34d000101ce12b800080df1a34000406184be000202fc2530001015612e8000808f151405440458876044a01fc557159500de01b803f02aa057468f403f9a36052c7f440379f9634540ad8fce8067017c46d40278222009a014c5210a3e250a013c1892521008602a804480031a5c01385210002209c00e802900f600a434b80270042057c01a801f21b2037c06580d102c2436c99185210002209c00e8f951db203d409281770466287a014c02102be00cc41390d901ba092c06f8035081a01d2013c001104e000c010800d258643640af808101ba0bc43e440018042057c0938035006643640d280df01ba058486d9161163a494401386910d12092c2068349000201d407a8f991a0e38647c78ed1093a0b0c01f80c8804f)) (q (ReplayFast.packedGroup 5 0xe0018007801a001c0058011002a00044ad894d09d200b447483010e3e083c9098983263622642a7893d0036219c4ef897e803713a407640158036004400a800d003e00040168549009a4f4200fc011001a00b42a4928100250046008801b800e261400a800b001a00b4473812906ba260494b809080230004003800d0016005400d801f051e1f3c4a6802d0b6e23a497b8c3b146a0c041db897f1306268c9d78867026e04cc27680110e3d007e01688e9000222d44a6812d2652010c0ac8898803700540058007001a00b400d804d113a237c709852900fa21fc073820c8037003401680150016006c310804d1876236c46f855900e9006e0058c3b146a25ec4ab896d001e198a00ac00b000e019403f801b146a019c00a80791662036200ac54701b20054047401b801a001c032800b005a0104000801b018e4ca438f8085041e484c033884f017d00569c1809c8017002c2a7800b0a92001c00a89790002253449e83c320fa256a00ac001001a00b400a8019009a236446f818f11b5006600080c7013602741e1907d01b10056003800d005a26144738977015e01fa005c013001a00b4003800b010a21fc44c804d112d002e0068009805a04d4940400780020034016800b002a004c9408135111613a4003888700324af4004800d005a004c00b9281026a1a1c086887a80334e4c00940078002001400a8013001a00b49408135111613a49e886850602001c00f92bd274a012c00c91f51042224a00fc0010602004c09a885f26de440c4338892802f000400980d90212426200ac0070169002e000800d000e25644a59099016a21b2003c001001a00b4003800b0082153c08491de80170004006802d000e044400588df23be153c071400b800a001c00588db0a9e4da443f400b8016153c009c0010159002e000800d005a0c0427591df026a002c342854f0026005c95e8dc70fca1c7a009c001005a21ec4c3871f0a6e4af2005c54f1115001e08880070002252c036896f080624ea003c111000e036404e925b00f1001e003800b00020034088802d128613ac299896b11be1a0c18086690e3e452c6e3400b8002001c343800b127e04346e38b5d1151002e000800d000e00b4277855524b624b43d188d723be1a141808133026e00244528e1314be1c7c2be852b0a5a371c33481b106b607640fd84af00e1002658092f6800f00340168001000e0444004800b127e496c496400b89d6371c544892f11ae1a1438f85b91c590026000894309d62a244994007822225a44a9925b1269001600092b90222148a000c00b000a1a248b4800d0a9a000406e80cb01be00248328405075a) (q (ReplayFast.packedGroup 4 0x56001801d003d004e0018011001a00b400980190001004e00a80030022000c1ae8c808003001c00e80011416006a007c0050006004c2908007001a00b4007801d002e25a400fc953022e1c9a00bc007003a005c00c897f12b623a405284e90d0a4e944c14019815e00ca00bc005000e00742908971015e237a009c003002300340084009801a003a002c00d00060014344800901aa1a3a002c01f000a003c0098017002200b40578018803f003c00f8973003a003c0c5897c803f003c4b9800f11c6007c0b88010803f003c4bf40018002253200dc001127d00660008ada802f000460440138002304a004c001001200b4009806301e64b8a009c007003a0024008802d113202bc43f40099122000400480b28023004400b802c8023153c00c400f80020044003801d0026031c007894c8027006c009814301e63052009c001003616740088007003a00b400f8021129a004c36e84ef01690086003801f09d2167436e84e9003a261c27f88b5078645e449e401f803a256c05780d880370044003801d000625e404d800f801e4de2008c011002b000c47040118022000446c4011802203cc1e1801511ad0046003802d00360a3c943801109a603e2008c0070022236c50588de803700b404f889c802b140c0034011803a23a2005c70b000d) (ReplayFast.packedGroup 1 0xa00040019167001e00a2001c009000a002c4b58001800e000c0088015003a00240098001001a00b400b916712fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30008 : (runProg 6 (evenMask 217) (s30008,get4 s30008 0) p30008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h119 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s30008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4252,Z7803,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5264,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5767,Z1797,Z1797⟩,⟨(R (R Z2692 u20 20) u60 60),(R Z7080 u116 116),(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4737 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1064,Z5390,Z1064,Z1064⟩,⟨(R u110 Z1961 110),Z6722,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z3032 57),(R (R Z7289 u44 44) u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4825 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5490 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6832,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3471,(R (R Z7484 u44 44) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z650,(R (R Z4898 u12 12) u76 76),Z650,Z650⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6925,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7694 u28 28),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4332 u91 91),(R (R Z7829 u44 44) u119 119),(R u65 Z22 65)⟩,⟨Z897,Z5291,Z897,Z897⟩,⟨Z1834,(R Z5792 u107 107),Z1834,Z1834⟩,⟨Z2827,(R Z7134 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z267,(R (R Z4771 u12 12) u76 76),Z267,Z267⟩,⟨Z1105,(R Z5421 u91 91),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z6746 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7359 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4842 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5521,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u124 Z2285 124),(R Z6855 u119 119),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3522,Z7547,Z3522,Z3522⟩⟩,⟨⟨(R u110 Z696 110),(R Z4956 u91 91),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u1 Z1672 1),(R Z5679 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z6973,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z4004 u12 12) u76 76),(R Z7745 u28 28),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z5335,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1870 u116 116),Z5818,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2878,Z7164,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5453 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,Z6771,Z2057,Z2057⟩,⟨Z3351,Z7418,Z3351,Z3351⟩⟩,⟨⟨Z476,(R (R Z4860 u12 12) u76 76),Z476,Z476⟩,⟨Z1484,Z5580,Z1484,Z1484⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6872 u116 116),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3647,(R (R Z7595 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z740 71),Z5020,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,Z5713,Z1726,Z1726⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7004,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4024 u12 12) u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),Z5366,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1922,Z5853,Z1922,Z1922⟩,⟨(R u57 Z2941 57),(R Z7251 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R Z5472 u91 91),Z1206,Z1206⟩,⟨Z2080,Z6799,Z2080,Z2080⟩,⟨Z3390,Z7458,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4878 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1564,(R Z5618 u107 107),Z1564,Z1564⟩,⟨Z2412,Z6892,Z2412,Z2412⟩,⟨Z3753,Z7634,Z3753,Z3753⟩⟩,⟨⟨Z787,(R Z5208 u91 91),Z787,Z787⟩,⟨Z1759,Z5742,Z1759,Z1759⟩,⟨Z2655,Z7056,Z2655,Z2655⟩,⟨Z4091,Z7784,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4272,(R Z7810 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z5774,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z194,(R (R Z4741 u12 12) u76 76),Z194,Z194⟩,⟨Z1073,Z5397,Z1073,Z1073⟩,⟨(R Z1973 u118 118),Z6728,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7298,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R Z5496 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2173 110),(R Z6840 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3489,(R Z7491 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5651,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2482 110),Z6938,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7714 u44 44),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4348 u91 91),(R Z7840 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z5298,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1848,(R Z5797 u107 107),Z1848,Z1848⟩,⟨Z2832,Z7146,Z2832,Z2832⟩⟩,⟨⟨Z289,(R (R (R Z4775 u12 12) u76 76) u107 107),Z289,Z289⟩,⟨(R Z1125 u118 118),(R Z5425 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7370,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4846 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5536,Z1358,Z1358⟩,⟨Z2313,(R Z6859 u44 44),Z2313,Z2313⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),Z4985,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5686,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6982 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7749 u28 28),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z5347,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z5829,Z1893,Z1893⟩,⟨Z2897,(R Z7170 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4794 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5457 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,Z6776,Z2064,Z2064⟩,⟨Z3357,Z7439,Z3357,Z3357⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4864 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5598,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6878 u44 44),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3663,(R Z7603 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z5039,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R Z5718 u107 107),Z1735,Z1735⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7014 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7769,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4680,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5372,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1928,Z5861,Z1928,Z1928⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7261 u44 44),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),(R (R Z5476 u91 91) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),Z6807,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3424,(R Z7466 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z621,(R (R Z4883 u12 12) u76 76),Z621,Z621⟩,⟨Z1581,Z5625,Z1581,Z1581⟩,⟨Z2427,Z6896,Z2427,Z2427⟩,⟨Z3793,(R Z7643 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R Z805 u76 76),(R Z5221 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1763,Z5749,Z1763,Z1763⟩,⟨(R (R Z2662 u116 116) u119 119),Z7061,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,⟨Z4120,(R Z7789 u116 116),Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4288,(R Z7819 u44 44),(R u1 Z14 1)⟩,⟨Z869,Z5276,Z869,Z869⟩,⟨Z1819,Z5780,Z1819,Z1819⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7116 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4745 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5404,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z7303 u44 44),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4833 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5505 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),(R (R Z6846 u28 28) u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3500,(R Z7510 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4934,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z5660,Z1649,Z1649⟩,⟨(R u110 Z2491 110),Z6943,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7735 u28 28),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4368 u91 91),(R Z7846 u116 116),(R u65 Z30 65)⟩,⟨Z909,Z5309,Z909,Z909⟩,⟨Z1855,(R Z5803 u107 107),Z1855,Z1855⟩,⟨Z2842,Z7152,Z2842,Z2842⟩⟩,⟨⟨Z295,(R (R Z4780 u12 12) u76 76),Z295,Z295⟩,⟨Z1129,(R (R Z5434 u91 91) u107 107),Z1129,Z1129⟩,⟨Z2041,Z6761,Z2041,Z2041⟩,⟨Z3318,(R Z7381 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z446,(R (R Z4851 u12 12) u76 76),Z446,Z446⟩,⟨(R u124 Z1433 124),Z5548,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6863,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),Z5005,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5697,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z6990 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z7753 u28 28) u119 119),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4608 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z5352,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1905,Z5836,Z1905,Z1905⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7185,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5463 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,Z6786,Z2072,Z2072⟩,⟨Z3375,(R Z7444 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z491,(R (R (R Z4869 u12 12) u76 76) u107 107),Z491,Z491⟩,⟨Z1553,Z5604,Z1553,Z1553⟩,⟨(R u110 Z2396 110),Z6884,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3670,Z7613,Z3670,Z3670⟩⟩,⟨⟨Z768,Z5046,Z768,Z768⟩,⟨Z1746,(R Z5724 u107 107),Z1746,Z1746⟩,⟨Z2613,Z7019,Z2613,Z2613⟩,⟨(R (R Z4046 u12 12) u76 76),(R Z7775 u119 119),(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4700,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6713,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7270 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4816 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R Z5481 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2097 57),Z6812,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩,⟨⟨Z631,(R (R Z4888 u12 12) u76 76),Z631,Z631⟩,⟨Z1594,Z5631,Z1594,Z1594⟩,⟨(R Z2449 u107 107),(R Z6900 u119 119),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3818,Z7654,Z3818,Z3818⟩⟩,⟨⟨(R Z809 u76 76),Z5243,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1771,(R Z5757 u107 107),Z1771,Z1771⟩,⟨Z2667,Z7068,Z2667,Z2667⟩,⟨Z4204,(R (R Z7793 u44 44) u119 119),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4316 u91 91),Z7824,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z5281 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,Z5787,Z1825,Z1825⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7128 u28 28),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4750 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5411,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6742,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,(R Z7333 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4838 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5514,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2212 u44 44) u171 171),Z6850,(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,⟨Z3506,(R Z7520 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u110 Z685 110),Z4946,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5669,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2505 u128 128),(R Z6955 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7740 u28 28) u119 119),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z5324 u91 91),Z932,Z932⟩,⟨(R Z1865 u116 116),(R Z5811 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2848,(R Z7156 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4786 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5438 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z6766,Z2052,Z2052⟩,⟨Z3323,Z7406,Z3323,Z3323⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4855 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,Z5571,Z1461,Z1461⟩,⟨Z2336,(R Z6867 u116 116),Z2336,Z2336⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z725 7),Z5011,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z5706,Z1713,Z1713⟩,⟨Z2570,(R Z6996 u28 28),Z2570,Z2570⟩,⟨(R (R Z4019 u12 12) u76 76),(R (R Z7759 u28 28) u44 44),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z5362,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1914,Z5844,Z1914,Z1914⟩,⟨(R (R (R Z2929 u116 116) u119 119) u128 128),(R Z7217 u28 28),(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R (R Z2929 u116 116) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R Z5467 u91 91),Z1197,Z1197⟩,⟨Z2076,(R Z6791 u116 116),Z2076,Z2076⟩,⟨Z3384,(R Z7450 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z519,(R (R (R Z4873 u12 12) u76 76) u107 107),Z519,Z519⟩,⟨Z1557,Z5611,Z1557,Z1557⟩,⟨Z2407,Z6888,Z2407,Z2407⟩,⟨Z3692,(R Z7621 u116 116),Z3692,Z3692⟩⟩,⟨⟨Z778,Z5198,Z778,Z778⟩,⟨Z1754,Z5731,Z1754,Z1754⟩,⟨Z2626,Z7048,Z2626,Z2626⟩,⟨(R Z4064 u91 91),(R Z7780 u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4728,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1051,(R Z5383 u107 107),Z1051,Z1051⟩,⟨(R u110 Z1952 110),Z6717,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4820 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),(R Z5485 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),Z6820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z7477 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z638,(R (R Z4893 u12 12) u76 76),Z638,Z638⟩,⟨(R Z1602 u91 91),Z5637,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,⟨Z3825,(R Z7659 u119 119),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z817 1),(R Z5259 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z5762,Z1790,Z1790⟩,⟨(R (R Z2688 u20 20) u60 60),Z7074,(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩,⟨Z4232,Z7798,Z4232,Z4232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4256 u91 91),(R Z7806 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5265,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5769,Z1803,Z1803⟩,⟨Z2719,(R Z7081 u119 119),Z2719,Z2719⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4738 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1067,Z5391,Z1067,Z1067⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R Z7290 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4826 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5491 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6833,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3472,(R Z7486 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z651,(R (R Z4900 u12 12) u76 76),Z651,Z651⟩,⟨Z1614,Z5646,Z1614,Z1614⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),(R Z6930 u116 116),(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,⟨(R (R Z3973 u12 12) u76 76),(R (R Z7695 u28 28) u116 116),(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4336 u91 91) u107 107),(R Z7830 u116 116),(R u65 Z23 65)⟩,⟨Z899,Z5292,Z899,Z899⟩,⟨Z1837,(R Z5793 u107 107),Z1837,Z1837⟩,⟨Z2828,(R (R Z7135 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨Z268,(R (R Z4772 u12 12) u76 76),Z268,Z268⟩,⟨Z1108,(R (R Z5422 u91 91) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6747 u119 119),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z7360 u28 28) u116 116),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4843 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5524,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6856,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3524,Z7549,Z3524,Z3524⟩⟩,⟨⟨(R Z699 u94 94),(R Z4960 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z5680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6975,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4005 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R (R Z4005 u12 12) u76 76),(R (R Z4005 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z5339,Z943,Z943⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨Z2884,(R Z7165 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4791 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5454 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,Z6772,Z2059,Z2059⟩,⟨Z3352,(R Z7421 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z483,(R (R Z4861 u12 12) u76 76),Z483,Z483⟩,⟨Z1485,Z5588,Z1485,Z1485⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6874 u44 44),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3649,(R (R Z7596 u28 28) u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5714,Z1729,Z1729⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7006,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4026 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5367,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1923,Z5856,Z1923,Z1923⟩,⟨(R u57 Z2945 57),(R Z7254 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),(R (R Z5473 u91 91) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2081,Z6800,Z2081,Z2081⟩,⟨Z3413,Z7461,Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z4879 u12 12) u76 76),Z599,Z599⟩,⟨Z1566,(R Z5619 u107 107),Z1566,Z1566⟩,⟨Z2413,Z6893,Z2413,Z2413⟩,⟨Z3754,Z7636,Z3754,Z3754⟩⟩,⟨⟨Z798,(R Z5209 u91 91),Z798,Z798⟩,⟨Z1760,Z5743,Z1760,Z1760⟩,⟨Z2659,(R Z7058 u28 28),Z2659,Z2659⟩,⟨Z4095,(R Z7785 u116 116),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4276,(R Z7812 u44 44),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z5775,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7102,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,Z5399,Z1074,Z1074⟩,⟨Z1977,Z6731,Z1977,Z1977⟩,⟨(R u121 Z3055 121),Z7299,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4830 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),(R Z5498 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2175 110),(R Z6841 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3491,Z7503,Z3491,Z3491⟩⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨Z1637,(R Z5654 u107 107),Z1637,Z1637⟩,⟨Z2485,Z6939,Z2485,Z2485⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7716 u116 116),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4352 u91 91),(R Z7841 u119 119),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),Z5299,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1849,(R Z5799 u107 107),Z1849,Z1849⟩,⟨Z2834,Z7147,Z2834,Z2834⟩⟩,⟨⟨Z290,(R (R Z4776 u12 12) u76 76),Z290,Z290⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5426 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),Z6755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7372,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4848 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5537,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6860,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3550,Z7571,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),Z4986,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5692,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R (R Z7750 u28 28) u44 44),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4544,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z969 u91 91),Z5348,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7172 u116 116) u119 119),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4795 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5458 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2068,(R Z6777 u116 116),Z2068,Z2068⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4865 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5599 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z6879 u44 44) u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3665,(R Z7604 u119 119),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z749 71),Z5042,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,(R Z5719 u107 107),Z1736,Z1736⟩,⟨(R (R Z2610 u116 116) u122 122),Z7016,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R Z4036 u12 12) u76 76),Z7771,(R (R Z4036 u12 12) u76 76),(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4684,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5373 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),(R (R Z5477 u91 91) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2089 57),(R Z6808 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩,⟨⟨Z623,(R (R Z4884 u12 12) u76 76),Z623,Z623⟩,⟨Z1582,Z5626,Z1582,Z1582⟩,⟨Z2430,(R Z6897 u44 44),Z2430,Z2430⟩,⟨Z3795,(R Z7649 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R Z806 u76 76),Z5222,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1764,(R Z5753 u107 107),Z1764,Z1764⟩,⟨(R Z2663 u116 116),Z7063,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4192,(R Z7790 u119 119),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4296,(R Z7821 u116 116),(R u1 Z15 1)⟩,⟨Z873,(R Z5277 u107 107),Z873,Z873⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨Z2764,Z7122,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4746 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7305 u116 116),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4834 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z5509,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2202,(R (R Z6847 u28 28) u119 119),Z2202,Z2202⟩,⟨Z3501,Z7513,Z3501,Z3501⟩⟩,⟨⟨Z679,Z4941,Z679,Z679⟩,⟨(R (R Z1654 u94 94) u128 128),Z5662,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2493 110),(R Z6944 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R Z7736 u28 28),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4372,(R (R Z7849 u44 44) u116 116),(R u65 Z31 65)⟩,⟨Z910,(R Z5319 u91 91),Z910,Z910⟩,⟨Z1857,(R Z5806 u107 107),Z1857,Z1857⟩,⟨Z2843,Z7153,Z2843,Z2843⟩⟩,⟨⟨Z296,(R (R Z4781 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5435 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R Z6762 u116 116),Z2042,Z2042⟩,⟨Z3319,(R Z7390 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z450,(R (R Z4852 u12 12) u76 76),Z450,Z450⟩,⟨(R u124 (R u84 Z1435 84) 124),Z5550,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R u110 Z2323 110),Z6864,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),Z5007,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5698,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R Z6993 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7754 u28 28),(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4620 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),Z5356,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1908,Z5839,Z1908,Z1908⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z7195,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5464 u91 91) u107 107),Z1182,Z1182⟩,⟨Z2073,Z6787,Z2073,Z2073⟩,⟨Z3376,(R Z7445 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1554,Z5607,Z1554,Z1554⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,⟨Z3689,(R Z7614 u44 44),Z3689,Z3689⟩⟩,⟨⟨Z772,Z5048,Z772,Z772⟩,⟨Z1750,Z5725,Z1750,Z1750⟩,⟨Z2619,(R Z7020 u116 116),Z2619,Z2619⟩,⟨(R (R Z4048 u12 12) u76 76),Z7777,(R (R Z4048 u12 12) u76 76),(R (R Z4048 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,Z5378,Z1034,Z1034⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6714,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z7272,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R Z5482 u91 91),Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6815,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,(R Z7472 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z632,(R (R Z4889 u12 12) u76 76),Z632,Z632⟩,⟨Z1595,Z5632,Z1595,Z1595⟩,⟨(R Z2450 u107 107),Z6902,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3821,(R Z7656 u44 44),Z3821,Z3821⟩⟩,⟨⟨(R Z810 u76 76),Z5244,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,(R Z5758 u107 107),Z1773,Z1773⟩,⟨Z2669,Z7069,Z2669,Z2669⟩,⟨Z4216,(R Z7794 u116 116),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4320 u91 91),(R Z7825 u116 116),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z5284 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,(R Z5789 u107 107),Z1828,Z1828⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7129 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R (R Z4768 u12 12) u76 76),Z247,Z247⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5414,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z7334,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4839 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5515,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2215 u171 171),Z6851,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3517,(R Z7528 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z689,Z4947,Z689,Z689⟩,⟨Z1659,Z5671,Z1659,Z1659⟩,⟨Z2507,(R Z6957 u116 116),Z2507,Z2507⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7741 u28 28),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4452,Z35,Z35⟩,⟨Z935,(R Z5326 u91 91),Z935,Z935⟩,⟨(R Z1867 u116 116),(R Z5813 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2849,Z7158,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4787 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5443 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z6767,Z2053,Z2053⟩,⟨Z3325,(R Z7409 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4856 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R Z6868 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3642,(R Z7592 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,Z5709,Z1718,Z1718⟩,⟨Z2576,(R (R Z6999 u28 28) u116 116),Z2576,Z2576⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7760 u28 28),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4636,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),Z5363,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,Z5846,Z1919,Z1919⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7220,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,(R Z5468 u91 91),Z1202,Z1202⟩,⟨Z2077,Z6793,Z2077,Z2077⟩,⟨Z3385,(R (R Z7451 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4875 u12 12) u76 76) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1558,Z5613,Z1558,Z1558⟩,⟨Z2408,Z6889,Z2408,Z2408⟩,⟨Z3694,(R Z7622 u119 119),Z3694,Z3694⟩⟩,⟨⟨(R Z779 u12 12),Z5201,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1755,Z5734,Z1755,Z1755⟩,⟨Z2632,(R Z7051 u116 116),Z2632,Z2632⟩,⟨Z4076,(R Z7781 u119 119),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4734 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,(R Z5384 u107 107),Z1053,Z1053⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨(R u57 Z3029 57),(R Z7276 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4821 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),(R Z5487 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),Z6822,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3449,Z7480,Z3449,Z3449⟩⟩,⟨⟨Z644,(R (R Z4894 u12 12) u76 76),Z644,Z644⟩,⟨Z1603,Z5638,Z1603,Z1603⟩,⟨Z2463,(R Z6922 u28 28),Z2463,Z2463⟩,⟨Z3854,Z7668,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z821 1),Z5261,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,Z5763,Z1791,Z1791⟩,⟨(R Z2689 u20 20),Z7075,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4236,(R Z7799 u44 44),Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4264,(R Z7808 u44 44),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z5770,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2731,Z7089,Z2731,Z2731⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4739 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1070,Z5392,Z1070,Z1070⟩,⟨(R u110 Z1965 110),Z6725,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z3034 57),Z7295,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4827 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z5493 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6834,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3475,(R Z7487 u119 119),Z3475,Z3475⟩⟩,⟨⟨Z652,(R (R Z4902 u12 12) u76 76),Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5647,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6934,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7698,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4340 u91 91),(R Z7831 u119 119),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),Z5295,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1845,(R Z5795 u107 107),Z1845,Z1845⟩,⟨Z2829,Z7140,Z2829,Z2829⟩⟩,⟨⟨Z269,(R (R Z4773 u12 12) u76 76),Z269,Z269⟩,⟨Z1114,(R Z5423 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6748,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3256,Z7363,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4844 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5531,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,⟨Z3545,(R Z7550 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z4961 u91 91),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5681,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6978 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4006 u12 12) u76 76),(R (R Z7747 u28 28) u119 119),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z5345,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1879,Z5820,Z1879,Z1879⟩,⟨Z2885,(R Z7166 u119 119),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4792 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5455 u91 91) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z6773,Z2061,Z2061⟩,⟨Z3353,Z7427,Z3353,Z3353⟩⟩,⟨⟨Z485,(R (R Z4862 u12 12) u76 76),Z485,Z485⟩,⟨Z1487,Z5592,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6875,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R Z5025 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1730,Z5716,Z1730,Z1730⟩,⟨Z2596,(R Z7007 u116 116),Z2596,Z2596⟩,⟨(R (R Z4030 u12 12) u76 76),(R (R Z7767 u28 28) u119 119),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4664,Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),Z5368,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1924,Z5857,Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R (R Z4809 u12 12) u76 76) u91 91),Z334,Z334⟩,⟨(R u84 Z1209 84),(R (R Z5474 u91 91) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2082,Z6803,Z2082,Z2082⟩,⟨Z3415,Z7463,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R Z4880 u12 12) u76 76),Z609,Z609⟩,⟨Z1577,(R Z5621 u107 107),Z1577,Z1577⟩,⟨Z2425,Z6894,Z2425,Z2425⟩,⟨Z3756,(R Z7639 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z799,(R Z5214 u91 91),Z799,Z799⟩,⟨Z1761,Z5744,Z1761,Z1761⟩,⟨(R (R Z2660 u116 116) u119 119),Z7059,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,⟨Z4100,(R Z7787 u44 44),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4280 u107 107),(R (R Z7813 u44 44) u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5273,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5778,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7107,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4743 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,Z5402,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z6732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u124 Z3107 124),Z7300,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4831 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R Z5499 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R Z6843 u28 28),Z2177,Z2177⟩,⟨Z3495,Z7505,Z3495,Z3495⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨Z1638,Z5655,Z1638,Z1638⟩,⟨Z2487,Z6940,Z2487,Z2487⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7733 u28 28),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4356 u91 91),(R (R Z7842 u116 116) u119 119),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z5300,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,(R Z5801 u107 107),Z1851,Z1851⟩,⟨Z2836,(R Z7148 u44 44),Z2836,Z2836⟩⟩,⟨⟨Z293,(R (R Z4777 u12 12) u76 76),Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5431 u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2030,Z6757,Z2030,Z2030⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7375 u116 116),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4849 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1364 u28 28) u155 155),Z5543,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6861 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3551,Z7572,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z714 7),Z4995,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6985,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7751 u28 28),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4592 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5349,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1895,Z5832,Z1895,Z1895⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7178 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4796 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5459 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,Z6782,Z2069,Z2069⟩,⟨Z3372,(R Z7442 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4867 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5602,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z6881 u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3666,Z7605,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z751 71),Z5043,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R Z5720 u107 107),Z1740,Z1740⟩,⟨(R (R Z2611 u118 118) u122 122),Z7017,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R (R Z4038 u12 12) u76 76),Z7773,(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4692,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨Z1937,Z5867,Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z7263 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4814 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R (R Z5478 u91 91) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2091 57),Z6809,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨Z625,(R (R Z4885 u12 12) u76 76),Z625,Z625⟩,⟨Z1583,Z5627,Z1583,Z1583⟩,⟨Z2443,Z6898,Z2443,Z2443⟩,⟨Z3799,(R (R Z7650 u28 28) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R Z807 u76 76),Z5234,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,(R Z5754 u107 107),Z1765,Z1765⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7066 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,⟨(R Z4196 u91 91),(R Z7791 u44 44),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4300,(R Z7822 u119 119),(R u1 Z16 1)⟩,⟨Z881,(R Z5278 u107 107),Z881,Z881⟩,⟨Z1822,Z5783,Z1822,Z1822⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7123,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4747 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5407,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u124 (R (R Z3121 u116 116) u122 122) 124),(R Z7322 u28 28),(R u124 (R (R Z3121 u116 116) u122 122) 124),(R u124 (R (R Z3121 u116 116) u122 122) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4835 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5511,Z1288,Z1288⟩,⟨Z2207,Z6848,Z2207,Z2207⟩,⟨Z3503,Z7515,Z3503,Z3503⟩⟩,⟨⟨Z680,Z4942,Z680,Z680⟩,⟨(R (R Z1655 u94 94) u128 128),Z5664,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u110 Z2495 110),Z6950,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R (R Z3995 u12 12) u76 76),(R Z7738 u28 28),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4392,(R (R Z7852 u116 116) u119 119),(R u65 Z32 65)⟩,⟨Z915,(R Z5320 u91 91),Z915,Z915⟩,⟨Z1859,(R Z5807 u107 107),Z1859,Z1859⟩,⟨Z2846,(R Z7154 u44 44),Z2846,Z2846⟩⟩,⟨⟨Z297,(R (R Z4783 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5436 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z6763 u119 119),Z2044,Z2044⟩,⟨Z3321,(R Z7395 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z459,(R (R Z4853 u12 12) u76 76),Z459,Z459⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z5558 u107 107),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R u110 Z2330 110),(R Z6865 u44 44),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),Z5008,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5701,Z1706,Z1706⟩,⟨(R u121 Z2551 121),(R Z6994 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7756 u28 28),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4624,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z5357,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1909,Z5842,Z1909,Z1909⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R Z7200 u116 116),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5465 u91 91),Z1184,Z1184⟩,⟨Z2074,Z6788,Z2074,Z2074⟩,⟨Z3380,(R Z7446 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1555,Z5609,Z1555,Z1555⟩,⟨Z2402,Z6886,Z2402,Z2402⟩,⟨Z3690,Z7615,Z3690,Z3690⟩⟩,⟨⟨Z773,Z5050,Z773,Z773⟩,⟨Z1752,Z5727,Z1752,Z1752⟩,⟨Z2620,(R Z7025 u116 116),Z2620,Z2620⟩,⟨Z4056,(R Z7778 u44 44),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5381,Z1044,Z1044⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6715,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4818 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R Z5483 u91 91),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z6817 u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7473 u119 119),Z3443,Z3443⟩⟩,⟨⟨Z635,(R (R Z4890 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1600 u91 91),Z5633,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2452 u107 107),Z6910,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3823,Z7657,Z3823,Z3823⟩⟩,⟨⟨Z811,Z5246,Z811,Z811⟩,⟨Z1787,(R Z5760 u107 107),Z1787,Z1787⟩,⟨Z2672,Z7070,Z2672,Z2672⟩,⟨Z4224,(R Z7795 u119 119),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u91 91),(R Z7827 u44 44),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z5285,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1830,(R Z5790 u107 107),Z1830,Z1830⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7130 u28 28),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z261,(R (R (R Z4769 u12 12) u76 76) u91 91),Z261,Z261⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5416,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z6744 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7354 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨(R u124 Z2280 124),Z6853,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3519,(R (R Z7529 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u110 Z691 110),Z4948,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1663 1),(R Z5672 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z7742 u28 28),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z5328,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5815 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2850,(R Z7161 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4788 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5444 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z6768,Z2054,Z2054⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z472,(R (R Z4858 u12 12) u76 76),Z472,Z472⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5574,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6869,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3644,(R (R Z7593 u28 28) u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z736 71),Z5016,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7002,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4022 u12 12) u76 76),(R (R Z7761 u28 28) u116 116),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4640,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z5364 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1920,Z5847,Z1920,Z1920⟩,⟨(R u57 Z2939 57),Z7232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R Z5469 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,Z6794,Z2078,Z2078⟩,⟨Z3386,Z7454,Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4876 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1560,Z5616,Z1560,Z1560⟩,⟨Z2409,Z6890,Z2409,Z2409⟩,⟨Z3696,(R Z7630 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z780 u12 12),Z5203,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,Z5737,Z1757,Z1757⟩,⟨(R Z2634 u179 179),Z7053,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R Z4087 u107 107),Z7782,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4735 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1054,(R Z5386 u107 107),Z1054,Z1054⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R Z7281 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4822 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5488 u91 91),Z1232,Z1232⟩,⟨Z2136,Z6823,Z2136,Z2136⟩,⟨Z3469,(R Z7481 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z646,(R (R Z4895 u12 12) u76 76),Z646,Z646⟩,⟨(R Z1604 u91 91),Z5639,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6923,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3866,(R Z7672 u119 119),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z5764,Z1792,Z1792⟩,⟨(R (R Z2690 u20 20) u60 60),Z7076,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z4240,Z7800,Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4270,Z7809,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5773,Z1814,Z1814⟩,⟨Z2732,Z7090,Z2732,Z2732⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4740 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1072,Z5396,Z1072,Z1072⟩,⟨(R u110 Z1968 110),Z6726,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z7297 u28 28),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4828 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5494 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2163 110),(R Z6839 u28 28),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3488,(R (R Z7488 u116 116) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z653,Z4921,Z653,Z653⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5649,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2481 110),Z6937,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨(R (R Z3975 u12 12) u76 76),Z7713,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4344 u91 91),(R Z7835 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z5297,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1846,(R Z5796 u107 107),Z1846,Z1846⟩,⟨Z2830,Z7145,Z2830,Z2830⟩⟩,⟨⟨Z270,(R (R Z4774 u12 12) u76 76),Z270,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5424 u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z6752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7367,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4845 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5532,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,⟨Z3546,(R Z7564 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),Z4981,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5684,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),(R Z6980 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7748 u28 28),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4532,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),Z5346,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1885,Z5822,Z1885,Z1885⟩,⟨Z2888,(R (R Z7168 u44 44) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4793 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5456 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,Z6774,Z2062,Z2062⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨Z486,(R (R Z4863 u12 12) u76 76),Z486,Z486⟩,⟨(R (R Z1495 u94 94) u125 125),Z5597,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6876 u116 116),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3661,Z7602,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z746 71),Z5036,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z5717 u107 107),Z1734,Z1734⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7009,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4031 u12 12) u76 76),(R (R (R Z7768 u28 28) u116 116) u119 119),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4672,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5369,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1925,Z5859,Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R (R Z7256 u28 28) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R (R Z5475 u91 91) u107 107),Z1212,Z1212⟩,⟨Z2083,Z6806,Z2083,Z2083⟩,⟨Z3422,Z7465,Z3422,Z3422⟩⟩,⟨⟨Z620,(R (R Z4882 u12 12) u76 76),Z620,Z620⟩,⟨Z1579,(R Z5624 u107 107),Z1579,Z1579⟩,⟨Z2426,Z6895,Z2426,Z2426⟩,⟨Z3757,(R Z7641 u116 116),Z3757,Z3757⟩⟩,⟨⟨Z800,(R Z5215 u91 91),Z800,Z800⟩,⟨Z1762,Z5746,Z1762,Z1762⟩,⟨(R (R Z2661 u116 116) u119 119),Z7060,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z4104,Z7788,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4284,(R Z7815 u116 116),(R u1 Z13 1)⟩,⟨Z864,Z5274,Z864,Z864⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7113,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4744 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7302,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4832 u12 12) u76 76),Z386,Z386⟩,⟨(R u121 Z1279 121),(R Z5502 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2180 110),(R Z6845 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3498,(R Z7508 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4933,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z5659,Z1640,Z1640⟩,⟨Z2489,Z6941,Z2489,Z2489⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7734 u28 28),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4360 u91 91),(R (R Z7844 u44 44) u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z5306,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1853,(R Z5802 u107 107),Z1853,Z1853⟩,⟨Z2838,(R Z7150 u116 116),Z2838,Z2838⟩⟩,⟨⟨Z294,(R (R Z4778 u12 12) u76 76),Z294,Z294⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5433 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2038,Z6758,Z2038,Z2038⟩,⟨Z3317,Z7378,Z3317,Z3317⟩⟩,⟨⟨Z440,(R (R (R Z4850 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨(R u84 Z1431 84),Z5545,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6862 u119 119),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3606,(R Z7577 u119 119),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z716 7),Z4997,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5695,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6988 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R (R Z4013 u12 12) u76 76) u107 107),(R (R Z7752 u28 28) u116 116),(R (R (R Z4013 u12 12) u76 76) u107 107),(R (R (R Z4013 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4596 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5351,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7179,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4798 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5460 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2070,Z6785,Z2070,Z2070⟩,⟨Z3373,(R Z7443 u119 119),Z3373,Z3373⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1499 u125 125),Z5603,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z6883 u116 116) u119 119),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3668,Z7612,Z3668,Z3668⟩⟩,⟨⟨Z758,Z5044,Z758,Z758⟩,⟨Z1741,(R Z5721 u107 107),Z1741,Z1741⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7018 u44 44),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4045 u12 12) u76 76),(R Z7774 u116 116),(R (R Z4045 u12 12) u76 76),(R (R Z4045 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,Z5375,Z1024,Z1024⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5870,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4815 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),(R (R Z5480 u91 91) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),Z6811,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3428,(R Z7470 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z628,(R (R Z4886 u12 12) u76 76),Z628,Z628⟩,⟨Z1588,Z5628,Z1588,Z1588⟩,⟨(R Z2448 u107 107),(R Z6899 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3800,Z7653,Z3800,Z3800⟩⟩,⟨⟨Z808,Z5242,Z808,Z808⟩,⟨Z1767,(R Z5755 u107 107),Z1767,Z1767⟩,⟨(R Z2665 u119 119),(R Z7067 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z4200,(R (R Z7792 u44 44) u116 116),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4304,(R Z7823 u44 44),(R u1 Z17 1)⟩,⟨Z882,(R Z5279 u107 107),Z882,Z882⟩,⟨Z1824,Z5785,Z1824,Z1824⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7127 u119 119),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4748 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z7323,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4837 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5512 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2210 u44 44) u171 171),Z6849,(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,⟨Z3505,(R Z7518 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u110 Z682 110),Z4944,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5667,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2498,Z6952,Z2498,Z2498⟩,⟨(R (R Z3996 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4404,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5322 u91 91),Z917,Z917⟩,⟨Z1862,(R Z5810 u107 107),Z1862,Z1862⟩,⟨Z2847,Z7155,Z2847,Z2847⟩⟩,⟨⟨Z298,(R (R (R Z4784 u12 12) u76 76) u91 91),Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5437 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z6764,Z2047,Z2047⟩,⟨Z3322,Z7404,Z3322,Z3322⟩⟩,⟨⟨Z460,(R (R Z4854 u12 12) u76 76),Z460,Z460⟩,⟨Z1447,Z5566,Z1447,Z1447⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),Z5009,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5704,Z1712,Z1712⟩,⟨Z2560,(R Z6995 u28 28),Z2560,Z2560⟩,⟨(R (R Z4018 u12 12) u76 76),(R (R Z7758 u28 28) u119 119),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4628,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),Z5358,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1911,Z5843,Z1911,Z1911⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z7213 u116 116),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,(R Z5466 u91 91),Z1196,Z1196⟩,⟨Z2075,Z6790,Z2075,Z2075⟩,⟨Z3382,(R Z7448 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1556,Z5610,Z1556,Z1556⟩,⟨Z2404,Z6887,Z2404,Z2404⟩,⟨Z3691,(R Z7616 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z774,Z5196,Z774,Z774⟩,⟨Z1753,Z5728,Z1753,Z1753⟩,⟨Z2623,(R Z7034 u116 116),Z2623,Z2623⟩,⟨Z4060,Z7779,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z141,Z4720,Z141,Z141⟩,⟨Z1046,(R Z5382 u107 107),Z1046,Z1046⟩,⟨Z1951,Z6716,Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7274 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4819 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),(R Z5484 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),Z6818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z7474,Z3445,Z3445⟩⟩,⟨⟨Z637,(R (R Z4891 u12 12) u76 76),Z637,Z637⟩,⟨(R Z1601 u91 91),Z5635,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2453 u107 107),(R Z6915 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3824,(R Z7658 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z814 1),Z5247,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5761,Z1788,Z1788⟩,⟨Z2678,Z7073,Z2678,Z2678⟩,⟨Z4228,(R (R Z7796 u116 116) u119 119),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4328 u91 91),(R (R Z7828 u44 44) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5288,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z5791 u107 107),Z1831,Z1831⟩,⟨Z2826,(R Z7132 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z265,(R (R Z4770 u12 12) u76 76),Z265,Z265⟩,⟨Z1103,(R Z5419 u91 91),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7357 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4841 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5518,Z1328,Z1328⟩,⟨(R u124 Z2282 124),(R Z6854 u116 116),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3521,Z7536,Z3521,Z3521⟩⟩,⟨⟨(R u110 Z693 110),Z4951,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1666 1),(R Z5673 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6964,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7743 u28 28),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4468,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5332,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1869 u116 116),Z5817,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2851,(R Z7163 u44 44),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4789 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R Z5448 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,Z6770,Z2055,Z2055⟩,⟨Z3327,Z7416,Z3327,Z3327⟩⟩,⟨⟨Z473,(R (R (R Z4859 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5576,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6871,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3645,(R Z7594 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z739 71),Z5017,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,Z5712,Z1724,Z1724⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7003,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4023 u12 12) u76 76),(R (R Z7762 u28 28) u119 119),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4648,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),Z5365,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1921,Z5851,Z1921,Z1921⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z5470 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2079,Z6795,Z2079,Z2079⟩,⟨Z3388,(R Z7457 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4877 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1563,(R Z5617 u107 107),Z1563,Z1563⟩,⟨Z2411,(R Z6891 u28 28),Z2411,Z2411⟩,⟨Z3750,(R Z7631 u119 119),Z3750,Z3750⟩⟩,⟨⟨(R Z783 u12 12),Z5204,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,Z5739,Z1758,Z1758⟩,⟨(R Z2635 u179 179),Z7055,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4090,(R Z7783 u44 44),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4736 u12 12) u76 76) u91 91),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1058,(R Z5389 u107 107),Z1058,Z1058⟩,⟨(R u110 Z1959 110),Z6720,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z3031 57),(R (R Z7288 u44 44) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4823 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5489 u91 91),Z1235,Z1235⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6826,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3470,(R Z7482 u119 119),Z3470,Z3470⟩⟩,⟨⟨Z647,(R (R Z4897 u12 12) u76 76),Z647,Z647⟩,⟨(R Z1605 u91 91),Z5642,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6924,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3868,(R Z7692 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5263,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5765,Z1794,Z1794⟩,⟨(R (R Z2691 u20 20) u60 60),Z7077,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z4244,(R Z7801 u116 116),Z4244,Z4244⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30008 ok30008)
