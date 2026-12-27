import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98966248185908) (lf 7010456384819777716246) (lf 90117)) (node (lf 129204227498147) (lf 1053962166686400540) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 1080969472141819968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058031) (lf 1130500274231050272) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1663115) (lf 981894679258415176) (lf 999883785980543002) (lf 1663115)) (node (lf 8855301943827497320592) (lf 864790090139303988) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 1053968763756265548) (lf 14430134419) (lf 14430134419)) (node (lf 66528440295513) (lf 1103489672657010736) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10256777031044682629126) (lf 1116991673835913268) (lf 7674755366246876266558) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 8633941017687197483062) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 9150666047623862812768) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 7453151213295266594824) (lf 3277077) (lf 3277077))) (node (node (lf 123156108083344) (lf 864790088797028380) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161633475) (lf 963872580610719802) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012188368994) (lf 1103489670241091596) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342661) (lf 7010456379322219577356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 119856096296988) (lf 7453250300183650320406) (lf 1335435)) (node (lf 103915728511147) (lf 1117024657037197340) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1117002666804412488) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792259289136) (lf 1103478676735262756) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187979) (lf 136348770959444) (lf 909815092638990368) (lf 1187979)) (node (lf 29140480991253) (lf 1008905279020564532) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 1035947767908483156) (lf 14430134423) (lf 14430134423)) (node (lf 2007229) (lf 134702925807678) (lf 2007229) (lf 2007229))) (node (node (lf 10268893321) (lf 1117002668952191048) (lf 10268893321) (lf 10268893321)) (node (lf 864795044787683500) (lf 1080963973643927606) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123160269340878) (lf 9150666053121420951658) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195173) (lf 6493947543058389352456) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 1116992771199516700) (lf 12013887651) (lf 12013887651)) (node (lf 109964384813188) (lf 8634103149472806371386) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500738633) (lf 1130517865612050452) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277145) (lf 7453340366678639755276) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 8781559988681230073878) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 9150449846254446313516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 8855473093253559795784) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 1103486373450989606) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 128651317035019) (lf 7453340380972290916390) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 9150548929844295155764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438565960) (lf 126452293746772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3219847) (lf 134703731114058) (lf 3219847) (lf 3219847))) (node (node (lf 102264984453258) (lf 1053959970750283862) (lf 102264984453258) (lf 102264984453258)) (node (lf 864796144299327662) (lf 1026920779055136822) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214564843680) (lf 1130496974085505032) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178801) (lf 855758701897170952) (lf 3178801) (lf 3178801))) (node (node (lf 15369281669) (lf 1053947873035026460) (lf 15369281669) (lf 15369281669)) (node (lf 126458200129730) (lf 9150485886046581620800) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407411765419) (lf 1130514567211335702) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391851) (lf 675621314945531924) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1188989884648439812) (lf 102263910137914) (lf 7453250302382673575962) (lf 1188989884648439812)) (node (lf 1369155863667154988) (lf 9150620983040286703660) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1080987069898670280) (lf 981902372551442508) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8523817079) (lf 1130507971483648042) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 128653061865500) (lf 8191264189316566958122) (lf 7748434236364146507923)) (node (lf 1581239) (lf 1116991672091082804) (lf 1581239) (lf 1581239)) (node (lf 1126020317460381850) (lf 1008926171754922074) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260681) (lf 138004682096728) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1117019161626607718) (lf 2080595991) (lf 2080595991)) (node (lf 12953559201) (lf 8486367067296275890234) (lf 12953559201) (lf 12953559201)) (node (lf 57731139018789) (lf 1130534357481406472) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7231790286609372577804) (lf 3391803) (lf 3391803))) (node (node (lf 11208532105) (lf 131948912148508) (lf 11208532105) (lf 11208532105)) (node (lf 14027399305) (lf 8855419045659984740416) (lf 14027399305) (lf 14027399305)) (node (lf 62129856929871) (lf 1130511268944838682) (lf 62129856929871) (lf 62129856929871)) (node (lf 3252619) (lf 7453277320681902964756) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 10201686100) (lf 8781343815899115896854) (lf 548871)) (node (lf 8633859947400709554314) (lf 1035951066443415580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 1008916274136842312) (lf 5167996997) (lf 5167996997)) (node (lf 1080995317913796782) (lf 1130511269347491872) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797112474035109892) (lf 119856096297036) (lf 738678305724858400) (lf 9887797112474035109892)) (node (lf 3557187603) (lf 9150449850652492824628) (lf 3557187603) (lf 3557187603)) (node (lf 5704933445) (lf 1080992560946430028) (lf 5704933445) (lf 5704933445)) (node (lf 206716307046488) (lf 1130517867491098672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118207768879251) (lf 102264782618682) (lf 8781560010671462629438) (lf 118207768879251)) (node (lf 105015911276699) (lf 8265042165009354391606) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 1035953267077333092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 5682272789415183171592) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 1008905279020367900) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 1080966172667183162) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577847527) (lf 1130525561656688652) (lf 16577847527) (lf 16577847527)) (node (lf 3342667) (lf 7010483400919983849484) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 125353654517788) (lf 7453277321781414592534) (lf 1597603)) (node (lf 103915460059277) (lf 819749695819005996) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 8634040106774604464200) (lf 1695947) (lf 1695947)) (node (lf 1085498367919390896) (lf 1130514568150859812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695883) (lf 1053962166686400519) (lf 7453277329477995986980) (lf 1695883)) (node (lf 99517816152213) (lf 1080962874132234292) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 1035951066443415636) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884563640414) (lf 134702925938750) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805780617) (lf 126454038577228) (lf 10805780617) (lf 10805780617)) (node (lf 69823350956091) (lf 8412697182392592056374) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 1130480481410842632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 693629115311538184) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275619) (lf 102260219002908) (lf 55528894275619) (lf 55528894275619)) (node (lf 125357748953220) (lf 8855473085556978401338) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282196226605860044872) (lf 1103512760522489876) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277151) (lf 909804096448970764) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 1026919677798285323) (lf 720660608680460314) (lf 13221568645)) (node (lf 16040468655) (lf 981879282807177260) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292552) (lf 9150666034429723279432) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 98966247473180) (lf 8191264187117543702566) (lf 1812111379)) (node (lf 12819292311) (lf 8486511179185817124916) (lf 12819292311) (lf 12819292311)) (node (lf 6376087627) (lf 1117024657037197396) (lf 6376087627) (lf 6376087627)) (node (lf 3285391) (lf 138002266128458) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236565) (lf 1053962169773539418) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 1035927978309894198) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 1130507969201946632) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 8191264170624869285896) (lf 3309873) (lf 3309873))) (node (node (lf 1324114368157466630) (lf 109956263641116) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933703852101) (lf 1008911876090331200) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 134700241584150) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 7010456383720266088468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10268778629) (lf 1026922976333217799) (lf 7453277323980437848090) (lf 10268778629)) (node (lf 16174686383) (lf 9150666019036560490540) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906933904) (lf 1008926169741606988) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800679) (lf 1103496269324222506) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 810742501127651372) (lf 93465468403754) (lf 46732801187861)) (node (lf 1581237) (lf 8043618185729653817398) (lf 1581237) (lf 1581237)) (node (lf 745501) (lf 8855491117547673960538) (lf 745501) (lf 745501)) (node (lf 3195149) (lf 134706147213416) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1117024659184746608) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 864793391492759610) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1103466580496564236) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 8191020978444014092300) (lf 3244351) (lf 3244351))) (node (node (lf 1450149) (lf 119852807913500) (lf 1450149) (lf 1450149)) (node (lf 50033081294923) (lf 8634103152771341254720) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324327) (lf 134700509888538) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 7453367392674450538516) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 105562444922908) (lf 7453223278585886048278) (lf 548883)) (node (lf 1417261) (lf 1035953265466703900) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1117002666804346952) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 1130525562998865952) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 79174300680324) (lf 136348770959436) (lf 765699903489130528) (lf 79174300680324)) (node (lf 12148170915) (lf 8043681235024925491252) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1008923970718318676) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 134701986414640) (lf 2056379) (lf 2056379))) (node (node (lf 117657945956498) (lf 981890282084319296) (lf 936859779073704010) (lf 117657945956498)) (node (lf 9224227824150619963546) (lf 1035927976699068470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664121374) (lf 1080989263351119972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 6493929528659879837704) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 837769590141796380) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 8265123232001670463546) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1130488178797658132) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293521) (lf 738667310608580620) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 131950724382748) (lf 7453340372176197894166) (lf 1409359877)) (node (lf 130304007577741) (lf 7379535393577343860780) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958095) (lf 981894678385999944) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 1130525563267301412) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1026943867054456839) (lf 7453367401470543560740) (lf 10805715085)) (node (lf 1499191) (lf 1008905279020630068) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 123153758814292) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018097) (lf 1103492972534120516) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 125354526933076) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 9150566945342316298294) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288929) (lf 1103466580228128776) (lf 6510288929) (lf 6510288929)) (node (lf 3162411) (lf 7453223270889304653832) (lf 3162411) (lf 3162411))) (node (node (lf 10773348923200854310916) (lf 1080966172666970140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430101705) (lf 9150639005135377612858) (lf 14430101705) (lf 14430101705)) (node (lf 58830516477995) (lf 1130494776001740822) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 6051207677487115059220) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 837769595577647158) (lf 6272640667264605274138) (lf 11074183301)) (node (lf 12819226791) (lf 1035922479140995116) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078755400) (lf 119852807913548) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 109961363914780) (lf 7453277332776530870314) (lf 10403094675)) (node (lf 105015642841255) (lf 1026919679543509044) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107521051) (lf 8855446079352376918102) (lf 6107521051) (lf 6107521051)) (node (lf 3416479) (lf 134704133898320) (lf 3416479) (lf 3416479))) (node (node (lf 1946378253) (lf 1117015863091724384) (lf 1946378253) (lf 1946378253)) (node (lf 175926223028256) (lf 1080963974583681078) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 1103496267042521096) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 5534689831825006821388) (lf 3424565) (lf 3424565))) (node (node (lf 12282355879) (lf 1117002666804314140) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 981890277923520576) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 1130491477735243802) (lf 15906726117) (lf 15906726117)) (node (lf 3441009) (lf 7453205263087864905748) (lf 3441009) (lf 3441009)))) (node (node (node (lf 900803498022609028) (lf 1053944576715079738) (lf 7453340374375221149722) (lf 900803498022609028)) (node (lf 16174686381) (lf 9150404814656219037748) (lf 16174686381) (lf 16174686381)) (node (lf 5704933443) (lf 1026943867054456908) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 1103503965905731626) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 1116987275789402156) (lf 7674755358550294872112) (lf 810731505810817156)) (node (lf 16711688345) (lf 8855274924974350483510) (lf 16711688345) (lf 16711688345)) (node (lf 696397) (lf 8486529217773582450784) (lf 696397) (lf 696397)) (node (lf 3211535) (lf 5682227753418909384712) (lf 3211535) (lf 3211535))) (node (node (lf 1297071879269629980) (lf 94563100622876) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 11880144581317376901187) (lf 102260219150394) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1099004218327990436) (lf 1103472078054785036) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 6272568601973985820684) (lf 3375425) (lf 3375425))) (node (node (lf 96768164659336) (lf 128649974677532) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 8634112159970596012096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143666995278) (lf 1130534358689366042) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3219847) (lf 909808495569223700) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 9328754716) (lf 7674593214670058078230) (lf 1204357)) (node (lf 26941055082509) (lf 1080990361923141660) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1026930672914825288) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 1103473179177041956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253963) (lf 123154631229524) (lf 855771896036704288) (lf 253963)) (node (lf 12282388627) (lf 9150485879449511854132) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 1117010363385823316) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105589) (lf 1103489673596534846) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 109961364013128) (lf 111057654448202) (lf 84122774184073)) (node (lf 12685107381) (lf 981884780365381686) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195727) (lf 1053968765098475622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 8781325793804024987656) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 1008906378532012060) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 981886981804605498) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 1103478675661520916) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391829) (lf 7453250294686092181516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 94563637493767) (lf 8781532967083465801750) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 837764097147093036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 8486529204579442917448) (lf 53331750412365) (lf 53331750412365)) (node (lf 1666396739890462770) (lf 1103475378334548006) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 1080989262411497483) (lf 999889283538681892) (lf 11879456905)) (node (lf 65425170161703) (lf 1080962874132299828) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 125352782102612) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 134703328591940) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 10201579604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935570974) (lf 9150593966940080570422) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 141302345375905) (lf 1103472077786349576) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309867) (lf 765686709349597192) (lf 3309867) (lf 3309867))) (node (node (lf 12148121765) (lf 981890277923356700) (lf 12148121765) (lf 12148121765)) (node (lf 15503909059) (lf 7896107289032050409536) (lf 15503909059) (lf 15503909059)) (node (lf 131407546245347) (lf 1130500273559961622) (lf 131407546245347) (lf 131407546245347)) (node (lf 3228009) (lf 7231799298206673846292) (lf 3228009) (lf 3228009)))) (node (node (node (lf 188423) (lf 1053942377691824182) (lf 747682206444732442) (lf 188423)) (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 128649974677580) (lf 132506252353737) (lf 132506252353737)) (node (lf 2040053) (lf 1130534359494672422) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 119856968712220) (lf 8781505956480817807402) (lf 12013723795)) (node (lf 135802505322647) (lf 8855491096656953032756) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1035945570495938646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 134705073340504) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1080989265095950436) (lf 2214846491) (lf 2214846491)) (node (lf 12953575585) (lf 864793388674187322) (lf 12953575585) (lf 12953575585)) (node (lf 15772475619) (lf 1103503963624030216) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 6124985642184786214924) (lf 3408183) (lf 3408183))) (node (node (lf 127005875364007) (lf 123151745384476) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 105561572671552) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 1130500273828397082) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 7453232284685629177876) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 1053947873035026443) (lf 909811793030365210) (lf 614411)) (node (lf 12953460881) (lf 8633913994989921583156) (lf 12953460881) (lf 12953460881)) (node (lf 6107586627) (lf 123153758814284) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 1103512761998884906) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 963869286505037876) (lf 8781560002974881234992) (lf 98966046916740)) (node (lf 34638576050203) (lf 864791189650931766) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 8634112177562782056544) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 8781280757807751200776) (lf 3326223) (lf 3326223))) (node (node (lf 123705863905425) (lf 1035922479140667420) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235326147) (lf 1026922976333365306) (lf 15235326147) (lf 15235326147)) (node (lf 57731273482279) (lf 1130496974353940492) (lf 57731273482279) (lf 57731273482279)) (node (lf 3547567) (lf 8781325796003048243212) (lf 3547567) (lf 3547567))) (node (node (lf 10994736873683535806474) (lf 981902372551442460) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129207314800843) (lf 8855491103254022799424) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090855) (lf 1130494776672829472) (lf 132507192090855) (lf 132507192090855)) (node (lf 3408255) (lf 999880487445659668) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 102264783069242) (lf 7453178242589612261398) (lf 155653)) (node (lf 129205167038635) (lf 1117012562409111580) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 1116998269160849472) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 1103486373048336416) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155085) (lf 5637767175) (lf 84669375381530) (lf 1155085)) (node (lf 1466419) (lf 8043645206227906461748) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1080990361923141708) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 1130511270421233712) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256777044238822162438) (lf 1026920780799967286) (lf 909831584239665214) (lf 10256777044238822162438)) (node (lf 105016045559979) (lf 9150449851752004452406) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 1117015861346893920) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 7674512142180183867400) (lf 3162391) (lf 3162391))) (node (node (lf 123158188531864) (lf 900818886352863260) (lf 123158188531864) (lf 123158188531864)) (node (lf 15235375299) (lf 981886979388637242) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1130514566540247052) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 7453178237092054122508) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 123154631229468) (lf 7674611229068567592982) (lf 1597579)) (node (lf 97318390292621) (lf 131949851967516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 109959619182664) (lf 1712335) (lf 1712335)) (node (lf 132507191877809) (lf 1130500274499485732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433745) (lf 1008923973604081750) (lf 1071944679627096096) (lf 1433745)) (node (lf 169328347856932) (lf 1026919677798481972) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577716439) (lf 1117012562409111636) (lf 16577716439) (lf 16577716439)) (node (lf 1941693) (lf 138001460691006) (lf 1941693) (lf 1941693))) (node (node (lf 88520954912905) (lf 109961364357192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 1116992771199762486) (lf 1564735) (lf 1564735)) (node (lf 122610177982670) (lf 1080992561886003306) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227941) (lf 7231817306008113594376) (lf 3227941) (lf 3227941))) (node (node (lf 15235113123) (lf 100064014286876) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 9150611983537613340730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 134700107235348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178845) (lf 855760900920426508) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9463472261) (lf 837768496066019380) (lf 999881586957287446) (lf 9463472261)) (node (lf 11879702699) (lf 900814489111822380) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 9150620998433449492552) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 1130507971215212582) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252833928) (lf 128652189614186) (lf 7453367402570055188518) (lf 7674638256168252833928)) (node (lf 12282388647) (lf 9150566944242804670516) (lf 12282388647) (lf 12282388647)) (node (lf 12691900403601495457864) (lf 1080992560946430036) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227907) (lf 138002265997386) (lf 3227907) (lf 3227907))) (node (node (lf 119857170497674) (lf 1080981568514555990) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935583414) (lf 8634112154473037873206) (lf 105565935583414) (lf 105565935583414)) (node (lf 140752589553824) (lf 1103478674856214536) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211569) (lf 882780299661443080) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113556504708) (lf 1080969471201902620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200178888) (lf 900825487046672448) (lf 126458200178888) (lf 126458200178888)) (node (lf 129207851638955) (lf 1130517865746268182) (lf 129207851638955) (lf 129207851638955)) (node (lf 3162479) (lf 8781325800401094754324) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1188989884648439812) (lf 102263910203450) (lf 7674611231267590848538) (lf 1188989884648439812)) (node (lf 167133284139057) (lf 8855491092258906521644) (lf 167133284139057) (lf 167133284139057)) (node (lf 1008921229322158224) (lf 1008923970718318668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 1103489672254357546) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 131951596797980) (lf 909820590197129258) (lf 1220629)) (node (lf 12953510041) (lf 7084387493895012302902) (lf 12953510041) (lf 12953510041)) (node (lf 794715) (lf 8634112174264247173210) (lf 794715) (lf 794715)) (node (lf 3293449) (lf 134705073422430) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 126454038773862) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 8633941019886220738618) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603338648727339076) (lf 1103463281961631756) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440955) (lf 7453151215494289850380) (lf 3440955) (lf 3440955))) (node (node (lf 1450151) (lf 136347495530524) (lf 1450151) (lf 1450151)) (node (lf 114912455598217) (lf 981890280339488832) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574823) (lf 1103492969715548186) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375481) (lf 792714904183635988) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 94567328481308) (lf 7453205264187376533526) (lf 155659)) (node (lf 8633913991695816810634) (lf 1080987063388209180) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 1026930672914759752) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 1130514567882424352) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797121270128132100) (lf 123154631229516) (lf 7453232291282698944544) (lf 9887797121270128132100)) (node (lf 3959873587) (lf 900818886621462580) (lf 3959873587) (lf 3959873587)) (node (lf 5704933397) (lf 128651317035084) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477940) (lf 134701986283568) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118209782161559) (lf 981886983549435962) (lf 999903577189843006) (lf 118209782161559)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 8855491123045232099428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 6051207670890045292552) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 1026919677798285340) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 1116994970223018042) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911015) (lf 134699570495500) (lf 16040911015) (lf 16040911015)) (node (lf 3440975) (lf 7453205258689818394636) (lf 3440975) (lf 3440975)))) (node (node (node (lf 873787397950750852) (lf 126453166161948) (lf 792716003695263766) (lf 873787397950750852)) (node (lf 103915728511141) (lf 8043600165833586163756) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 8855401035659521736776) (lf 14966972619) (lf 14966972619)) (node (lf 9445818464107209818288) (lf 1103496268921569316) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 792723700276658212) (lf 1695919)) (node (lf 12685058213) (lf 98964502839348) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553951382) (lf 1053965465221333076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640382) (lf 138001460822078) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 720660063086346376) (lf 117657945423956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 8486484158687564480566) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018337) (lf 1103463281693196296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 8781343808202534502408) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 981886979388424220) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181635) (lf 9150620990736868098106) (lf 13893181635) (lf 13893181635)) (node (lf 13282196226605860028488) (lf 1130534358286712852) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3318163) (lf 909804097522712588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1026919680415924276) (lf 6125057707475405668378) (lf 10000375941)) (node (lf 11745452199) (lf 94566456328236) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540220488) (lf 1080973870188331080) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023603) (lf 1130517866820010022) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 100065759117340) (lf 909818391173873702) (lf 5570207763)) (node (lf 12282290327) (lf 8486529193584326639668) (lf 12282290327) (lf 12282290327)) (node (lf 6376087579) (lf 131949851967572) (lf 6376087579) (lf 6376087579)) (node (lf 3293443) (lf 1130534361910591562) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 119856969007194) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8855491097756464660534) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1103489669972656136) (lf 6778806339) (lf 6778806339)) (node (lf 3326257) (lf 8781559980984648679432) (lf 3326257) (lf 3326257))) (node (node (lf 1324114369164140550) (lf 109956800512028) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729796874309) (lf 1026926274868248640) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224435015574619766954) (lf 137998776467478) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3309935) (lf 7453178241490100633620) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10268844169) (lf 1026922976333217803) (lf 7674638252865355120666) (lf 10268844169)) (node (lf 132504104607919) (lf 7084369478396991160372) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898621072) (lf 1026940568519524428) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523800663) (lf 1130517867088445482) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836931262867980292) (lf 94568201224236) (lf 7453340386469849055280) (lf 10182836931262867980292)) (node (lf 1482905) (lf 8264979114614571089974) (lf 1482905) (lf 1482905)) (node (lf 794709) (lf 1053962168028708954) (lf 794709) (lf 794709)) (node (lf 3244301) (lf 138004682096744) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 819749693805658140) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 900822185156345914) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1130488178260787212) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 666609717644263436) (lf 3277119) (lf 3277119))) (node (node (lf 11879620745) (lf 123151745450012) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 8855464081656258527296) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1130525562596212762) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473785) (lf 882786896731209748) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 109960491499548) (lf 738672808166719510) (lf 548899)) (node (lf 26941055131685) (lf 1080989262411497500) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 109959619117128) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 134700912672800) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 9329164364) (lf 7453277327278972731424) (lf 774698310208405636)) (node (lf 12148170899) (lf 8412616116499787612212) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 1026938369496236116) (lf 5704818709) (lf 5704818709)) (node (lf 2105595) (lf 138000521297968) (lf 2105595) (lf 2105595))) (node (node (lf 117659959230615) (lf 1053947876122378304) (lf 8191291228506517274698) (lf 117659959230615)) (node (lf 9224218816401005428890) (lf 1080963973643862070) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424395685918) (lf 1117018060370149476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 7453160220494521352200) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 864791188308672540) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 8412697184591615311930) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1103472078591655956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 7453232280287582666764) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 136348770959388) (lf 855766398478565398) (lf 2483101701)) (node (lf 103915460010125) (lf 837764093791649836) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 8634085142770878251080) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 134701181108260) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1026943867054456843) (lf 7674755351953225105444) (lf 11879456909)) (node (lf 34638307680295) (lf 1026919677798547508) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348809) (lf 1035953265466703956) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018081) (lf 1130514570298343492) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437673615379) (lf 126454038577236) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823216705591) (lf 981884782781349942) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1130488177992351752) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 738665111585325064) (lf 3195179) (lf 3195179))) (node (node (lf 11611185315) (lf 102263037575196) (lf 11611185315) (lf 11611185315)) (node (lf 15503843529) (lf 1053944575842664506) (lf 15503843529) (lf 15503843529)) (node (lf 1630363545429098570) (lf 1103475377260806166) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 6124994653782087483412) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 100064886882358) (lf 6494001596149522546714) (lf 13221666949)) (node (lf 16040452263) (lf 1053936877918912556) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 123151745450060) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 134701315325990) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 10201169948) (lf 792726998811541546) (lf 12013707411)) (node (lf 105015642841239) (lf 8855473082258443518004) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 9150593984532266614870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 138002668781648) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 123155503890528) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1116992771602710582) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 1130517864806744072) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 5682263784414951669772) (lf 3473717) (lf 3473717))) (node (node (lf 15503581351) (lf 5637767196) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 1008911876090396736) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 1130493676758532122) (lf 15906726061) (lf 15906726061)) (node (lf 3457393) (lf 720657310145576980) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 1116994971498381370) (lf 855768597501820954) (lf 106507)) (node (lf 106114751766673) (lf 7084387492795500675124) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 1035951066443415628) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 837768496938434612) (lf 909823887658270768) (lf 83572884127876)) (node (lf 2039961) (lf 9150422830154240180278) (lf 2039961) (lf 2039961)) (node (lf 696349) (lf 8855464099248444571744) (lf 696349) (lf 696349)) (node (lf 3244303) (lf 7453115184498247565320) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455674396) (lf 94563637493788) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1614019) (lf 963872580610654266) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 1130493675819008012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 6493929530858903093260) (lf 3408193) (lf 3408193))) (node (node (lf 1400875) (lf 131948912214044) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8855473088855513284672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584177088541573198) (lf 1103472079396962336) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3416479) (lf 8781559987581718446100) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 5637373959) (lf 747680007421476886) (lf 1335429)) (node (lf 1351106279510458404) (lf 1117019159478976540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1035937872303784008) (lf 7449731147) (lf 7449731147)) (node (lf 62129454063665) (lf 1130494776941264932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647179) (lf 125353654517844) (lf 882793493800976416) (lf 647179)) (node (lf 12550824099) (lf 900818889976905780) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 117656200593492) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 1130511271360757822) (lf 2105581) (lf 2105581))) (node (node (lf 10268893333) (lf 963880281621315656) (lf 1071967769371279434) (lf 10268893333)) (node (lf 12685107373) (lf 1008906378532257846) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 9150666050922397696102) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 6051225685288554807304) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 1026920777309929500) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 8412724206189379584058) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 1103489670777962516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 765688908372852748) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 981879282806915079) (lf 7674755344256643710998) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 864785691555921964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 8855464086054305038408) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 1130496976098770982) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1117018061242564708) (lf 7453250308979743342630) (lf 14026940553)) (node (lf 65424633159703) (lf 1116991671688134708) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1053968763756265556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 1103512763743715396) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 981902376712224854) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719620923932702) (lf 8486529194683838267446) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 140752589668560) (lf 1130493675550572552) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375405) (lf 7453277314084833198088) (lf 3375405) (lf 3375405))) (node (node (lf 11611185285) (lf 1008911876090232860) (lf 11611185285) (lf 11611185285)) (node (lf 15503909071) (lf 8043681241621995257920) (lf 15503909071) (lf 15503909071)) (node (lf 131407546245323) (lf 1103486372377247766) (lf 131407546245323) (lf 131407546245323)) (node (lf 3309929) (lf 7453160227091591118868) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 864793387331960839) (lf 8781397861293667696666) (lf 319495)) (node (lf 62126769446957) (lf 8412697176895033917484) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 131948912214092) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 1103478677137915946) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 123155503644700) (lf 7453367404769078444074) (lf 14161207443)) (node (lf 135801968320663) (lf 9150639001836842729524) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868874) (lf 9150666042126304673878) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178761) (lf 138003608223832) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1117018062114979940) (lf 2214846487) (lf 2214846487)) (node (lf 17248559295) (lf 8043645209526441345082) (lf 17248559295) (lf 17248559295)) (node (lf 15504007331) (lf 1130525561388253192) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 6272559594774731063308) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981531652258) (lf 125351037075484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 8265123235300205346880) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1103486372645683226) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 747678907909849108) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 1053947875249963072) (lf 909811794104107034) (lf 1155211)) (node (lf 16174817457) (lf 8855274923874838855732) (lf 16174817457) (lf 16174817457)) (node (lf 102157552558725185994768402) (lf 1035953265466703948) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 1130534359763107882) (lf 16577650871) (lf 16577650871))) (node (node (lf 98966248267908) (lf 1026919681288339508) (lf 999895880608448560) (lf 98966248267908)) (node (lf 32439015923739) (lf 8043645207327418089526) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 8855473106447699329120) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 5534689829625983565832) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454617) (lf 1116987273641295900) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663171) (lf 1053944574500241466) (lf 1663171) (lf 1663171)) (node (lf 61029942616103) (lf 1103478675124649996) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457347) (lf 6125012663782550487052) (lf 3457347) (lf 3457347))) (node (node (lf 10994736881380184383498) (lf 1008923970718318620) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 981897982089117834) (lf 9150639008433912496192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192090831) (lf 1103475377931894816) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441023) (lf 1071938082557329428) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 10201235463) (lf 693636811892932630) (lf 286725)) (node (lf 129205167055019) (lf 119855223881756) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448843) (lf 109956800544840) (lf 5436448843) (lf 5436448843)) (node (lf 131407411994799) (lf 1130507970812559392) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 42334217805837) (lf 5637767179) (lf 1071941381092212762) (lf 42334217805837)) (node (lf 3691421747) (lf 8412580087702768582708) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1117019159478976588) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 1130514568956166192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256777044239291965446) (lf 1035927980054724662) (lf 8191264200311683235902) (lf 10256777044239291965446)) (node (lf 103916399648923) (lf 864791192469504054) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 8855473108646722584676) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 666607517547266056) (lf 3211543) (lf 3211543))) (node (node (lf 123158188531856) (lf 98961147199516) (lf 123158188531856) (lf 123158188531856)) (node (lf 1613893) (lf 1026922976333430842) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 1130517865075179532) (lf 16040911075) (lf 16040911075)) (node (lf 3195211) (lf 693631314334793740) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 125351036682247) (lf 765694405930991638) (lf 1335443)) (node (lf 103915460059301) (lf 136347898544156) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 8265105225299742343240) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011731837136) (lf 1130507971080994852) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1695889) (lf 1117010364661170262) (lf 7453232293481722200100) (lf 1695889)) (node (lf 169328347856916) (lf 1035926877187440692) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038103) (lf 119855223881812) (lf 14967038103) (lf 14967038103)) (node (lf 1153058959936815292) (lf 1103503967247908926) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10805780629) (lf 10201235532) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244535) (lf 100064014532662) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1117021358905032810) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7453178234893030866952) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 864793387331960860) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1026922978078392378) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 134700107366420) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162463) (lf 7453367388276404027404) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 981883684142137396) (lf 7010483408616565243930) (lf 10000343173)) (node (lf 11879702695) (lf 900814491930394668) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 9150639012831959007304) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 1103489671985922086) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1117024657037197319) (lf 7674755353052736733222) (lf 1204243)) (node (lf 12282388631) (lf 981883683269722164) (lf 12282388631) (lf 12282388631)) (node (lf 12691900407449987481672) (lf 1117021358502264916) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3252619) (lf 1130525565817438282) (lf 3252619) (lf 3252619))) (node (node (lf 119859250946186) (lf 1117010365533585494) (lf 119859250946186) (lf 119859250946186)) (node (lf 105565935583406) (lf 8855473083357955145782) (lf 105565935583406) (lf 105565935583406)) (node (lf 1859683) (lf 1130500272620437512) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7674755336560062316552) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 1116998268757737500) (lf 1368103) (lf 1368103)) (node (lf 126458200178882) (lf 105558754033728) (lf 126458200178882) (lf 126458200178882)) (node (lf 9224444023324234498250) (lf 134700241453078) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3244399) (lf 6272586620770541846548) (lf 3244399) (lf 3244399)))) (node (node (node (lf 145140366778374) (lf 981886982677020730) (lf 765696604954247194) (lf 145140366778374)) (node (lf 11879702701) (lf 9150638997438796218412) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 1080981565829988428) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147479) (lf 1103492970789290026) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 136349643374620) (lf 8781559999676346351658) (lf 29139004465171)) (node (lf 1499289) (lf 837769591349788726) (lf 1499289) (lf 1499289)) (node (lf 745557) (lf 8855473103149164445786) (lf 745557) (lf 745557)) (node (lf 3326217) (lf 138003608305758) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1080992563630833770) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 8855301948771138011194) (lf 12953460897) (lf 12953460897)) (node (lf 1603338648727339044) (lf 1130484879725854732) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162431) (lf 7674512144379207122956) (lf 3162431) (lf 3162431))) (node (node (lf 11879637129) (lf 8456339484) (lf 11879637129) (lf 11879637129)) (node (lf 114362699776136) (lf 8412724209487914467392) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856897103) (lf 1130514567479771162) (lf 62129856897103) (lf 62129856897103)) (node (lf 3408249) (lf 7453340371076686266388) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 100064886702108) (lf 720658409657204758) (lf 286731)) (node (lf 8633913990596238000266) (lf 1117015860944044060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436448837) (lf 1035937872303718472) (lf 5436448837) (lf 5436448837)) (node (lf 1080995317913600174) (lf 1130517866417356832) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81000834017453136196747268) (lf 125351037075463) (lf 747685504979615776) (lf 81000834017453136196747268)) (node (lf 3959840803) (lf 900818887158333492) (lf 3959840803) (lf 3959840803)) (node (lf 5973385285) (lf 1117024657037197388) (lf 5973385285) (lf 5973385285)) (node (lf 2056427) (lf 1103503966308384816) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 1053944577587494970) (lf 104460584681534) (lf 118209782145171)) (node (lf 9224227824150620029098) (lf 900819989488533558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418591) (lf 1053967665586847844) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326231) (lf 6124994647185017716744) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 1116991671687872540) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 102263037788218) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781927) (lf 137998105378828) (lf 16577781927) (lf 16577781927)) (node (lf 3178833) (lf 720652912099065868) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 128652189450268) (lf 792716004769005590) (lf 1089541)) (node (lf 97318390243469) (lf 8633895976193365557292) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731607728) (lf 1130517866685792292) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113261375783050) (lf 1117012563684425818) (lf 7453340379872779288612) (lf 113261375783050)) (node (lf 12148056213) (lf 963869282075836468) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 1103512763341062206) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 119856968712276) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 8634058111277509328950) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1103464381204840456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 7453205256490795139080) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275589) (lf 1008908577555300380) (lf 55528894275589) (lf 55528894275589)) (node (lf 14430052547) (lf 1035930177333149754) (lf 14430052547) (lf 14430052547)) (node (lf 1925227) (lf 1130488178931875862) (lf 1925227) (lf 1925227)) (node (lf 3342687) (lf 8781559983183671934988) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 1035926879670681652) (lf 7453223280784909303834) (lf 11074117765)) (node (lf 12819226795) (lf 963864884029325356) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078771788) (lf 1117002667207360584) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056419) (lf 134701315194918) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 102264782405660) (lf 8781559997477323096102) (lf 1812127763)) (node (lf 16577388711) (lf 8855464075059188760628) (lf 16577388711) (lf 16577388711)) (node (lf 6107586635) (lf 136347898544212) (lf 6107586635) (lf 6107586635)) (node (lf 3318163) (lf 134704133767248) (lf 3318163) (lf 3318163))) (node (node (lf 2214830107) (lf 1026943870544150624) (lf 2214830107) (lf 2214830107)) (node (lf 35738356162593) (lf 9150639002936354357302) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1103492968507588616) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 999873890375893000) (lf 3375413) (lf 3375413))) (node (node (lf 10847144912192639614982) (lf 1026930672914726940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 1035933474257207360) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444022773874507946) (lf 1130534358420930582) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3342703) (lf 693635712381304852) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13490069641) (lf 1053944574500093959) (lf 792718202718519322) (lf 13490069641)) (node (lf 12953460909) (lf 8043600170231632674868) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1117012562409111628) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 134701583630378) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981046450943836164) (lf 963864888458526764) (lf 7453367408067613327408) (lf 10182981046450943836164)) (node (lf 1581209) (lf 8412553067204515938358) (lf 1581209) (lf 1581209)) (node (lf 794701) (lf 1080983765792981082) (lf 794701) (lf 794701)) (node (lf 3293453) (lf 5460866824533992112136) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 837764092583575580) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 900822185693216826) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260036) (lf 1103469879031496716) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 8781316788803793485836) (lf 3309887) (lf 3309887))) (node (node (lf 1351817) (lf 125351037141020) (lf 1351817) (lf 1351817)) (node (lf 58829979639883) (lf 9150611986836148224064) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 134700510019610) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539321) (lf 7674755343157132083220) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5100503047) (lf 6494001593950499291158) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1117018059967332380) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 963880277192114248) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 137999447556128) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567664820362) (lf 117657073008724) (lf 792721501253402656) (lf 94567664820362)) (node (lf 12550856883) (lf 8486403092794760036404) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 1053959967663112276) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056429) (lf 1103512762401538096) (lf 2056429) (lf 2056429))) (node (node (lf 117659959222418) (lf 105563317846080) (lf 936859780147445834) (lf 117659959222418)) (node (lf 9224227823600260169882) (lf 100064014467126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658223678075989245982) (lf 8855491124144743727206) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 7674521149379438624776) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 100060658843676) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8634058113476532584506) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1103473178103300116) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277139) (lf 7674593209172499939340) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 9329164316) (lf 8191210135125922136086) (lf 4630585349)) (node (lf 130303739076749) (lf 8043618180232095678508) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1103512761596231716) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1117015862219309152) (lf 909817290588504100) (lf 14026940557)) (node (lf 30239992635415) (lf 1035926877187506228) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 1080989262411497556) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952545) (lf 1103496271069052996) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738740763) (lf 131951596798036) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 8412724203990356328502) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 1103469878763061256) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7453232278088559411208) (lf 3244331) (lf 3244331))) (node (node (lf 15369281699) (lf 105558217064476) (lf 15369281699) (lf 15369281699)) (node (lf 15503909065) (lf 1116994970625966138) (lf 15503909065) (lf 15503909065)) (node (lf 1630363545429098538) (lf 1130496975025029142) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539301) (lf 6272568606372032331796) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 7453232287984164061210) (lf 13221798021)) (node (lf 16040583343) (lf 1116987273641623596) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 125351037141068) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 137999850209318) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 10201235484) (lf 7453340383171314171946) (lf 14161191059)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 8855464093750886432854) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 1103512764549021776) (lf 3482023) (lf 3482023))) (node (node (lf 2214830101) (lf 1035953268822163556) (lf 2214830101) (lf 2214830101)) (node (lf 106115691421857) (lf 7379562422871689527354) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 134699301928968) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 5903624713299868942348) (lf 3522869) (lf 3522869))) (node (node (lf 15503646887) (lf 117653516156956) (lf 15503646887) (lf 15503646887)) (node (lf 57730333810761) (lf 1026926274868314176) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177957) (lf 1130494776270176282) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 7453223277486374420500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 102263910547514) (lf 8191210137324945391642) (lf 221195)) (node (lf 132504104607917) (lf 7379535397975390371892) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151171) (lf 1080987063388209228) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 134701583761450) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966248267922) (lf 900818891721736244) (lf 8191264192615101841456) (lf 98966248267922)) (node (lf 1116998272919437464) (lf 837769594705231926) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 630813) (lf 9150612004428334268512) (lf 630813) (lf 630813)) (node (lf 3260687) (lf 7674476113383164837896) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516225564) (lf 981879282806915100) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13624713411) (lf 981886979388571706) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 1130494775330652172) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 7453160222693544607756) (lf 3440961) (lf 3440961))) (node (node (lf 58827831877675) (lf 136347495596060) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 9150620994035402981440) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584177088541540430) (lf 1130493677161185312) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3359103) (lf 936830092259754004) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 5637373963) (lf 8781397859094644441110) (lf 1597573)) (node (lf 1351104630041640972) (lf 126452293746716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 1053952271081701448) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138960) (lf 1103475378200330276) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647199) (lf 126450682986507) (lf 7674755349754201849888) (lf 647199)) (node (lf 12550824083) (lf 98961684267060) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 1008926169741606996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105533) (lf 1130514569895690302) (lf 2105533) (lf 2105533))) (node (node (lf 88520954929289) (lf 1008916277895102536) (lf 114356189331536) (lf 88520954929289)) (node (lf 12953559213) (lf 1026920777310175286) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708973774) (lf 1080990362862747750) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 6125012661583527231496) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1035927976698888220) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1008908579568877626) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 1103492969312894996) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178841) (lf 7453277316283856453644) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 981879286095626284) (lf 909809594007109654) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 864785692092792876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 9150611991234194735176) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056437) (lf 1103478676869480486) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 1080992560946429959) (lf 765703202024013862) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 98964502904884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1080990361923141716) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1130534361507938372) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1008923974476496982) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832541726) (lf 8634103147273783115830) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709957996704) (lf 1103473177297993736) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391789) (lf 7231979435594699227144) (lf 3391789) (lf 3391789))) (node (node (lf 15369347237) (lf 1026926274868150300) (lf 15369347237) (lf 15369347237)) (node (lf 117661570236610) (lf 8265042170506912530496) (lf 117661570236610) (lf 117661570236610)) (node (lf 131407411962059) (lf 1130507970141470742) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342697) (lf 7674521155976508391444) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 864793392365174842) (lf 6494019610548032061466) (lf 1122313)) (node (lf 167130062790700) (lf 8634103141776224976940) (lf 167130062790700) (lf 167130062790700)) (node (lf 132505178546321) (lf 136347495596108) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007221) (lf 1130500274902138922) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 125354526933020) (lf 7674755355251759988778) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1053941277307781172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 1117010363788755030) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211529) (lf 16442523736) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 125354527146084) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8265006138411358617658) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 134699302060040) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 6493920523659648335884) (lf 3522871) (lf 3522871))) (node (node (lf 11879637157) (lf 126450682920988) (lf 11879637157) (lf 11879637157)) (node (lf 14027399365) (lf 8412697187890150195264) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 1130507970409906202) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473779) (lf 7453250299084138692628) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 109960491532360) (lf 8781559990880253329434) (lf 1269899)) (node (lf 16174686353) (lf 837768495193604148) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 1080989262411497548) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 1103486374122078256) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237015) (lf 1035926880543096884) (lf 7453367415764194721854) (lf 1237015)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 1035951068054077536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 5682263782215928414216) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454609) (lf 819754091852234780) (lf 123708011454609) (lf 123708011454609)) (node (lf 1728707) (lf 1080966172667117626) (lf 1728707) (lf 1728707)) (node (lf 61029808365607) (lf 1130500272888872972) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195205) (lf 6272586616372495335436) (lf 3195205) (lf 3195205))) (node (node (lf 10994736881380117200906) (lf 1026938369496236060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1053955576127045770) (lf 1053947874377547840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090799) (lf 1130496975696117792) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539327) (lf 1071938082557460500) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 10201235467) (lf 8191048005539336503318) (lf 548869)) (node (lf 6862972516324592599178) (lf 1026943867054456860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 981894675969966152) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796814) (lf 1103489671583268896) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652997285959254020) (lf 9328820300) (lf 7453223284083444187168) (lf 9887652997285959254020)) (node (lf 3959857203) (lf 8633941016587685855284) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 126452293746764) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161176) (lf 1103496269726875696) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279781031942) (lf 1080963976328511542) (lf 909831585313407038) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 900819986669961270) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 9150621013826612281444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 8781316786604770230280) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453030032) (lf 98961684070428) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 42336097181763) (lf 1035930175722389562) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007335) (lf 134699570364428) (lf 15504007335) (lf 15504007335)) (node (lf 3244363) (lf 8781343810401557757964) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 125351036682251) (lf 8781415873493153955862) (lf 1597587)) (node (lf 95119232770189) (lf 9150395803058917769260) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 8412679177889687191624) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837104) (lf 1103489671851704356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433739) (lf 1008926172627337306) (lf 7453250307880231714852) (lf 1433739)) (node (lf 169328347742228) (lf 1053941275965358132) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804653068439) (lf 1026943867054456916) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826438225983) (lf 1130525565012131902) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876937) (lf 117657945423948) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244511) (lf 963870384271835190) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338081) (lf 1117024657439916144) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 7674539163777948139528) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338083) (lf 102259682131996) (lf 29140078338083) (lf 29140078338083)) (node (lf 125357547602052) (lf 8634112156672061128762) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196222757368004680) (lf 137998642249748) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244383) (lf 7674755338759085572108) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 1026919677798285319) (lf 7453205266386399789082) (lf 11074084997)) (node (lf 12819243183) (lf 94563637755948) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 1053952272424058952) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 1103492970520854566) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 94568200896540) (lf 909818390100131878) (lf 1543675923)) (node (lf 12819292327) (lf 8412724202890844700724) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 128651317035092) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 134703731245130) (lf 3260675) (lf 3260675))) (node (node (lf 981886983751221386) (lf 117657945751638) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105565935550638) (lf 9150620988537844842550) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040483) (lf 1103486371437723656) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 909801897425715208) (lf 3260721) (lf 3260721))) (node (node (lf 1324087979878400006) (lf 105561572507676) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1646665) (lf 981890277923455040) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498218) (lf 1130525562327777302) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3260783) (lf 6493947549655459119124) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9731907717) (lf 1008908580441292858) (lf 7231916395095520575514) (lf 9731907717)) (node (lf 12953460911) (lf 1053936879261270060) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898670224) (lf 117656200593484) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 10201579548) (lf 999892582073565226) (lf 29139004465157)) (node (lf 2039991) (lf 7896044233139708969014) (lf 2039991) (lf 2039991)) (node (lf 745549) (lf 1035947769519194202) (lf 745549) (lf 745549)) (node (lf 3178765) (lf 1130534363252768862) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 128653062029418) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 9150449853951027707962) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134550210374361710628) (lf 1130485979237498892) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211583) (lf 666609716570521612) (lf 3211583) (lf 3211583))) (node (node (lf 1368201) (lf 117653516222492) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 1130517866014703642) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424633) (lf 855765298966937620) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 102263909990428) (lf 6125057705276382412822) (lf 286739)) (node (lf 8633913991695749628042) (lf 123153758814236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 1080973869248512072) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 134700912541728) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774698310208405636) (lf 126450682920971) (lf 7453250305681208459296) (lf 774698310208405636)) (node (lf 12550840499) (lf 7896107282434980642868) (lf 12550840499) (lf 12550840499)) (node (lf 5973385237) (lf 131949851967564) (lf 5973385237) (lf 5973385237)) (node (lf 2056411) (lf 1130525564072607792) (lf 2056411) (lf 2056411))) (node (node (lf 100065759912082) (lf 105563317502016) (lf 107759119564868) (lf 100065759912082)) (node (lf 9224227824150620029082) (lf 100061195894838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 9150666049822886068324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 6272568599774962565128) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 98964502642716) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 8043744288718243676218) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 1130534357749841932) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 7453223273088327909388) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 131948911755271) (lf 8781442895090918227990) (lf 872488965)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827023) (lf 963880279876485192) (lf 1827023) (lf 1827023)) (node (lf 1153054011597390000) (lf 134701180977188) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 9731940489) (lf 119856096591962) (lf 855774095059959844) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 981883680853753908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 1117015860944044116) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 1130534361105285182) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 32437673631771) (lf 123155503644756) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956063) (lf 8855419040162426601526) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288977) (lf 1130485978969063432) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 720650713075810312) (lf 3326247) (lf 3326247))) (node (node (lf 10773132750418740527108) (lf 1035930175722176540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503794371) (lf 8855491099955487916090) (lf 15503794371) (lf 15503794371)) (node (lf 61030076604459) (lf 1130491477466808342) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 76972793987084) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 738675007189975066) (lf 13221601413)) (node (lf 16040452267) (lf 1026915279752036396) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771784) (lf 117653516222540) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056371) (lf 137999850078246) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 105563317338140) (lf 999890383050309670) (lf 10134659219)) (node (lf 16577388695) (lf 9150611980239078457396) (lf 16577388695) (lf 16577388695)) (node (lf 6107586587) (lf 8412724221582542372950) (lf 6107586587) (lf 6107586587)) (node (lf 3326211) (lf 1130525566220091472) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 1035951069798908000) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1053942376819408950) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 1130514566271811592) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 74773770731528) (lf 3391797) (lf 3391797))) (node (node (lf 15503515811) (lf 1035937872303685660) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745221) (lf 963875879145603136) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177963) (lf 1103469879971020826) (lf 16175177963) (lf 16175177963)) (node (lf 3375473) (lf 7010483405318030360596) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13490135177) (lf 1053944574500093963) (lf 7231979445490303877146) (lf 13490135177)) (node (lf 11879686289) (lf 8633895980591412068404) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 119855223881804) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 138000118513706) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645083369476) (lf 981879286968041516) (lf 882802289893998640) (lf 10182981059645083369476)) (node (lf 2040001) (lf 8633913996089433210934) (lf 2040001) (lf 2040001)) (node (lf 794653) (lf 1117012562812010586) (lf 794653) (lf 794653)) (node (lf 3162383) (lf 5534653800828964536328) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 900814488306286620) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570650179) (lf 8043681238323460374586) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260004) (lf 1130491476795719692) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 6124994649384040972300) (lf 3350935) (lf 3350935))) (node (node (lf 1450121) (lf 126450682986524) (lf 1450121) (lf 1450121)) (node (lf 58829979607107) (lf 1026926276613275712) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584177088541573222) (lf 137999044902938) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3187075) (lf 909808494495481876) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 5100503051) (lf 7453232285785140805654) (lf 1138821)) (node (lf 24741897609229) (lf 125352782102556) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1008916274136907848) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 1130534359092019232) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 94567463469188) (lf 119856096297044) (lf 7453340377673756033056) (lf 94567463469188)) (node (lf 12282388643) (lf 8855337974269622157364) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1080981565829988436) (lf 1761367) (lf 1761367)) (node (lf 2056381) (lf 1130534360165761072) (lf 2056381) (lf 2056381))) (node (node (lf 88520954929301) (lf 109961363947592) (lf 999910174259609674) (lf 88520954929301)) (node (lf 12953559227) (lf 963870381587464246) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195735) (lf 9150639029324633423974) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 675614716802023432) (lf 3293467) (lf 3293467))) (node (node (lf 12013838499) (lf 100061195714588) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8855419042361449857082) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 1103475377126588436) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342675) (lf 747674509863337996) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 837764092583575559) (lf 882787996242837526) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 8633913990591875072044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 1008916276150272072) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1080989262411497479) (lf 909817291662245924) (lf 10805715081)) (node (lf 34638307581975) (lf 1053941275965423668) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1117018059967332436) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952513) (lf 134703328460868) (lf 17248952513) (lf 17248952513))) (node (node (lf 85231410240267290920763402) (lf 136349643374676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 8486511180285328752694) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345490593) (lf 1130491476527284232) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 7453250292487068925960) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565667) (lf 105558753935388) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843523) (lf 900825484228100160) (lf 15503843523) (lf 15503843523)) (node (lf 1630361895557480490) (lf 1103478675795738646) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457383) (lf 6493929535256949604372) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 1053942375476805643) (lf 7674593216869081333786) (lf 73735)) (node (lf 8781505959783715651750) (lf 94566456393772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353743) (lf 126450682986572) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056518695862450) (lf 1103512761730449446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 117657945423900) (lf 855777393594843178) (lf 10403111059)) (node (lf 135802505322663) (lf 1035926878798266420) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 9150611998930776129622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 1130534362313244752) (lf 3547567) (lf 3547567))) (node (node (lf 1946329101) (lf 1053967667331678308) (lf 1946329101) (lf 1946329101)) (node (lf 12953575601) (lf 864793388137316410) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 137997836812296) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 6051198665889813790732) (lf 3359031) (lf 3359031))) (node (node (lf 127005875298467) (lf 119852807847964) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1116998268757901376) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 1130496975293464602) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 738671708655091732) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 981890281211904064) (lf 7674755346455666966554) (lf 352267)) (node (lf 132503030833297) (lf 8412553066105004310580) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151123) (lf 1117015860944044108) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 138000118644778) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 98966247735348) (lf 909823888732012592) (lf 810731505810817156)) (node (lf 1531963) (lf 864791189114060854) (lf 1531963) (lf 1531963)) (node (lf 12839366270349736509468) (lf 1026943868799320160) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3293455) (lf 630578720528236552) (lf 3293455) (lf 3293455))) (node (node (lf 1297089473536073758) (lf 1026915279751708700) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 14161584323) (lf 1008908577555447866) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1103475376589717516) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 675616915825278988) (lf 3522881) (lf 3522881))) (node (node (lf 10994520700901422022666) (lf 8456405020) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99740291233317385788735498) (lf 1035933475868033088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538450182222) (lf 1103473178908606496) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3383707) (lf 8781587009179482718228) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 9328820252) (lf 6494019608349008805910) (lf 1204363)) (node (lf 97318390292645) (lf 1117021358502264860) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879407095882) (lf 1080973869248577608) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1657386792662138928) (lf 1130496975964553252) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1216014782356865030) (lf 126453166162004) (lf 909815091565248544) (lf 1216014782356865030)) (node (lf 1482805) (lf 981883680853688372) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 1026940568519524436) (lf 14967038163) (lf 14967038163)) (node (lf 2007277) (lf 1130517868430622782) (lf 2007277) (lf 2007277))) (node (node (lf 10805780631) (lf 1026930676404617288) (lf 1071978764487606360) (lf 10805780631)) (node (lf 12685058221) (lf 1035927976699134006) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373646) (lf 1117019159881777254) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277089) (lf 6272586614173472079880) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 1080963973643681820) (lf 15235080355) (lf 15235080355)) (node (lf 125357748953282) (lf 8486529196882861523002) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454227529) (lf 1103496267847827476) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227993) (lf 792710506137124876) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 1053936880133685292) (lf 909809595080851478) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 8633941012189639344172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 1026930674659786824) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 1130500274633703462) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 1117021359777448042) (lf 7453277330577507614758) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 8412679166894570913844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 1117019159478976596) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 1130517869235929162) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1026938372986011734) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 8855464076158700388406) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589668512) (lf 1130494775062216712) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440941) (lf 7453340364479616499720) (lf 3440941) (lf 3440941))) (node (node (lf 15369412773) (lf 1035933474257109020) (lf 15369412773) (lf 15369412773)) (node (lf 126457663258818) (lf 8412616123096857378880) (lf 126457663258818) (lf 126457663258818)) (node (lf 131407411962027) (lf 1103489670912180246) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359083) (lf 675621313871790100) (lf 3359083) (lf 3359083)))) (node (node (node (lf 145136138895364) (lf 900822189384204346) (lf 7231889373497756303386) (lf 145136138895364)) (node (lf 167133284016172) (lf 9150611975841031946284) (lf 167133284016172) (lf 167133284016172)) (node (lf 132506252353681) (lf 8456405068) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 1103486373719425066) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 126454038577180) (lf 909820589123387434) (lf 14161240211)) (node (lf 1499317) (lf 9150666023434607001652) (lf 1499317) (lf 1499317)) (node (lf 1126021967331803290) (lf 8634085152666482901082) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227913) (lf 134706147213400) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1080990364607578214) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 8412580091001303466042) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 1103512759717183496) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7010429357724455305228) (lf 3359035) (lf 3359035))) (node (node (lf 1368229) (lf 128649974611996) (lf 1368229) (lf 1368229)) (node (lf 13490495625) (lf 8634058116775067467840) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574827) (lf 1103489671180615706) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539315) (lf 765693306419363860) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1400971) (lf 109960491597896) (lf 8781587012478017601562) (lf 1400971)) (node (lf 132504104607889) (lf 7379562419573154644020) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 1117018059967332428) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 1130507971886301232) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 1080962876816883764) (lf 882809986475393086) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 8486367065097252634678) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 9150639026026098540640) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 7231790284410349322248) (lf 3227925) (lf 3227925))) (node (node (lf 105563922038928) (lf 837768490630152220) (lf 105563922038928) (lf 105563922038928)) (node (lf 1859779) (lf 102263037722682) (lf 1859779) (lf 1859779)) (node (lf 65428391780391) (lf 1130507969470382092) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227973) (lf 6493947545257412608012) (lf 3227973) (lf 3227973))) (node (node (lf 129204361732267) (lf 1117010363385823260) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398212746) (lf 9150666030031676768320) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192058063) (lf 1103478676466827296) (lf 132507192058063) (lf 132507192058063)) (node (lf 10201686044) (lf 6493947550754970746902) (lf 10201686044) (lf 10201686044)))))))
set_option maxRecDepth 524288 in
private def p37371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e4913c19b041d48961ee83a2a3a71a441ab82c7068509ce90c8e371cb2062c02d814504221a5c34a869104e6474c70b91ff1d2e08e41268349068a484e158834b2425488e8b8825c84e705141398e97048e1a44136834484e7486471b8e590316481c03d814504221a5c34a86910d1a096411c824d041e00948d78df100ea487c126920700f609cc910c4110159487e02d8691013e4724379834b0d8a0d0c39482b1038d48768e8834b24370ac41a15219a40e0134139921780f602428ecd1d90e4948560b080fea42709748b881c6a4231fbc392520f848e1a44906c3570689482e3f88710a40f051490282470d220d140a28357240b1a5c34a86910d1a08f4120807f049a481a139c1450d2e1a54348868d0142028c1a28273240a08f4904c241240f06541075205828a1a44051834504e63a5c1a580a501420844347868d016a02c405783ff1dae385c6b08ecb23a6015c03c91bea407027c38892018fe21bc28ffc691048e0d741a251fd8e3205ca8fdc09f23861c620a2d1c11cf61a448fd86c9028a3a5c1ab834305620b241638dcd1cb201640c781e903de071c71b8d610e4a00cc35e86db00bd1b263488359068905168e08e7b0d92084c71b82151b1e013403d86910d1e385c8e9808f236e051415882c9058e37c46e68e59019a47d60c791f4a3f71b248e08e7b0146029c1238e970426085471b8d8f23f3013404751f7819e043a8fac05b01fe47ce0e391f18e121f2439551eb81fe017c8eec70323b31fbc36d51b18e3623be3f886fc8d931a3c8d886c90d220d0c17288ee907b0f8403846c98d221b248f3483b884602b2364c34b238239ec34791b1107a20ec8ec8077014602ac1238e970d920d6470b51db8fee1f5a8d8d1c1236239ea8e0c6910d1a01fc8ed51b1a3820d2c8d891d90d1e01dc8ee8ee723e2028c05380ab04a2091c72c8e9700b647aa8f8c07706961a441a482b105aa396402d818f038e1c9439486bd0d8a1d0437991f104ba3a5a8f8d1d904f20d748f880ad0822027a8f8ce1700f601f46c78df10296202a8eec0772362476434891bb23ba0d2415882d51cb2016c0c791efa3be071a8f6c6c523d31bcc04f51e580f647860218092a3bb1a3c34680a70156472c8f051c1a3ba46c68ec86910d1e37348e08ee723d20d14055824d0a4639ec24b91e5018a03348d851e9a3823b9c6e6805923b21a3c1a591e90146029c0558247049a3a5c73d807723d71b248df8e1722823b5a8f4c69123cd47068e084d323ae37c28f3c2e10691479602c869106860d141588251020e3964385818f038e478e366872ca3831a443478ecb0102132c8e051e19be2134c1ff8eca8f831fcc3e051df8e5a027c36686f6a3bb1a441648342a3971a4434791caa3b7093410551d9a3a6385c8eb8df102c2373434882c906b20d0a8ebc6910d1e475603e8144a3a71a44347815902b637c46e6807d239547460c781c6a39f1a448e6c68f0289472e06b8146a39309748e3c09f238b1d048e1c7ef0ddd46fe347868d04ba1d0435e86ef013e104c8dc46c98d221a3c12e87410e8e1af436486ef0e3e027c8dd8ee70a3e14940ba91bf238305146f851bf8292052c6d58d8f237b012c04751bb8d1e1a3420c91b9a2ea3b2a8dbc6910fa7028c1a446d58daa1f4a8dac6610d5644a434151b38c9a19140ea858ea36337c48d7c6910d1e46b603e8146a35710bc291512d8cc244b28c6c42f0a751d76348825506891b5e36b875c833f46343af419d833a067c32b51a9a32a46768ce87f4a34f19843565185a30a1d7a8d2c68723470a948d0c7e5233f1fcc3a746d38fce1b4c3ba834ea33b1b643f186868d171964358868aa33719843435199832e00aa8cbc6d90ee1465633686aca3270d4415f87710eaf1fdc3ab519182de0d423a8c75106a21b4c3ba518f8fea46363fb874ca3170a1415247db8fb618e28c4c0df230f037432b51858fee1f8a8c1c6590d154606369875b057d1e6e3fb879aa2ff1a4418783110536082213fc7e90ea109ae13f826b015945f61268206a2f7092c104446b8d5218743fa87f70f9d118623080a508d545e6336832d057945de0ca8225040d0aa6252849f01c1034e15480d301e1452e1bd914aa2eb0204214837b080131ee63d8c8d991a16442ce8c84991b32342c98c8298f731fc63e859718f545ce12f91718e4a1fbc3a043138d220c6c189516f8d220c4a8b6c42f094a14723b2c7ef0ec945ae18e86a4a2d31f24384486380fe0c4c4314199815200aa0cbc1970332195a8b3c4290779459615680f0a2c702dc08e817ea2c31894317824922bf10cc056515d8c8e1944255444d882611328adc0b7023a06028acc4c7228245223d2c7ef0f49455e520831b16cd455629a9153884a11a25d9c68d0d222eca8a8c0bd0501453e3f7878ca29b0924307514b810210a41fd45398a721a928a4cd4f09a6356a8a3c4ab0cee451289dc08106ea44ea8a2c42307ba450e1b983bea28314d4212851ea27f108c1f083bea27b02ec1f1c3e300e144ee21083faa273108c1f083bca26f066c10351358d0a1594899c7e50f631fcc3d851318b164482897c45308b602b2896c68522571aac894c7e3224f1fdc3fa4cd181be050a656d127195a12c46685127896a12ec64b51258cce1a1a891c28b064a0bf2890c19b0496076a10dc25b0435) (ReplayFast.packedGroup 6 0xbb4685c2e506851b1634a86930d1a193432286270b1e342c70a457f831e016c348868d243e027c10986ef0de61af436287410e52499c8e8857f0af60ac415a834306960bbc17482630bc62b7469282a30f8b468434246c99ae61b4402d8145083601e43e291c10d9237f40ad809f0de61b1439492051a8207b473b8e1f0af6062c0e4520580b6056c04f86f30d8a1ca437786bd0db6017c0028e770af60722364c6910d920d64051834305ca05fa3e2c6d100b6051420d80790f8a48bc10892051cee185c8e391d724594816902807b042235cc3688145083601e491786910d1a093410786c9004a06248d7921f236f056c0b08dd09ae71b440a2841b00f21f1491792310d221a346b98db500fe0934105820f0d92084401281891b5e46bc6d68159243d35ce2d78d72a3471ccc924825e9ae71a54349868d0c9a1914313858f1b96342e30b857b1a29338e1098d7296871a345a78b4b0bc62d0a56cc03100bd1b460a29231245e1f146718e3b0b5e1a4419191b71bf20d641a182e705be1b423a7d1a30d091b4634a86930d221a3432686450c7a189c2c78e550c2e34545d78d2115b22fcc2c9828706a2342c3b9856f0da206943a782a2a36f0514918922f0f8a338c71d85af1b62016420d80790d2a1a4c348868d02b6027c37786bd0e82189c72a861704c60d2c1a182e512c9338e6d88059083601e4348868d00fe0934105820f042200948d78dd502c2471c30b8e548f8b338c91891b70f8a4a2c72446e98fe21ba28e3d1c704bd4a2e346868f22e91f160a287c5236e1a3c346857b22ea3b228f6c2b123a146de8e587c5246205148db8dd50af637ba8dbc145236e16bc3e284d123d91b6636c87f50d5947b634a86930d1e1a348f65289a4aa3b3a8edd2551b111ebe31c91db0f5d47b667585e30c4e33a28dbd1cb246e1f140a2922f24621a44347868d1c76375c02d917524aa399c739841b02ca134c04f86ef0de21bcc35e86c10d8a1d0438887850e5246dc8f681c705620d0c1a58263250f178c2ee8ceaa3db0844346868f22ea399c20d86950d26003c009818b02720fdc1f88e1f0bba17a40428ced115e35e445e862aa36f016c20d809f0de21b043c286ef0d7a1d0490f825f002617741fb47c5a396051491792310d1e1a348ba92550f8a338c71d8e731bae399c20e807900b64954739869102ca46dc04f91c90de60d2c36283430e520ac40e551b7a4aa39cc269816500f2016c04f821100f2016c34886f10de61b0436287110f0a1ca40e581c90562003c00991b7069204e41f880a7010a02546bc4ce38d22093416483488f8b49548e58145245e48c43e291ed0b5e4a146ea8ce31ca14a1603b805b031e499c941c1f924ff1c9c93ac7f10e65338e0a29231245e1f148f685af0d1e1a34326864509a6163c67151ed80ee4954346868f22ea472c6f28e491d8a05940c7841d243d22a6021883c8f8b01dc92a868d0d1e45d48e58211042608543e286190c2e22a48f6523da47a1ca2454c68f0d1a16bc941927500b649fc454527588364a0c03b9275250a1b1439492671ca94a1603d86f3013e05946e988bd1bcd4a0e6c48e311d9e49f603d88bd809a49e23e2d255239649f420d85af0be21f143628729117a3944940c05b24cd22f634a86930c4e1a3c34688bd19d2499c93fc4d31ba949f603b92550d1a1a3c8ba91cb23db37947248ec500b6499c20e91eca4f701ec93cc0b5011d49de04083fea4eb01dc6ba8d6b1b1247b493352738dde1fbc37352718d221a345d685df174d49be040842107fd49862109260a3db1ca40b291eca4db1c94933526b8d9a097a934c189041d499e0c781c8a4cb0844049526180f61a3c34683fea4bf0d640bf52578d2e1a54929c1ed0472024a917d25700f648c471f814524ca499c72e91e70156494c9179260a4a7063c02d925f2396376492e805b0e521b14379809f02ca494c74751e78d22479a933c691049a479a932c6910d1a01d403b8dd91cba46bc1269263804a083a930d25d00b61a4404f86f30d8a1ca493082b10692093472e818f24bd498602d86910d1a071c8e881891cba09341075257828a49749188e3f00b61a449028d7d238201cc72e925724c2027c1a480ab245e1a3c8e58dd902ca49447475261831e016c37986c50e52497e0e492598af63a4a92bd231028a495c7448e3f240a470472e818f00b60ac40e387290d8a1bcc6be807324ba496404f525d8d1e1a3420d925ba2ea3a1292cc68f245e472c6ec816502b23a3c8a08e00a4af38fc90291c11cba063c02d82b1038e1ca436286f31afa01cc20b809f245e472c6ec816524aa3a3a8e5c07d2395495621792538d1e49462528522a45f475c91751e7a3ce0d12769c6190c2e3b4a927d1751bc9493602f800301fd48e620b9238a497021c12e86e924931fc43a152478102491621080aca48748fc04f523ba476027a600c7e10e0d2fce3468c0117f217a45f952418d2a1a4c313523f8e0e48f63f086f2a4771bd48b480fea473027c30c86f704c21b363668748a46f01d403b8dd6a46b0134919c07b012548c61288691058e0d22917cdd902c236e2916cdd702c236d28dec07b237948ae3f78702a4530164913c0332433017c8e1c09f23861b6a903c7c90e2909ce348868d244d051634b86950d221a340a2920700f648641398251241e)) (q (ReplayFast.packedGroup 6 0x29ba461c7ef0e82097243dc87b0d8a2b746ee886d0d2e1a54346869106660adc5338d251b5a043c012820f1bae08e494281bd1bde164c686487b8d8a2b746ee886d0d2e1a543468691146e2bbc5d882b71b5a043c012820f1bae08e494281bd1bde164c5d0486f9baa1b1456e8ddd10da1a5c34a868d0d2228b46e8887b176628dc438886f16c60cb45778a6f0e520b943f0873503f6375c107819504822306058817e90f728b46e88add1baa1b146ec8ddd10da298c158805b0d1a21ec1948327118629bc39687250f561fbc37b874104be184c58088c1013d2c063468411015a183405f8df1082e379a537c05b0d1a1a44537487b80b61a34348887b04ba1d143f0872914df47440e392691bad28b656e8a2d1baa016c3628dd91bba21b4347868d02ba0d3443c8bdf17fa47242848a5da4aa37aa516cdd51bba193c322868d0d2236b416e82b714c62bba3afc35706851b16436875f06ae21b43af92ad0d891d7e537868d0ebe3774516827104da298c52e83291a4618f432686950d1a07a41738def0ade34942ce8d0c94bb1d7c52e8dee945b1d7c6ee8a6f0d1a299c1948333147e0b84516475f94de193c322868d2396078c16e875f14c609b4532ca67066628b2531c68d14c60c941998bfc94c71a345a7832916011d7e326863d03d21a542b791cb0c9e19140f182dd0d261a347558a5d0ebe28b459e8271169616748c18b4c8ebf29bc12c828b0ebe0bfa52ec68d0c9a18f40f486950ade29740f18645147e2fa4138826517f216448e68bf08ebf0d3c8cb875e94bb09b4177827b14c629742ce8a6494df1a343488a3704e209b41328baf16c61b1453791cb0d221a345d78bb30c7a193c32686450d2a078c0f482dd0ade2bbc5d0832d1d5616445d391cd8b1e29e6218860c94df2ecc31e864d0d2a1a343488ddd065a2bbc0f482e71bde15bc5d8859d174121b656e886d14de2ecc31e864d0d2a1a3434891cd1bba07a46e9856f174206ac53c82e905be2d8c8f3c32d15dd21b68eb886ca39b1a343488871239946be8d082a290db37645378add1bba1a3434888710422479c051886d1ba6084c10c8dd71ad6083400d809290db29bc56e8ddd1bb2479c346869110e208440ef91af1baa02ac6ee8dd90d221a34437886d1766375c12b818f03fa1cd439987e10fe21ca43a191d124ce0cb42bb92af84c6184c30351e78d221a34537886f10e221b45d982110416375c1098dd303be37546f7818f03fa1cd439987e10fe21ca43a191d124ce0cb42bb857b04c637c430986089a3319ac27f86ac94df29bc56ed2ad23cd29be56e8a6f256a1d7c3fb87711a3239fc0f48e25069e4afa68ccadd14de37741088d191cc24ad43af87f70e9a084c95792b9850e0a8a56ed1d715b94ace74e841b1d5d346603e868d0d2234628d7c19504192b761588a6f0d223774956834894df0844346869115ba29bc1588333064a230c5fe91d71bae0834012819b1baa0adc176810f1b5934661068025235d29be95a875f0fee1d3495d8d19065229ba68ccadd064634648e592b2950f06241064a6f8c7a193434a868d14de0b8416f8a87054606942b792bc94df18f432686950d1a2c0453782a3034a4ae295dcadd06464aea95ad2b506462b74180828b25770a1c95991cb1a320ca43468a6f0d1a2a1c16f8b00a567084434686911bae01fc106820b0036065405182431ba6376410c80931ad52b7610891d725762b7419492c12566077c0f48d331baa37bc6ec805723a208543928d6b0fde01ec026874104c6186c93c8de6a5870f4c01a8062a583374c95fc63d0c9a1a54346856f257a2c0459e81ab14dd4af617082df150e06ac5f44add8c7a193434a868d169e4af46e982df15b94af634688c3042207a41708dd917fa08541a68d6b257a374295dd1d70646084434b86930d1a0ccc19288c317fa4aec0f48dd906ce08546b592bd816247e295dc63d0c9a1a543468dd305d22b7656e81ab0ade343295cc1ab0ade2cf268cc63d0c9e193432286950d1a2d3c16e82e705be077c0ea8d2515ba15bc68c86631a1a06ac2a392b78b2644d295ac2ff05160a1c95752b383de07b46ec82131ba54abe95792b1a3ae3772957c691255a0d143468a6f85c20ba453752ad84aa091c2bf52ab85160ccc17f52a9816246f23fac7f70fea469a953c6fd0fe21b72952c28705fe1d7c3fb87e30d094a8e6eb85af1bc945268a48d32a54318bc306529f884e02b294ec4330a3d4a6e05791e4a53309548f352978592043a94ac12906b202dc0bf419f850e067a8dbd1b71b5a05646d75201813e4804399522f8fde1cc2671d22f19c635e2949c68f0d1a45d473352918696098a947c7e10e514a3607f8db4a45f086410a8e1ea45b1c7490fc7e10dbd2b6602d8ad8a43b1a3c346841b240935ce02c809f247e041a2bfd2310d1e1a342bf8d73240b45d47244d738afe051491792310d2a1a4c3268645240a189c2c7928b1d92185c2bd895e833f0a8c0cf82fe9a2b1fdc3af46d1814605fa364c3df00e11b1634883448d8309341a246bd8d1e1a3493b457f828a1b242d78d730da2106c03c922f246215fc0ad81610d7a1b141ac86950d261a3432686450c4e163c360825b1a2a15ec8eb8dee8d831a345f88bf30bc62ff235ec18f00b61a440fc87310e661af436087410e4e487412e52058d22) (q (ReplayFast.packedGroup 6 0x4d54347868d26d20ffe040842b07fd4da60b1935526ca4dac9b4933524aa01fc533933926c648729b4c16326aa01d402b868f013e1bcc3f0870726d248e492a842f26ee36d29b4c07502c6015c04f86f30fc21c1c9aa868f26f2134492a842f26d237029bcc0570d1e49542178db126ef148c066849702014dd602b92d1020a36e29b9c18923bd4dc63478693085e147c05680c1017a150a9b7c07502c61a3c71d9255085e4da46da536d884a148a9b5d35526ca0c8c347864f0c8a1a343488e7b1d9601fc5338e5926d6104c1f692551dae0b746e6914110f2033415b8e1715de04c45d9536b9cf601fc5338e5902c601d43479255085e37349b4c523019a0adc24b8d72a5cb1bbc3f786db25ce4b929b2c43326ca4d9e12992e2a6cb10cc0b1934324aa4d7c71d8db526c70adc8f553618d1e10cc291849702c601d492a935f1c764d746da535f8d261a54346824f0c1a4d3431753438d1e10cc29184970a3e058c03a86930d1a0964124860d0c4649542a180bd015a01fc7338e3b268636d4209935d819a0adc6b953558d1e1a348ba9354975f17a45d752bd84864af29adc1fd001e04da9acc081084203040564eaf828a3aba981c02f01152e7675f86930d221504705852d173938a602b868d0d2201fc533820f1c9200a40c481951c52027c01986ef23be1fbc2bb9302a6af487c39a535589961344762517184c645c48e8532b80ae1a34348820f032a4cac71853538f1a112a433c52d10cd4d467428e6706461a5c34986950d2202fc05a8e0b06ce4d3e6c1823d145f0854517534d8d2e1a54346869100fe082c10780ad032a4d2298ac05726294d2e3098262a69302d412053478c224d162bb91dea657027c019932aa4c339cc6bc8e6b09a6498473353439cba188c73553419b7a370499fc3ef26454b8635392e08df31be404f533d9b8e134c6e0533b9dce134c8dc53399b9a106c6e05337a4724b8c99ad293083639ea8dcc68f0d1a46e2999c68f0d1a3a9c8ba84d31d394cc694984d31ce54cbe353833ca65b027c995c6ef0fde1b6c031532980ae0402993c13709d204f2992c273254637c2991c5af07ed281634786a709a62812990c52d229d4c7e90f878ea63b16bc98d52e38d1a4b8a1f7c2f90022004c09e83ef03f94c6e2688b94a633084c73053178dde027a98ac00500c528be1a682f9145d4c4e04f91c70dde1fbc3a092dd1cc2084c7125311a46e375c0c791dea49f1a3c3468419249d4c3e04f834d238b4714131530d85f22e42985c68f0d1a1064984d1751d394c1e8ba8ec4a60b0d345f153038db64be2980c68f0d221a9c17c84cb17314bfe2d78b94a3bf477c0e452d78d1e1a3420d92d6a5ab4b5404f52fd8b5e398297dc5db0afd4be61df83c700c54bde2bd8eaaa5eb1fcc3ec8638a5b31a3c34892d9064a0cb45cc4afb8d1e1a4457d8be306662d6a973c05725cd4bce17c8338a5e3487c3a252efa3860192976c37307794bae02b8064a5d312b40b952e78066017a972ce7b23ce38da971c58b0c214b862d78ec4a5bf015c96152dd869a098a96dc52d089d47ae02b924d0f561cb40e3800f000a47aa926c0570dc61c2c92651bb883a46ea91ed23d03954b66347869116660ca457452d7a2ea382a96ac6f50ed71f243b552d38832027a968ce7f056e36e2967c0cd02c201dc17c82b7026e3434966cc010e254b2e37b81f725931eac39c52c784921842962d2c51be1479e0ca91e6a58b0be473d477f8fc21dfa960c2431c754afe0679296a57b01ec34686910446082a95dc7ab0e2d4ad6939809ea55b1bc404f514f813e113c8a786eea507092431252699cba0be473f523980fe299a8fdcadd06a5479e346869100fe087c10651cfa45a05c28e6cb45066634728cbc057010e0184691d21f0dd5343606680fe97fb0be40fb4bf980ee07da516ca2d013d299e346869114cd2fc63fc8be98fe61d825d9c05702b605c407f8bb198021c725d0c7c90e6d2d3e0fc8b4d810e2d2e39c87ab0dd92cf603d80b3045a47e2580c17b0a852b763f3877494cf066c125820e94cb1eac3654a5da3f605d2516c7c90de9259e311860c90f71984342486d98021cd23f3c7e90fcd20fe37b809e8f331fcc3cc46c5850e0a92139c86d0d8a09cc41f91ce90f30d2c346869110f509ce56e868d0d22377443c8273069621ee53191e7176509ce4368add10f21b146ec82731bae48dc43d8dd5031e230e0fc885791861cc2139c6930d2e1b1456e8ddd10f228b41b382ed04e63764436868d0496093c6ea8df100b62c044b3868f0d1a0ccc19a86a710ae37ac91c91411bcd28b63468691145921e613986c51bb22b746ee886d0c9e191434682b103a2375416e805b05c20b94532824f1be221e46e8834d17fa1a9c52e48799be23764347868d1602299c5fe83350d4e37ac8a08de710f248e2580cdf11bb21a3c34986950d1a1a445d986a71bd645046f3862b14df18645d74a678d1a0ca44b34a6580b6375c91b8a3f831e21be94191d084e72b74362886d04e621bc6ea42739bba20fc346869104e621ec5328a3714ce0ca41708a3e94cb1a5c34a8a6490f7377434b869510f629960ef8238945b298c5b1487b8d1a1a445328a3690df21b4362883f038a21bc1a582e105de0bb443d483f8d2e1a54346807f00f608f441f487b8d8a3764436887b2446) (ReplayFast.packedGroup 6 0x4d1c04f86f50f921ea41ff868f0d1a1a448ba92e5140a0be45ca92e117312816346868f22ea058c03a8b7b140a4a4c1218e2896f73b3c73980c1268928160b183ff0d1e1a9c28a88af0a222814056824307fe1a3c32286931cde460c25a8cee940b030405e8b7b1c1a052c50252e582c601d402b809f0de21fc43c287330e220ffc34786911dae4b948dc80c105f2063c1f783f110ca04ec0fb8085042202546c753478d1a0924306862304ee392c735818f268d4e5e0b1800707fe01d402b868f0d2210c404f86ef0fde1b6c2118ecf1dae1a9c5cc82f91cd6479c9738e2ca6fb0be4986c3ef027613d41f84007800e4c349be8411082e104c9cb91b8a6fb4c34003807500ae1a3c2178523092e4e6a986c00707fe4c3420b8413268646e2986c163000e10d41ff807500ae1a3c349868d261a148c28f84972686027c37886f30fe21f8438887330f0a1c1c9bf937922ea49549ae93410a864dbc05e934580fe090c05653438d1e1a34348824922ea4dc49a1932b85f22192986c42f000d393e9be83f0800f0ffc03a80570d1e1a347278441000e3a9c721816522ea3a749a28eaf013e1bbc37887ef0fe21b6c3c2932b06d2004c9be83c726194d1634682490c2215dc7558e5587b24e8a220c68f0d1a10542099306800f058c72783ff00ea015c3478691000e027c37a87c90f5211047288e590d4e2e64457851105f214b471d8df90486363605e80ac88831a34347917500ea058c02b809f0de21fc43c283ff0d2236341eb934508820be45cc8e551dc1110637a87c90f521bc43f8878502c60ffc03a844125c94d161e3807502c6015c1b48013261b4d141df4d8d8de21fc438886ef0fde1b6c0b183ff00ea015c9868d8d05f23b6e09e800300c13956991939e9b1b1a3434791750dea1f243d486f10fe21e140b183ff00ea4b9476d86a70a2214a473782431c5209dc1f8844519d92dbe05e92fa800f058c1ff807500ae1a3c34686910492183430891750c2615dc13b80071b1a394472a8e3b07b20be404f8b9916de1bbc1da87ef171e1e3427f844e9b1b058c1ff807500ae1a3c348809f0de21fc43c293a307b23b2473b83f1080e0be46c68865016602b29d1c057013e1bbc3f786db00c600148ef400782c601d402b8007274639541ec932c84ef1a34348807f041609dc05653a38026058c03a805723bd393e1ff807500ae1a3c34680a9015610447278ea702ca45d42188e9d1d5e027c37786f10fde1fc437387852656001c9d18e61275316bc20283f4a7471a3434892bd041635fc108840701154cae99183f11cc2101c95e8d7e9c9f10441ff807500ae1a3c346869102c610c404f86f10dea1fc43e487850f5245d4995939d1c9e110417c932317324e7e3538ec488831a3c76d86a70a2211046374edb9d8a39cc1f892bd080e3622727c05707fe10c4208807502c6027c9ce86f50f921ea4727932b07ae0f1c37987e10e520da40098edb092e0f042bb81c89db7058c20885151db54e7637887f10e661c440b1807523724b941f7939c9c9f058c2088e511cb21a9c28885291c9d4cae346868f22ea1bc43f88785086a0ffc3498695261a4e7499586a719d630c41d98ce70bba1894676532b82c6104405580a907fe01d4995539d8de21fc43c28411014a02a41ff807523720fc420184071d7a363c0278090a6574cac76293231ce514563538514a61b1bbc3f786db26f94bee1b2817ea5df10d4349854107fe1a3c3488ee71c2e4b94296930ca4e3109405643ffa5de48c4977927107fe1a3c346917526ce4acc9ce52efa5de4e7c9d192faa74f1c640bb53a5819a4ca29d1d20f273d4e86123920ca73f4bbc2ed83ff0d1e1a349ce9355a2ea4aca977c3ff1d5e4bbc94c8eaea5df4d541ff92710d1e148c28f92ef273e149424b80750d1a390c9ca917524aa4d7c0ac8e9d1b7a39849ce83ed019a063c99487030e121fbc3e487190e6e05cc09881fca73f1a4c3468249272618343118542a5df10d49aa927107fe4bbc7578417273a15fc347851f0d2647fc2a1539da6aa1a3c9388523092e0ffc03a8057273749546de80cd02c24e6604f923f02014bbe9aa83ff24e24e5c21a868f0d1a4a84977917508263a72950c6930d2a1a3412a92a0a5df4d541ff807500ae49546de8ea302c20f5c9775397886a1a3c28f85230d261a34124917526e218442a1807b076a47fc6bf8eab1d3a101c1ec887ca72b1a3c74f91411c0946de096869102b246dc70282d506914e4e347914123fe3a7a9c8c68f0d1a10060408400a4e310bc9aa4ba98d2249c45d4538f848a02b29c6c68f1c0245047444b7b9b0a4af473543ffa6aa1a3c34683ff16f54dde34986950d1a10d420b91b926d3094c9504b7ba6d20be40b1935500ea015c34793770822148c28f84970a4a2dec92a8dc1019a040438187070fde1f8438c8713026e4e349b38ecb082e3afc8a08e0b02ee052c1a68d831d0a01ec1229370a71b37049b18e4896f74da49bb82f90d1a1a441f483ed16f54e2e1a68b62a71309249b8538780ca48b40bb537782c64d5403a80570d1e027c37987e10e0e134492a842f26ee37029bfc68f085e148c24b805726fe4e160668100a7074a246e1538180ae4d129bfd2551b994d760b1807526b94d1e02b868d268d4df602b800700c54dee292844ea6d710942198ed6a6d3)))) (q (q (ReplayFast.packedGroup 6 0x370c03183d71dc1370e0168005005e370c6c78211012d3396008807500ae027c37987e10e0e1bc43f887850e661c44346868f07fe11148ba8ce919ca148c9bc937f26de129424b935d268133a62228435000e1a4c34a80110c560ffc67492391c9e058c7144e4f8d1e1a347578e610c3245d476d4e2980ea015c04f86f50f921ea437887f10f0a1ccc38886ef0fde1b6c91c8435000e1a4c34a80110c560ffc096868f0d2210bc9708e2907dd33a62178e0d0d1a1a3c1ff8011086a001c34986950c5611148ba80ab015201d402b86911c9e3abc74e861919d2471c2d7821104163982727c3ff002210d400386930d2a18ac21780ab01521a343488ce5041e082c0c482111b8639642888e509b8701d402b809f0de61f8439483ff2392071c15892d899cb01d402b809f0de21fc43c287330e221bbc3f786db086a001c3498695002218ac1ff812d0d1e1a44970851107df46e473d92c507de370c5cb844307e1144634786190d4e33b2222c435000e1a4c34a80110c560ffc03a80570d1e1a3473f8e9719ca058c8ba807f14ce3a1404f8e3f0de61f8438392e3088e3a3c35392510889111e3478523094a125c9ba444582c601d402b809f0dee1eac3e586f50f921ea437887f10f0a1bbc3f786db07fe1a9c28885f5088e111472752e3800e01fc5338e3f02c60ffc03a80570d1e1a3434880ab085e083c74781890d4e477c928cceb0bba33b2008c4350022001c21892a0802310d400380110862474a008c68f08620044902c16302c24942008c43525c610c4003807500ae1a340088e4326be39840c793810c22181c05380a30c26471c1088215042635fc8fc8e24802310d400386930d2a18bc03a8057013e1bc43f887850e221bbc3f786db08620ffc347868d0d22181c97782f91b8604f45cb8011001e110c9c083f124094bbe21a92e308621a34306824f236e0f6473b52e3800e01d434986950d1a39fc0b1843126be4d9c72e8e3f031e4e043178606a43b186445551d38d261a543469368a36f01d402b809f0de61f8439486f10fe21c4437787ef0e821b6c1ff868d1c7639849d180630aee000c0028607027a071c309832504c53b6e74e85af19d1370e1ff807500ae3b6a672c68f0d1a1a449348e97172a2e645d9c5df172d22ae347868d19da33a42f48ce4828b18bc304400787fe1a3c3468007247209140a2841117664cdc97191b71d5e106c6e180c1015a22bc2f588aaa36f46ec1ff868f0d224bbc9704dc38d7a3afa5d9c411082e104c9b391b8828b001c12291d3028a058c8db91ff272638320a2d1d3000e091491c83ff00ea015c347868d0d2248748ff834506920d2c15882d525fa4b8c0a28bb3013e1bcc3f087071b8603049ac80ad00f622ac2d788211c16052c6c14bb39cd637f46da80c1019a02b45d9807b029635e297ec07500ae027c37987e10e0e108c6e1c0571a1a370a90ed1d3000e091491c83ff00ea015c9c292e3013e1bcc3f0870725fe4bf490e9396a5ff3a7c75780c126b24bfc056521d8d1e1a4490e53978d1e39ec7308e6b0d4e030445780aca70b10bc218933926862cb497093478d1e1a4417c86a717314d0e21884231dad4ce62118e6aa43b0be45cc88650d4e02b40608ed6a3a7001c122868f243a474c0b18161236e47fc928ce0d24a236f291ec5430a3d474e91e91d3000d48f690e8007048a0ffc03a80570d1e1a3404f86f30fc21c1c91e936725fa3abc753917526e24bfe6d78e9ca5fb091491c83ff0d1e1a44970852325ca4bbe17c886526e14b9624b8057094a4e146da52e18d1e1a343488e731dce45d417c92ff1d8948f603a8057000e027c37887f10f0a48e41ff868f0d1a4b94970923ca5cb48749b38006a5c34874003824524720ffc096868f0d224b8405e80ad10ca22bc35392c4a5c31bd43e487a909f2001c91c83ff0d1e1a4497786a71732144417c852d1bf94b062038888a43b001c8e9921d085e383290ec007247210c41ff807500ae1a3c346809f0de21fc43c2921d247b3984757917527523a7290ec007247210c403a8057013e1bd43e487a9086a0ffc34786930d2a1a34348939d1c52487417c8b951732177c3128b96a43b10bc7394e29a4721a3c34886a71732144417c85291cdd38360b181651d4d001e34893a1000d2dee002805e940b48f404f40078d1e1a340038a051d3e2dec208896726a92dee0038a051d3e01d402b868f16f63a9c9ca842502b2148c24b809f0de649543f08dbd0e0e4e925bdc007140a3a7c06083ff00ea015c347868d02ca2dec4b38eaf013e1bc43f887110f0a45d474e8daf015a090c73085af26460fd400884f5027136be347868d00fe4bf445549678d1a09244b34b7b800e2814596c4231d3d281600383ff0d1e193c322868d02c628142088b7b0a3e4d0c292917524aa0b7499c92d91b5e487415b8b330bd62cb26d7c68f1dae4dfc8a087031c2e1fbc9d34b7b8d1e1a345bd91bb1dce106c9834b7b88221a3c34682490c1a45d43118ecf08323afa502c16300ea015c502809f0de61f843839379140a001c217816300ea015c1ff809f0dde1fbc38c868f0a3e1494291849709f2193c322935d2706450492a82dd1b5e4b640bb4a0582c6001c1ff80750d1e1a449cb9347140a39447258e590d4e03045cc88af015a0be49604a0582c601d402b8007272e) (ReplayFast.packedGroup 6 0x109c4b34911800e1a3c34686911bba398403e89109b430924003868d08621844306857704ee4a4c7358dd71c7639dc03c841300fa0f649b8857f27452e3e003868f0d1a1a446f28e671223498c0a3457f82ce05ac6e391cb1bd5111e12a929e87ff047c0bf4011886202b2003c007002215fc94c801087df015c8b84011888e001c1ff86970d1e1a4c3468691122200448dd8ce91b420fbc17c8b95173217ac773914106ce385c57dc34d16b50fbe22380110d1e1a349aa4011888e10449b380111222111c04e841100ae1a3c1f7930b1c863a9c29184a5092e36f406693290e061c243f787c90db61cac02f9267006a15dc8db43ef8022001c1ff86970d1e193c322869315f60fba485ca670d7b495416e43ef8d7a1a4434783ff12220be400883ef171e299c176890a971f0be434883ff0d1e0b841728b5b069a384405f817e8d7b111c20880110d7a244417c869107fe1a3c5cc84470a022e442858b8f083213e40f980070d2e1a4c9a891b914ce0d9c0bd890aa373193c322869305ba042c1708ee182fe14fa672c2151469004648884470822004400383ff0d1e193c322868d0d223a7c8e982f91c9645d475f841927064a2415b82dd15d10fbe223841126ce001c73f80111d12111c1ff86970d1e193c322869307de10647478afba28249541b382dd14cf4b6457d4911888e001c1ff86970d1e193c32286930d1a33948dd8ce91b42244420d933500fe299c6d5914106ce4b5c8ba925505ba3a74716c34d15f536ae347868d260d244634b868f0d263abc773914106ce385c1a68afb05ca24426d0c44700221a3c3468ed7083645d475f4ce9a4ba3a5a672c447000e2ecc730929307ce10649b28e72976710449af4a87849e4d32223c007088e15fc94c8447888e004400383ff00ea015c347868d19d22a1c91c809f0de21fc438887330f0a33946d08bb31d3e3abc8ba8e9d1b5e16bc991801303f2084410a8d7f016a02525d9d38519d201d4347869105f2219409e8bb3001e032406681f70422085410986bd1b564d049a3925525c136ae6d58d8f1c6e014493c4bb38d221a3c5cc868d172a1a4c34a862b17663b5a6d0cce5002233a403a8057088e001c5439239013e1bd43e487a90de61f8438383ff0d1e1a4c34a8e7b1cc24e146d0852325c21a9c3138e7719db185c6764da19cf60ffc24b92e50a2a4b82672c01119d201d402b8447150e027c37887f10e661c447708da119ca3a7a6d0c011000e0ffc03a868f0d220be4432813d001e03240fb8211042a084c6728da11b0a38b48e98051014a023a770d2391cd633962139366950f004467483ff00ea015c347868d150e027c37786f10de61fbc3f887e10db61c443c2872919ca3b8474f8e431d5e45d474e9267264615dc1b591b7a28a3a6a770c01119d201d41ff82f9027a3af60018e2980ae017a672c01119d201d402b8a87013e1bbc3f786db19ca3a7c8db8dc38c9a19142c74ce5802233a403a8057150e027c37987e10e0e001c1ff86930d2a370c72c937919ca39426e1c01119d201d402b8a87013e1bbc3f78741088e001c1ff868f0d261a543469205243a01fc8dc85771b8638a467585dd0c4e33b2714c68f0d1a1a442f485e31c522e526e1c44700ea015c04f86ef0fde1b6c6e1914500c63af41e88ee0a43b2a1c2238011000e0ffc34b868f0d26095c73d938526de4b8435388af015a02fc1b393051bf9481634786930d2a1a34735862b1dae46e42bb9287115546e603f809f0dde1fbc3a0868d0d2228148ef82b103124b641068e4f8422097270dc20d0422471a543c01119d201d402b8e1b013e1bbc3f786db1c9e2a1c721818f270246de8a28e9b25863aaa543c07500ae027c37887f10e661c44218844707fe1a3c34882f91732219409e800f03ee084410a8213150e3b6e02b809f0de61f8439486ef0fde1d0434691d127020cb49574e4f802233a403a80571c36027c37987e10e521bbc3f787410862111c1ff868d1c963a7c0c791d127020ac430392d92695386e0088ce90862111c003935f236e39dc1ed8e6e99d3058c0ac93951c192a1e6ba88bd1c35111e00384470afe4a64223c011000e3a241ff807500ae39fc0b18a871d2e027c37886f30fe21f8438887330f0a1c1c1f7844724724cfc72e4447884639fc74b816307fe1a4c34a8e3f088e3a3c672c6a70c4e1a3c3468ceb0c9a191467685dd172f163c6734a878022001c74484271cfe058c1ff807500ae027c37887f10e221ccc3c283ef26be3974934930c8023001c1ff868f0c9e19143468691086a00442088417082611048dc9377254245d492a8e9d1c924d9416e8dc1088b0be415b8ae887df1a3c346925a8023001c008857f086a001c3498695002218ac1ff807500ae1a3c348844519d22a1c91c8e4f02c6027c37987e10e0e0fbc30c8511172e4b8417c92e50a450fbe0088a87247201d402b83ff086a001c34986950c5611147278163013e1bc43f887850e661c4437787ef0db604b4347869107dd2a1e674868f240a00442228435000e1a4c34a862b07fe01d402b868d0d2233947578e431c9e186490e807f0aee471c8ef8211150d3396008807500ae027c37787ef0e82111421a80070d261a5431583ff0d1e1a44672861919da2e5c714c32904c53396672807f002201d402b809f0dde1fbc36d84451cb2)) (q (ReplayFast.packedGroup 6 0x30493842778e1210c4346824304ee183243ec0071aa634ec6948039080e219e95a808a8e131c244338e551bb9219e0b181611c1a214e92a8dbc8e13001c4338853264a1c2443e864f0c8a0b74347868d0d220be44498e491b823b2c02d818f019a0adc57a8aef0d4e17a476281cd085e148c39684970f561c2c083489385f2193c32282dd0d1e1a34348896709a22e5444985af056e39624b3c2f90d1e1a343488ae915de0fb426988930b5e3964773842f0a46125c9ae487d83de3522430c991065a2692384c853264a193c322886705ba001c3478d411cc238ec6da8e7b00b6033415b8861085e148c24b81070e121f2439581eb1c3e062c0e348618d1e39cc99888598d4e2cca429c64f0c8a219c16e80070492259c42c82731bba37946998dd51b5a379c05c82b7086202b44298da090b3259c124864f0c8a219c16e868f0d261a3442c84310c2221849b8851f0a4601ec1da854302da280474e93951d5635fc751840707aa21f2500c69105f2214443a832d06ca2172430c9670492193c32282dd0d1e111405c80ad00f6218474e93331d3e4b046bf48618d1e1a3434882f910a221944388861267a0fac15b8e48888b193c32282dd000e1a3c3488d3f1a5e35248a4844490b30924327864505ba001c347868d1a8239847338e3b1b6a02e415b8431015a216442a885387d6214a433ca7910ce4c944458e7714f2219c9928b9d24aa222c05c868f0d1a36ac74e8e0526663abc6d785af015a1c04500814b1afd337e7538e050d1e1a4c34685411d3e14b466f4daba4aa4c9476d915b260236aa8adc2f90d1e1a34348931c9db70be492a80b90d1e1a4470b933b10ca02b438089ab0296363a6abcee70d26355a73bc36522c5099e13380ac9b8f09a40564d578a82355c76b4b9d90ce29e4349888b173a10bc211853b22b52e7653c886724aa108c6e38e9d1d8a3b2c17c86a71739371e34985411b8e3a9c26892e09b8f1a3c34684d3270a355c7028eaf0a5a16bc66f4d578d1e1a4417c9347172214b470b488b800e1a3c34686911a92353c6b082f90b5e2e5492a914890cf29e4003824910ce02f421880ad24aa07bc69980070d1e1a448a4932b1a911e163c287330e22134c003937d1a91219e4b38249000e1a4c43382731bca34cc6f38dd1017210c405692551b4215046f583eb0a5a222a433c967049229e491b868d0862184492a857710ce39447628ecf00b6063c20991de90cf259c34992550a82092400386911aae452499984d301720be475f8e0b10ce02b26abc9670d2649542a08249000e1a3c6ab82f91a923a7c70280b90a5a229c0564d5792ce0924003868f0d2221945c880ad0172355c2948d529b23364492a8e729b23001c6a0811d1cce39ec6eb8e610d1e1a9c269894a94f3001c0f78d408e0302e413291e4888307bc699414783ee003c0c7813d1c92134c7284007800e48c40a343ef8866474a003d28b23ae001a19ac7c90e01001e19a8147000e015c34686911baa37641f7807f238209341078211068a0d240c4921287df001c0a3868d0d2211046eb8255068a0d241a582b107de184c53c4335a41e051e00392b10d1a1a3c8ba83351b8e0cd40a391d7000e37c42208dd91bca375403c841b1b2239560b3857f1c3749546d64d9180fe001c13980570d1a1a4404f86ef0de61fbc3f086db0e5236446d682b7140a071c2ee81891c3536460038e55019e2b646c84e5580fe001c02b92e700be374c0168035032a00ac1b98de09b8f48e48eb84409127224c6e64b999d0a39742d78e96866b10c49b38431028e475c19a491188b218ba19ac0070d1e37946ea83350a4612946d684c982ce4d8a19ac00726be375c0c7827300f2376402b868f0d1a1a442bf8deb249e4e0476d86070c26471c0fa84c91731051e00382730d1e1a3419a81471d5e24442d793089223051c48882431cc1051e347868d22ea0cd40a391d70d1a1a44220807f0486082c5c7c26f015911060039324828f001c139868f0d1a2e3c0a3923926864ce42d7917508463afa0a3c007171e051c2bf80ab01520cd4347868d0d2211042118de6828f02ac054800704e61a3c3468691084a4dac2158de71d7e051c2d78025041e39aa5c7c1e3000e10bc2bf8335015602a4347868d0d22371c220d1cb028e0094062820f22ea1044003827300ae2e3c03b809f0de61f843838e550b5e39242208dc09cab015c6e684411cb12e3e20880ab0152015c5c78e3b1b6a01e415b809f247e4a326e3c411015602a4003827300ae1a3c34686911be245d49518de523ce4af410580791ba635ac108809f0066101c939808a912716bc6da4441856e03fa19ac0072562259c0038dc708620cd412480071b42224c72a93710881224e34682491126183272ac68d049210c430686110aee0cd400380570c9e19149b8827704d615fc53382dd23964c446ea4da18d1e01f403d80811ad64b046f2489384fa4e3a19ac0072562259c0038dc708624d9c3468249086218442bb8da103e6001c13980570d1e1a448ba8e5500fa37546f2841307d62184449833526213956346868f086245d4124860d0c2215dc6d08077000e015c9c480ad0afe110405e809f0dde1fbc3c68e771c9239547644e778c26001c13983eb089a112c1ec8ee50a5a38526e3d1d71bcd36864b380071b4248e48eb8dd692cf) (q (ReplayFast.packedGroup 6 0x28ac05780109457001c69f8d3700b60d348e4496d800e1a3c34986911a8a380474780af09a602b421385411d1214b45ed8b9106523382222c27712da20dc2228865173925b634b8695047a193c32282dd000e1a3c6a08e5d1c7639cc6da84d3056e2e5451544419ca2134c57d41f78d261a5c13b83671c76051c577409384ee058c03a80070d2e1a542208d4f1c92399c02d818f05f225b404981f6886f105404f41f79cce3a140038d4f0d2e1a3c34a8691047a360c10a8a3503ee28e439987f10de2027c2848ec522823afc5198437081e28c41ef8eb292db399c17c8e4900b6001c6a78e850bb6058c34b868f0d261a441b38e0b069a2da443c84f90866147c2928543086a0f845aa81770e3a1c7c3f087c90e521d1c93392dd0cd2166423548798d1e1a445ad8b690d263b1427e853f16b91e167338e850d2e1a54348934e888309dc34b868f0d2a110443c9141017e25b4432883700f6359c3c24a37808602fc094883c8f0b02fc347914102c601d40038d3f088a45246ad805b031e10643c2811f0fe21c9c3b38a3723da299a51bc07b05f2058c03a834b25e60ac40878019018a04f438a87c90e6e49940fb483785f209dc0b180750d2e1a3c34a868d0d2208f45318d57042a28d441b8a3709a60fb4728809f031e4b2a531c0070d1e1a448a48ce51a51219617c80bf0d1e450400386970d2a1a446a28e8f09a621940f682391c4628d410b91e11af925b6347914102c638ec739805b0832134c0038d4102521a3c8a08e73017e01d404f86f50f921ea40c085250a1e39bc24b849b1b6a0444013913890f309dc34b868f0d261a34348836710f238ec71f8df912170be45c948798d261a5c13b83670882109c347805b028e147c292896d016a298c17c8d6f1aea242c6c2864f0c8a1a3434883ed10f136160c782f900b6058c03a8daa9aeb001c347868d0d2234dc5c9c34d16c62e4c5ad4d6f84ee11040a386930d2e0d9c213868f0a3e14944b680b500f6001c34a8d451acf010c929487996c6495416e887894c71a3c213851f0a4a1a4c34b83670d1a1a4472e8dfd069a242c5318d669217193c322890a94c7058c03a864f0c8a04c40ba871f0f921bd404f83ed0d7a298a4b6c05b02c601d434b86950d1a1a4411e8a2d05f2063c4b68ce31aea35bc10a8a3703ee0fb49004d7585f2338c3468691069a359e5b18b9387d62d5a4b6c2f9000e1a446a28e011afa052c4b6821703da388a516c16300ea1a3c3468e5d1af237f40a5834d02ea27044dc871f07da28b253cc6f5013d051e02d86930d2e09dc1b3816300ea1a343488709145e29e417c8b9315f6134c708834d16c60fb404f86f10fe21c443998147042607b47184afb80861a4c34b83670c7a1a3c327864d0c8a1a543488a6716b60b741a68121227a07b42b98e091bea2bec70a4b93808618f4347864f0c9a191434a86911d1e134c53382dd024244f40f68e830ae6388c7498afb8ac22e4a53cc043010602ec349869706ce10d432786451cba37f49308e2d05ba048441e4a2f8d2e1a54348823d14f20be457d8ce309a638445178d8899c71a3c3488b5b146a0d3410a8d6e95f71a3c3488e011afa3a3c0a584d3135529e63478e5d1af237f4739814b069a134c4dc4709800e1a3c3488d411a8a34dc8a482f915f5110613b86970d2a11043848e3b05f229e467180939b0a024a671ce3f1c76392c34b86950d2208f46ba8407042a28ca53cc7091c760be413b8e3f0d2e1a3c349869106ce37e41a68b5b09a629e4728470984ee11043848dad19c6359a049c04300f602dc0494d8583da08e26b3c4330d1e148c24b851f0a4a13e434b86950d1a1a4411e8daf05f2359c7448d85042a28dc51a83eb1465359e2098dc126ba476c6b34dc188260be405b805b02c601d43488407013e4d7451986ef042a085c3f78db91c461e3408e804708920f1c0384daf9cd6104c9b04dad99c62e726d5c09f0de21fc439981f71b4308448f24ce3808601ec05b9256973b1a5c34786950d2208f45ce82f91aae338c7448ecf042a134c51a4d578d2e1a5411e868f0d2235f46c484d3172a28d2671c68f0d22101c5198b75042a134c7474b9d8d2e1a5411e868f1cba35e47398e6b09a6101c5248b9583da338a384c27708821a5c347869306ce1c2453c8b2d80b6058c03a8aef05f2063c59686f10fe21ccc0fb821125352cb657a92d31d9d2bd6209809e95df1a4c2a0868f1cba37f47398e6b069a134c2968bda8e131a4c34b827706ce1a3c53c86970d2a08f434786930d22150457782f90e12134c4d58b7517222d6c51a808502de35ba577c6930a8239746bc8dfd1ce639ac203834d0a5a2f22220c16300ea001c69f8d531a82351402d841305f2063c04f86f10fe21ccc0fb8211042a084c6948d3b00f6013422080b1011d110617c868f0d26110453cc4332479280602d92ce90b3001c3478d3f1a5e35848a48d5b056e216243ec4d3268e355a384c6911b123844767814b080e269a220c6930a82001c34786912292356c6a98d370a5a2e4213bc277000e110213bc2770e1201fc12180070d261a5443e8d491d5e02e4056937112ce370c9998b2d0c4a3aac30a88aa90fb01d413b86910e121a3403f82430416084495e91e702c6259c0f7800710fa353a4b3c0c1107521f60038d61083634fc02d887c9127) (ReplayFast.packedGroup 6 0x134c0038d49016e18f432686950d1a1a4409481ed028a05d474d8573051a01fc127820f07c2006c038428d9c4a39fc34b868f0d2a398411c821314b615847554175809244f20a2c0071a9207b4712818b00b61a4c34a868d1d3e477c2bb8175049e05120bace7f1c4a398410991c70c363aaa0a3c09304ee3a740a384d102e907de75384d302eb3abc73f864d0c8a1a4c34a86270b1e3aac30b88aa828f39fc7028e4300b6001c6a48147086605d405d81ed1c4a062c0fb861302b2001c6a4868f0a3e148c92a8525092e36f406681010e061fbc38c874102e6097c0a5821123ca35fa0fbc43302b2016c347868d0c0e15dc29192550392125c6de872d019a1eac385810082eb10cc34786932479051e702815900ea3a9c20c8147084e2a1c0038d49084e39fc02d809f0de61f843948e6102ea07b4989417580b61a3430986070aee499a0a3ce0502b201d402d8ea70832027c37a87c90f521bcc3f087290dde1fbc3d184d30bb61a4c34b83670d1e1a4474f854119be14b45ed8b9119c2143c33586ab0ff21fcc3b087d9028e0bf4891828d038d051e2d882fb0c720534202846f09ed024e03a8277000e1a3c0b18093028e07dc8a081751a9e39247428ecb1d7e016c20b8619013e1bbc3f787410e924a44742417584ee024c0a381f702ea001c38487491a7d1c2613b8093028e1a3c0fb91410d261a54315817510b21c2444587490d1e4504003864f0c8a1a446a9861924aa0b7469782b715e20ca45a8488b8c9a19142c78ed317e521660038d610e9302dc177c12902fd05d634986950d1e4504315816300ea1934322834b02ea106c38488590b1e3b4c1778e4b04c61d243d586f713722bd2177c64d0c7a07b434a856f05de0b844458d271a2234745a88593056e49546e5488b8d1a1a444458333175e2ea2445cb450bd22d0a42cc0071a7e354c02d8837813e18648e247098d261a5434791410c5605b43268645271a163c749861509a222aa222c0070d1a1a446a08d5305f216bc537417586961a3c8a080071ac23a5c76b80b703da104c38481751b42363a0fbc09304ee07dc7658ec50d4e3b2c7428e490c9a19143498695106d07de0fb8147012609dc445844510b2394432686450d261a54313858f1dca185c2bd8bf317520ca468e48598c9a1914349869510b125b60038d4122924d1c6ad488b800e193c3228d611dce134c533916305b907de04982770c9a1914349869503ee39247428ecb1d8a1a9c41bc6270b1e3b2430b857b1a3907de3498277028e024c32686450d2a07dc41b888b1ca22166313858f10b1222e41b84450c9a1914349869505c2189c2c788591dca185c2bd91cd1751219610c91c890b31a3c34684d30d4e22ac67585dd19cd20de222834b02c601d4003863d0d1e193432286930d2a358472c8ee7025207b402d91bb09a61c246c7804305c2189c2c7856f1dd6216415b88371b9921665958b2f0b222ca241bc0071ac202dc038807f0d1a1a440878025041a08448df83e11dad1c2671b821902e9111674b8e8f09a61a9c74b8e3f0d1e19343229259172d07de13b8093028e095c327864503ee01ec058844505ba216441d8dac888b051c0fb80b100f6024c13b8257015a11144458a371b5911160038d41084636b20fbc277028e07dc0498445106e3642220c213146907de0038d451cba21946d641759cb2016c8e441478d261a5c13b83670126058c00381471a9e39247428ecb1c16016c1a681f700fe05d4762896d1c1601d4347868d1b0611040a580ab138e270428f85eb0a4a29720bace0b1d96058c03a868f0d2246ec353809f17c62da437781310fde1c640ba852b1d8507de7428e0b069a001c6a78ecb0d261a5c1b386950d1a1a4412b8e670f0a0be403d80af16c62da443c80ad0bbe10943158b64828f1a4c34b827706ce024c0a3870903ee193c322925505ba134453349b980b249546d8496d815e010c04841f78d261a5c13b8367012625b451589b91cb207dc7284a2b8d261a3c34a8e171c22134c353862719da38524dcc6930d2e0d9c347868d069a26e42688bdf17c6177c9208be09373016c0b180751dce46ec269809f1c5a1bcc15887e10e5207b40e3818b1c6d25b6003868f1ac234dc8a48d5b069a1a9c5f147098d261a5c1b38163000e1a3c6a28e3f19d23a5c02d81f71d1e1c242178523092e25b492a8db925a203348f9810692db01fc34686910312062c10682271c4521f602d81c88e131a3c22080ab0a46125c9ae92551b71110603f86970d2a1a343489209041507de347864f0c8a134c3538a6705ba04844a541478d261a5c13b83670126095c4b6814703ee110403d80af085e02b2220c27701261a4c34b836712da110417c8695047a134467144418d1e38ec6fe8d7900b60d340a58a2d09c626e20fbc0070d1a1a446b08d411a6e16bc17c938a828f09dc04986930d2e0d9c4b681f70e1228bc17c887d028e110243eca2f0e122cb443e8e5092db1a3c3468691173249a498d409384ee1a5c34a868d0d22024c03f824f0416083c0ca824112da02c4008496d81261a44127868d00fe082c108827702c601d44b68e491d0a382c02d834d176647224b6c27701261a5434b868d00fe093c348820b041e0654120821102c601d40038bb312da10cc05680af145635124b6c6930d2e0d9c0b1807512da))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c10a818f00b607b4808803924ce097c0d88591207d214e15b818f00ee016c3ec8f83042a21ba3ecc2b70e93063c03b805b05f21d22091d0bb20aa405c7c9807702c60be4066821503f61ccc39c87f10f561d0c38b81370296053c8458fd9016e048c3c4c25d0f0b0d2c0bf476d87c243123b0c16300b60adc6864693808602bc90b426183da42920e4c26103924304875907121aa3cfc34990308e2b01ec05880908e13058436f87e10e3a1c0e27181728d7b01ec932469382c2063c03a805b0d264a140fc85770e6a1ccc3f087f10dbe1bc43a1805f00ca027c12f80350d791a4e03d8211042642b402680968b63016c28883c50db615dc3f7926c8a23017c0328035078e4bb487e450580f6084410991f9215907260e490bb1e6a415480b807705f2058c0668505264d142603b807b03fa07ec0c6821123f24292282c05705f201dc38987150fc21f2436f87370a09141e0b1805705f2343438187ef0db6015c03b924d0f561ce4282cb7b03f90e1e1c38d73020e1424385857f06790e1e283850525aa0cf20e4c26100f6016c1c382b7200640a4789902100ea058c17c818f03fa1cd439987e10fe21b7c39486f10e861d9c0e4809f0aee1044288900b069a4b7419d825d0c26179c108821320824044307804d0146023a288c0b10b620d2c0bf81250a2116c612e82112552144656c8fba870f1c24792900302ce47aa130c3870a22131c34985b1217e42ec79a9055202e3e4c03b82f900ae058c066802f042a07ec39a87330e721f843f887ab0dbe1c1c37887430dda027c98180870296053c8458fd9024a1d8486482610696060c29a90c7218a0f5c030426184c210ec8a090c48ec3015c04f8505020116c615b85b120051a4e349838700ea058c38490bf21763cd480b8f9305f2015c10a81fb0e6a1f843838d0c8e13016c03a870905f2063c3a4c1fd0e6a1f8439491d08e13058c37a9020870f4304875907121aa3cfc8188fa100b601d40c78161019a00bc10a81f9250a1cd439987390aee1f843f887ab0d861b7c37887430dda0054031809f04be022c1c386bd887a43f48a291008a231af42888693a0aa41a47c1906100b601cc10a8a3e8a231af403a81630d26058c03a851121a240a417c818f019a04f4379c64d03f914460b186f3019a144437ad1eb1e6d147e28f852108fa1382288c05b02c601d417c85108de7016c03a90211eea0be48e8821524fe07ea35ec6bd20aa0adc80146bd80ea058c2d88693a17e42ec80b8f9305f2033410a813d03f619365d087148b6301d402d82b71e2640847ba82f9031e00bc0fe87350fc21b7c02f457f8f561db2296c05b02c64bcc22691d08a23474409e92bb0e59113639487e10ed111163b7878888831fbc387428da3a207d4911427780e6086401c808684e71f843f887230e521d0c0d881c9041b164412f41e5802a29943964145818e03fa049d1d7000e024c0a281e71a650516049800703ca024c0f3827305f208340a28093247209dc14681df000e351434b868f0d2a1a4469d823908810fbe165810e851b001c8a4915907dd09de0038d451a9e1a3c34986951ac225b48a0862b088909ce0499239000e079c6a0420d83c6024a0fbc029074d05160a28093000e07960f38d48828b1a4c34b814506ce024c91c80070d2a1a3434881e51a9e3a147058e670f0a0d3417c8b6916c621e40fb8ecb0bbe189c5b241f7808648e434b86950866474c0fb81e10471079634b8093028a1a4c1b381e703c907de05d923283cb48e4003868f0d1a1a446a08d45121634da0a2c093000e0834049800703ee051404981e52472001c347868d0d2235846a085af05f24c6a0a2c145012508360f28d4883ef07946a74147a40207f20a2c43126cd024e13b80931bca051c0a28dd503ee001c3a48d3283ef1a3c6ec91411bce104c0038d33016e016c03c8ddd069607b46e981f702ce386a0fbc0071a664724432821123ca35aa0a2c1470126379403c82771bba37ac0a28df10d4e07dc6f88dd9000e34cc31e864d0d261a5409481ed02ea374c3138def0ade378430b85611a2107de6f886a71bca376413986930d2a18ac6f385110c320fac64741459bba05146ea8dd9084e37ac927857f000e34cc0f68dd303ee062c02d868d23be471c2bb8213041a18420fbc61303ed05166ea80071a66379c0a28748841b093c6eb41459bba15fc6ec805b1bd610dc37787ef0e820d2c0a28262828f024c6ea805b1bca01e413b8ddd1bb209cc34b86930d1a1a441b38dd102ba0d340a3828d264a37c403f841b013e1bbc3f7874123924b7410885dd26e60832146cddd1baa09cc3278645051a0fb435e8e2c851b057403c828d0c2605140fb8de6851b057402d930e828f09dc0498ddd0d261a5c1b38dd51bb237446f2807902ba016c6f5924f013e1bbc3f7878d0e820d340a392dd0c2607dc6f886171bdd07de02d868d084e1834303824f0aee4c420a3cdeb1ba23794139868f0d26379c2a0852d17b60fac22681458c3637ba049c27700ea024c74e8e43028e051475792b303ee16c40038d4903da38940c5805b25ee477a0fbc1f7028b05b47218e7f000e35240a29395051a07b4712428d886601d414685b182c2214a146c18b0826016c3468af523be1bbc2bb87ef0c0e18443a08613049e4c6412f41459c8601d47068ea70832) (ReplayFast.packedGroup 6 0x82e03f820a8dbf01fc89b430f8d220c3a26ec68f09b9172e34685ca89bf1a3c26f44e18d1e138226dc68f09b5025603d80948adb196c2b645758cb615d22b8c65b0ae115ce32d85728b931a342e445cd8d1a17322e2c68d0b890c56348831486231a44188430d8d220c32345c07d19a1050e03e8142828301f40a0467382364afa21bc6730d1507261bd9166800f001c6a74065882202b412a90cd082e1db2031c1c900c64304875907121aa01d40c78065212e10dc7d08215029607e439c87ab0dda021c017803910a63cfa21bc065212e41c421b8f3f0a02222c7f2450182b203240a4803115b21b7436f87f10fc21bf438e80ed09d605ca21bc12100ca47dc02180af00e2043c08980d9212e4354875885920e205640c7807500b607e439987f10de210dc1549104886f10dc3964065a1aa063c838807521d628c47f287891f42085401b814f169d018e0e4872500ca018c83490bf21a23e7403a816305f2063c0fe87390f561c5c4378729212614b47f0809f8236043a031c09f00c641547c19061208e01cc10a818f145d018e0b1850100b6018c79b8f99211e00bc1a6814b00bf473c02f4063831e018c516810e8a0301d485d8f3521163e4c17c814b005e0854383409f813e41847cc90bb1e6e28c47ee814f02c601d401880c90a01027e5188077013e3f2c82a8f251f06063c10a81f914b71cd43f086df15b1027e518816305f228d404f8729823e043a04fc07705f2063c0fe87330fe21bc439a87e10e521b7c02d8163004e03143798a3f013e499c208857714b600c497c4a5b8aee10447b1802f25f128fe780814f1de528d603b8f931fb20854064814f03f6193409b4a31822e47da032c1c900ca41a485f90d100ea058c17c818f03fa1ce43d587170f12424c2968fe1023614b48fb8fe08a5b01d40648149026d019639281c900ca418485d8f3702c61e24847834d0a5a22f67ee888b823647da387c53307ae4e1a296c149239e2b62280cad90db61b743f787f10e1e1bf409c808f89ca03b2032c7250392222c04788bd00c63c9482386ef02363f2a031c18f00ee0be403181fd0e6a1ccc3f087f10dbe1ca4378871b0e861d9c08d82f902c6016c03b8f011fa20d340bb92dd013e14b40329267067610fc7f782b907b61794280846a917b4154845816305f20d344dc811b1fb1023e518808f1e4a411c37791f71f951cc602592168ddf0d340ae818f00b601dc03d8ad90db61b7c3f787e10dde1cc438e8745013e07e40bb92dd0422084c21f904d117a41da047c06323ee023a031c077031e0be40fe87330fe21bc439a87e10e521b7c361816300b6032437981491e5a00c404f9267002a018c208857706d20f1c1df408f80ee063c17c81fd0e661fc43a186f10e6a1f84394816300b63f441a6809f24ce4b7420885770c2617947f9860f0146023c0874a31a0aa422c0b182f9069a26e48fb8fd8937305243888170911707243c4c11f021e006438a408f80320be403b807b03fa1ccc3f8808f0e86393a392c1c90e4a41a485f90d100ea058c17c818f03fa1ce43d587170f123e74437888b2126052c4dc8217121707b4854488b823a043a437c075018a033c09b814f1fc11e268688075031e0be40fe87330fe21bc40b18043015e016c090807107c243c404f841521ea12940894785808601ec048472583921c943c48785211e0d34437812123ee3e647ee8037211e41840a580752496086437b486fa11e0d3409091f7008604840f690a70316438c05780711fba00f46d0888a8f0b02dc08e810f0032033c038886f1f323f7401b80b703da429c871818b04321e14445c25d0e8a1f8439181b10ac20f7c86d427380b61cd413987328f1301dc0c787891116242c7c19047042a28be0fc87330fe21d0c4554a2d818a033c3798a2b9456052c0a48f6294573e2c0a78fd09217063c4858215042627060f68f8e9217048403b82f903fa1ccc3f887430e6a1f8439188ab1f1626e40a7890b008a3f424dcc07705f207f439c87ab0dda1bcc001808692173e2c0a78fd1019e03c414f82ad210e00e40d7488b9216063c03b81ed209a084c44581f89217063c03b82f9121607f24b6c121021d242e05791e50422222a455c34d04b9222e39987f10e86010c057812100e2097412f834d2142186c1f0909c8f13063c03b80b7023a21bc4458f83042a07e439987f10e861e22445c18f00ee0be40fe873322c61fc43a1834b03da097443cc21504263e3a437c11d021e006400f80908de701dc0b182f90de604da392d0bb20aa0be4392908b10af0d3417c88568e2301dc38f871b0f921fc439b871126b5215e03b81ed214a0634109885703f9219692487328e4b01dc08e810f003e00640678fd901223e4c10a8037029e1c1e5a681fa812302dc04841c983921c9486090eb21aa40c483880cd02c201d438388598426214a383c18f00b607e494287350e6615dc3f087f10e0e1bc43a18101013e097c24b841107860f84883861b2201214e0f690ac8e5b0f8488047258e4a41a485f90d10fb240a2392c6930246214c83090211f3201d40b180cd056e10ee21d86f783da429a21dc05b0316086401c81c70e5a1c943d587ef0dee1b2c376870b0e82027c00a808b020e097c1b4843b092e44e486e485380ee063c42990031eea0be40fe87350e661f843f887230e52)) (q (ReplayFast.packedGroup 6 0x52c048c02f010e024437547f1a43e4baa381c7f11fb219cc80b870310cf084404b486386e60e92384c0cd02b21b6c22087090271025e02580968e07015c0ac8077029a1c0c00281f90e6a49d490f8743255a4bac12f8411078e10f430990c5016a1192381c159019a38a436d86e108821c7c381813890b30d6c1a14857831a00cc21d47f182b209860a480c900621fc471440638a6e422c02f80631f2608540a5826110a700e40c687ef810e01965a581f880c7422c03181590242049c80b8fd9218e03340a482610426063401e81f90e6a1cdc37f8c010e3e03b4974810080c7010c057815900e2018c0328fd88f0b01dc109818d11850196057807b00ee07b433990a5202e084c0c6805903f249d403292ac80c707b485290cb0426063401e81f90e6a49d439187430362097c2b080628a6f017c29b8f93042a1e1485287ef1fb2053c01b80870dd6487c0f68e291e69018e30d80628fdf3e4c3c290a5042a0d64339812503da405c79a802f02fe028c05f90c50fde0ac43b647f7a3ba38a23f7d0cb06820bdc1ec81fb0fd34d5c0304785842a054601c818d03f24b24376815086f30de41bb86568edb38a48ee872c8ecf186420b844a8e4b09541a345378f0a3cd402f85050a6e14447ec4537a14a01341ac80b11c92391c06480310dee047c7149017218e1b6c0b0922b020248cc0c2849b046a08cc86485370d491bde1ac88c08deb1d5c3a645058066084c0c6843b83f21cd4048d21f1c51018e86181752189017e031809100be41a486890eb031e0be415887668247053c3b6405f8a0a10ec09190d51f32423c1a690610296058c37a8f37005e017a37acf99211e0d34830814b0dee00e410c87e88877018c048812320c214147cc843b21aa0ac437a87251e6d1d268e18ad88e4b00bc39291e30dc6018486f83db21c505460a880868e4b058c15881c7001e062c85387250e9103de156805101ed1d260178e290db61b7422086e90e911c960a787251fb91bd637b818b0432071c908874104ba0d2c8b1443ba1aa4084158807502c6033421d86f48e93022427381388e4b033c39241238122063c28280630562048c7c182150ddf07e439a928f0e65048e0c7812303fa07e417c82151f411416048806305621d24349809100c60ac4282906121aa3cdc377908f069a1efc39c90211fba046c15887bf20421fdc0e3818b0fdd1fde15887bf2042478c37192e70fdf1fbc85346ef85621bbc0c590a70e2b013438a47f395b21fc636d86dd088223bc047c08f02711bbe0e391e30dc638a401687148a23012c38a450581221a4c02d8063056201dc0c785050dde3cfc83890970f7e0564280873320623f9439391e324ea1b8c41f81f90822084c85687ef02161442377c18f05621ccc393927503fa07e417c82131e4a411c82686ef0f7e3f2c801811b0fdf033c02691648a0b063c15880b10fde1ccc39392750a0a07e23f7c2b10162063c399872724ea07f40fc82f90422084c91a904c8edb03243794749a1d641a43a490d08ecf07f4091c735251e071a048c0630562415486090bb217e0be40b180911f2628d410a81fb0e6a1cdc93a92c9243e1dac3a186ed0eda0d2c1a6908b024a048c79a802f0f7a05fc05f90c50a0f097c22180608247458c0914091a0aa43040b190bb05f242fc03182b101223cd4283908b069a0ce43f787671fb249d402581fb0422025a283d0550a0e405c08f905502c60be4058817f0a120d2c39b876b0671024603d9055218242ec85f885700860244845438782d60e1a3f7c15913710a3602d828c8e1f015c38747e980e6492a3f0c07310cd1f7e02d91de8fbb016c50247db8cce4a923ebc15b24511f5603b8bfc8f9b105496d4515883a14523e5c073232d1f2603e8862828b056c0a247c382b64ca23dfc15b23d51ef6039930280c3015c030413780ea04da0e3c05b038d022e039808a811b01cc04641f980ee07e209cc075027104f603a813c810f01cc04343f380f20fca09dc0750275073602d81cc8397016c0e5410780b2041a080c0590201040e02c8102820b016408240ff80b203fa1f8c07907e10fd603c83f4811301cc04441fd80ee07f21fbc07907ed07ee03b81fa87df047c1f747bb8fd21f6a3adc7e90eb51cf63f9873c8d871f8436147b98fc21ee23cfc7e10f3d1c8e3f087228dff1f8437f47b78fde4c5a35dc7ef0d751e0e3f787c28ef31fbc3c147778ef21dda3aac7790ea90dc63ea83708f671f543db47ad8faa1eca3bdc7f70ef51dbe3fb87be88f71dbc23d47ab8ede1f323d4c76f0f791e8e3b787ac8f271dbc3c947818ede1e023d0c7ab0f951e5e3d587ba8d9f1f2436747958f921ea23c5c7c90f411c7e3e4871e8d7f1fc435f477d8fe21df2390c7f10e4118e63ef86388f131f7431c477b8fae18e227bc7a309ed11ee3cb847a8d9f1e5423d441f8f16107a1b8c77b06e1005636780148d971b2c00a46c78d8e0052361c6c300291afe35f80148d771aec00a405f80ae017a3b6c2f902c60ce239cc05702b200c40a4805e8e67016c8e8472d819a016490a4725855a014409280f08a5b0564296471780fe45ea383c07f22f9034e02880d28dfb01fc8bb46f1817e45521fdc08107f5025e03d80968adf196c2b742af8cba0aba1fec08107f9171e34685c6841f01fc107420780fe081a104c07f0411) (q (ReplayFast.packedGroup 6 0x4bac32687c2973305640c7805b0dde216635e843c8ddf14047f64097972a14740a88f25208e1414092904d10b2013435e4007972a1474003805f11821bbc6f18f2516563f2c33990030f7e1414158809720992cae0c78ad90a0a1b6c826922f009a2caa377c8c1172a1474003805f04761bbc543c04b009a28da21ec07703f228d439a9275243e4ab421e92ea946f141454381491fa91bbe5c98a371d8e141437790b6972f1c249754b93946e2cb62808ff0946f1af459648c180be054492f90468a3b017c5c9851d008602bc03d805f118242ec8309295211e056441e812702423f7486f9021029203240f690a70316438c51b90e1084a02b412a90e50d7a244a51bc52b093605cc5d88100922715ec30b917310f9230628e8043015e01dc5ca805b031e230451b9047107a049c0908fcb1226400c06381f902b61cd49648c010202125c89c81ed06d2413401e86ca972b018c82a451d80be14745c9d0bf015e010c87b90d100f6259435e92849723104420b80ad04aa43e24b2c57b14c643e228ec0af00f6017c28e90bb20c2437402d8075169e25940948127211e3f7486f8159029214cc5bdc7b723f9259602180af00e207b487190a70c361af44b24b5d8f6e4d4a5a7c411082e02b412a90e492cb062c12f87450e460f7c86d80410ac206c228ec8c120aa41dc0c7851c9227084c0f6904c8a3b07b483d904d0c361472460c05d04751cc624880ec8dff244c12d8964887f10fc0b9423b82a2018c02f823b0dfe028c057873111820bb41a34731809623041a48347062e45bc147829d01e11bbe025818f2466025c10882b10ddd1bfe02f806302a21cc411d451d842628d211dc159031e2d3c11d8159031e147478088c10292032406986ff05ee3cc4026870316552d6e08092cd02711c0e0ac87370e3e1c0c0b8451d80f6063c02181211656056402d80770e6a1cdc93a8c01251e481c38f92ad250210442bb851d16ba03242bb80ad04aa2d6c820857b207d2d767dd80cd16b7040424b83e1078514760ac8b55029203240b98139098e13ec2928411015a095428e84170a66446a28ed03b2226040424b851c96ab10447f6841713723fca11dc159031e08ec5a7c0af1e02052406480d305ee028c1a488c185620b245028f128fa71b349488b4c8477063c11d81f904261f4a454c0ed066b0cd436347d384224794460423b82b2063c39a8737251e481c38f81c7056208ec45487d28477063c39a928f038e0ac40ac87370e3e481c11d87d39e020524296817105ee1c0e1a583428477063c021807103da08ec35e8a348477016c03b815924ea4ab439b871f0e0605240b9843f047517961b983c482a3018c0c781510bca1f4c21d8f8a8fa717940a8806300be1f4c05180bf06b22d3436d8e2925d600bc7d383d71f512d360c79211245e2d2e0e381fd16870ac4597c2f706811f4e02f87d3024a497a21dc215005e10ea596c18f250a07e451a87350b321fc23e9c5e502a2018c3e9818f00b601dc08f8859042a3d8c7ba80c900622b640b08afb8db61edc91592110d761044080928106d22ca242cc18f250a07e42bb8735243e2bea3e9d25f00bd17962f2815100c6017c5968505210e01340c78673201605840668a050562427c42c8211246602d484e83d725d61b6c91787d303f921660c7805b00ee4a140fc85770e6a49d490f8c01255a4bac080864d88220f1c24b83c281a704dc32681fc812f025c0698235046645bc42c86a4965b17940a88505210e0134031818f00be3f4456c86db242248bc0e381f903fa0ac410887d385ee1f4c91945e582a2018c2f2805e8e2b487c03046f78862450a2f2c6f70e2a17923b3c3d70ecd296e0758a5b01d92cae35e81f895f72b649758afb1fde0f5c8a28fec8bcb1414058805b00ee049408f85e51faa404410880c915b2058491986db0f6e00749159211082204049408b29892e15dc1e24afb95b238a401a8fe895eb0bdc1a14aef8cba196417a4a87831e016c03b85e504263f540648ad900621b6c36e9211245e1aec47781c7250207f42a780eb01da19c417d8a5ba57211c43d7c77b0e9917960c7885703f2296c7ea423b9fda42cc06486fe82a3018c02f87af02a2063c02d8077252a3bcc10a928503f228d42bb873524ea4b24309928f0dda071c11d82b114623c4c0b092ad082217947a58a6f84aa183a532c0c914c9299e7d38853216529960c7805b00ee084c3c2803d250a07e413987350e464a3c36181b1035e071c2a782850ce20d443b987b125ea0db42b148c388460f120a8cf8b1e5a08540a888c284773bcc51f823b1e01222e0c78879146a07e444588531f5609cc30d80411f4e05d47d24a6384aa004211dc037010d08de11d86a3046d2976092817e8f5f1ebc3498f2c946b468c0fc48c383da421a37fc18f04264a1437f81f88f5f018c02f88c301621ebc517c2110426230691a8f308f5f0d640c7805b00ee4a140fc873524ea4b249478743038e097c15888c1023e3c4c0b0883f0bca1c947a546ff831e1cd494781c70ce21c8c37f92c900b601dc01e82730f5d281639991f10e5926e612a80ac91874a5402f47af807a1b2c0d781b101da153c150838d0ac611c43d7488ba16e186c1f090b290df123c07647039fe2186c1f08fec8a6f0bdc1a5834080c714dc845805f00c63cd43818f93042a) (ReplayFast.packedGroup 6 0x432243cc3d908a214940c248598492433420b841d218a45048644509800e02cc03d87091e6a415485d8509211621e444990c1048e242c016803310b24292485c15900ae01d4714921f121525965a18136921702b420891e89127222c36d8e2900060014379488b85f211049178853001e07f243cc0b302922cf47ec90a5009648cc108885690b308b4919485385f2058c09b4509800e415485d87090a1243041ae82471e6a2cf485280330476405c3f9c76d0fdf0ac41a345099e6a2cf4852803301660be42848735243e018486583db218d1e2612388928e9315642e545fb8bf602b2384c1ef000d1bfe02a83a08b570ac4399456b8dd21c6a28ec43314dd14062bd86170be10dc61b8878884e709548af42358aa6172a04bd1f10395023e916817280c710bc1de405fa236107488b400780be001c03190bf20d243447ce8075012e424c0ac82351e7600bc0478fe10ce61d2481442359f3a41a4849814b1216083610b8852812f43448348f9d252a3cec017808f1fc219cc814816110b1023e0a780c9005e063c03a805b1c521b6c36e9211245e1aec4778733250207e40fe86710a9e085c17d8a5a80c7001c02f8063011e025c8308f83031e08540fc8735243e08d4830818f1f0608540fc81ed209a00e4139907a812f025c1068f99005e052c0ac8e290dba1b84374871f087f022421ec4ed02e5107e14382fc841b063c106802f087908362808f630ce63ea40ac8f75019a1efc15a82bb1f56107c21a814d0e11025e04b8f991e6e052c0f6820d0072429a106c1ed21c6429c0c58219010e1bac3768723251e1b340d8820d10f9025e0c7816d00b6025c28e802d0b5610fc05d856b0ce6049c7ba8071029607b444545ab9de63c4c01b86731e0110fe21f86731eea08540a5885303da404221fc16d087d025e0c7816d0a3a00b404b85ab017615ac093883c8ad728ac2b589c1006e07b47ea4097819a05647798215029607e406982f7012d16ae0c781ed10f228d42d5814b10a6299c30d90b68b573e9c7c78213146a186c7d5443f945615ac21f8037138110fe0b68a2b02b201d47b18fed042a07e451a873724ea1c7c21f92ac8ad7084c429803d1ec514760c7843d1de627040c7821303f209cc7d5443d829608543f7408f80c6001c02f808f20c23e0c823818f042a07e439a921f252a08d67928151805e38a2047c063000e017c0a88f99211e4a5479b802f06b2399c7328e290dba1b8c37488ef0f2e023c81082c9023e19cc39481131fba009400c80c501b603640a780eb010e0a7c108821905ea429c33f86750386438c32b855f0ad6154c86d86ff07a6184c2d5408f805e38a436e88ef0db648ac1ac807500b60584066876d02021edc15882bb056a023c86e80bf0fe606440c582351fba04940c3853521be126c8704235829e03ac07682a308de1eba047c4170e4a4392031d05500c642ea003c05f0a3a001c85f906921a23cec21e9093046a023c87848c188460ef239cc2a3233e1dcc1a7408f82b21ce471486db0dba11044778859205219cc7f080c90292023a42cc0750e9303343a44739816a00b401a90ed246608449428577228908d60ac807b10b240a43398fe10062056403a87391c520d2c36d823501462d3242cc0cd00ea1d2401a90ed10b21b6c97583d921ed216602d922b24221edc08092810822125c3e9c5770bc91d260c7805b15f638a221ed0d10a223f84018843c8d7b45a4363443da1ee02c403d843d00c21b6c9088965250110f61ed90f2846b016c71486db17221eda003c51d00be001c85d90611e6e016c03a843d1fba19cc8108161019a144484787bf05621af486e8749214e438c025805b0fa61b6c37187b70d9a104493d8211046a097c309861721ca0954537860d0b0a172a3f9c4970822484402d887d0aee0f148a2836921b600d435d47d3a5d60f6c86f474980b6062c97380330fae1b6c36e86bf082248ac908836902021c0e594887c8d7b19cc810906102c201d403d86bd169e028c1a3834b0e1e437a377c4e10a451af63db86db25d60f5c86f443da0c20324018843d211e05640a487f2887b10f486e80b50062418403a805b06b208ec81081610eda2b6415886db0f6e1c94872841d21c215e629a8184887b418403a805b00f610f484781590e722b641a586db08821edc2968b4f05ee12660518344887b418403a805b00f602c45a7823b204205843a4423b86b202c41ff40978e6a1c0c60082b10e59001e00380b5172a147402f809704763c945958fcb009619cc801815b093108ee00380b5012e2e5411d843d0096056405a84998d7a02d40c7805b00ee07e451a873524ea184c90f92ad25d610441e38464887b28dc02680b51725025e04b88c0800f001c5ca851d00be10f479290770fa641ea21ec007016221645ca805f087a08ea20fc05b00ee0f6c97586db245648443db87c32502126c24c857b0af21eec20f443d887a1bba433c373074110f6339886708791bbe3778b2d0fa7028c1ec861b25d61b6c3e986e290b305448234007800e2e540c7805b0a3a017c04b8a871e4a41dc5958fcb009619cc801815b10b12a1e0038097172a017c11d8a87173219cc35e843c8e131c245cb83d907ae4462384d11522221c24326c3db25d510f60ac818f00b601dc0fc9285087a1cd493a85772076487c60092ad019a)))) (q (q (ReplayFast.packedGroup 6 0xbee94782fa866307a480842fb856e1cca177c24705010aee1bf837d0cad0ae605e817e828f01dc17c81468567476443e429f848e259a11dc2b7018e47d2106c379074104ee21183be825f0adc09d4119a2c214ea069c86d03f9001e284800701a604641068357048e41840978fdd0ce640840b080cd04763e640178e290eda1b6c1588441053e0d5c0a5908f017a297211dcfdd0ce64084066816100ea016c05981e90096429c0c5803325ce1db436d86dd05760ad491586bb0e42040423a823a853f2cbc09b423ba46608440d781b1054a152c3d7412f86ae091c830812f1f32053c11d829f204108ee1ab824705920d1a097c0311c521b6c220906106ae091c097829f204208ec21f908f05ee14b214fc0311c521b6c22080c902c225943b6412f80620d5c123812f0fe64082106c0d30a120464003906121aa08347cc802f1c521b7447786e902c6016c03a86db24224d8c81081e9214e062c130887d05620acc15c82ef1179083686a820d20c109860c592e723b2071a097c0b3167a04bc853908f031600cc97381490dba3f74390804b0236033c91980f104220a7c0d7420d816601ec0b1807500b607a485390e303164b9c36d92110f6e21f4208857b21ca0924056411981a6001c0f78f3681a7142400380d3041a0462118c42f0789083610686db24221ccc158818f245e07f417b875e841b4b9c97581e9216e0f6c85a411981a61424003811920e2083413082fb04621b6a17dc1511f0509860698119000e14241068f83031e0dc40fc821703d24132118c18f242248bc399833103f908360598b3d209a215c0a2c211012904660698509000e046405980bd028a3e8484b814b041a08c2116c0611a4602220a2c893031e0be41b881fc82671b943c9844e825f0d941ff411981a614240c7807700b6001c0a280fd04c2058c44981191f4200bc71486db0dba484491786e911de1ccc94081fd056219c417d812f026628c404486bb1fca153c0768471045904660b18893031e01dc02d811925523f9406480311c521b6c36e9211245e1aec4778733250207f42a7867105f604bc07684710c721b5c15f4261800e14240698145031e01dc02d826106e207f417c82fb1f4200bc71486db0dba1b8490887b70dd223bc38f873325021044158867105de3f945189097029602240b98525087244042338623221215ec88342ef88820bba1b8c07700b61cd493a921f251e4ab471492eb2502104401a802f078e15dc8a18fa484c3001c28480d3028a0dc408c838b212e09848de8fe4871701ec0c7807700b64aa47f280c9006238a436d87b70d7610441b480ad049216c488484a5083a44121b8c18f00ee016c17c81fd0e6a49d459e921f251e4ab49738e2925d64a042088035078e15dc8a190b085df03240a786bb02720224076854f08f208b61c58370828b063c116903105f207f439a921f25ce38a4808802f028908b617791eb056e0334116823183d242b2116c18f00ee016c0198afb25cd051659e8f748233084411688572159034e2848007023205140c78231017202cc05e8ef31e5a052c0ac86f31e2619cc21f8f0105ee032406946f382b2091c0c780cd01a60bdc9064231831e07bc1188f1306ae19cc21f8f0105ee07f439b92070a5a0ffc79642318de63bcc1188f2d029608340f48f3084630d5c1188a5d147d1bce1ab8161048e0d7403d8247244113ee2a9856c887f091c1ab82c906810d760c7807700b647a441f928f25922d2a118c35d048e063c0b080cd01a60bdc1a082b114090466284818f00ee016c0038119017202cc05e80c11e4a3cfc7968ef311263d1417c814b0e22034c0fe888b02e6000c93a86e7255a10e40444119800e04640a2c1ef1e4904ee02d81450e16048e8f18732823314240c780070276048c449811903de3cfc79682f90de6222c38880030dce10fa08cc083031e052c5158f2d212e011417c81fd0e6a30043918761201628b408c81eb01e2421c14f8039042e06ba091c18f046207bc79f82f9024628040fe8f011e261cd43808a308463020c0c781ef1e7e28fc17c81fd0e6a30043b083651e26045c0bf413b8a12063c03b805b046220f444987091e7e3cb417c8a010e2207f478981730e6e49d42929207255a04ec26384fb22da3d2241ec2310a12063c00387091e7e1bcc50080c91e263c0408b92fa8e034a3c2d54231846214240c7807700b61c2479f8ef305f2058c03d81fd24ea488495642ef82c6058481842318a12063c003824905de1c0479f8ef31e5a0be442c814903fa08bc1188f010e6a0c442e48c01121a1d8408d8f128e03063c43c87011f4228ac17c804503fa1cd460087611eea046441e48798492063c02d870110f23e9a449c16302b2425a42cd29b24663cb402581491e010bbe0038249031e01dc02d8365030a216429a82ef1e7e3d2c7a482f902c610740a3485982fe001c1248077112621e43808f3f10b23d2a449c1291e8921e603b8fa11f5a216617c8163082e051a284c007217614247c9885920aa21e410681e9214921e60a5814f21163f6405e835d14b921663848f3521764154860889320aa42ec3848f350a123e4c01780071c52052c84580bd2182058c17c805700ea1b6c3728441245e1edc3c981fd03f6003c1088085027a131c42c83650502184c8658879218a188c866841d0af2) (ReplayFast.packedGroup 6 0x452c21d414587ba0512268cd23010d10ee392857920ee418c83f83470b5e09441239057087641aa15ac497005e03340b08730828b14d423141338c96195408f84ab05620d643928125092e04cc0a2807502c2033426882b50f3e1db4668841b0af23fda3cfc41319a11db601887318fee040215ac4d10c96195408f82b106b212ac2178ce90a0a05140998161019a125c080870524161c8c263812502522ff415a842f22961ebc128807b019a058408091690dc201d490b9141005a33445aa8ad9218e2b643b6806089a30ac41ac86550c96047c255842f19d214140a2813302c2033424b81010e0a482c39184c7229604940948bfd056a1ebc123825124ea134479d8f371e6a063c1a182f7145e2fe2391caf50279193e01f87308a3f16bc2f9450580fe093405642b5819a058403a84970e4a15e41a38251020245a437082b51df2338477a42b599c600c456c80611f2e0f5c7ca414582660d6432a864b023e12ac67481250252051412887ee828b486c18382b117fa1c940a28ced056a091c3f74145860e0bdc5fe8725085e193c24b87af048e343490b802d009e34a40a280591dfa3c7c7948f1d1e463c6c0638077031e12441098bf90e6a1c8c3cf86c303620e240c285250981051621784971a6e147c29285051c521b6c370922f0f1635040c7814517f135067e2906520be0f4424884c08a0b414482d9055209616bc2824d3799da452a694c05920ba3c848298fc720da419c03b818f018e0f4403086db245e1aec0fe836b0b5a34a48344cdf87a2124469b8060856b3df47bf8f531de23e1c7bd8cdf05692ff618483428c73031c0668f5282670ac41ac86550c96047c255842f024a04cc31c8bfd1ee634fe12383469a6f4a9c0764d0d809a485a5fec11f0252192c32a84ab085e1ebc1238f1100620ac41ac8725205e093480f8251202a299671486db24224a042bd902c8c733edc7a882470f5d04ce158811f024a04a467580a704a209340998fb31f6a3bec15883590e4a3f0c32586430c9e19541b7802d006600d47d88fb9032e0dcc015829d06850dbe71486db24224a042bd8fc082670ac4674835902660d0a075c03100ae2b640c786db0dba48bc90888ef250219c415f87590dae467c5f4836f0a0a07f495c80eb01920bfa1b7c0770b5a15348ba8a650b5e402431c80c906de1aea532d003207a18e4064848701d904ce1ac872506120c1c17b864b0caa047c255812906b20c8c67582511a1a485c0168a65204e3c3c0c290250a4a14d481183d70c32105c0998d3a94cb485c5fe864b0caa12ac21786530c9e05b4016804d1a6e1cd490f8d3f0a3e14d469d8f091e1a29947854d3f9a52171c2e980949a772b64030901907ae406a69bc1fd1752063c8074bfd8c96195425585ad1a52485c04a802d009e01341088d371e26404480b818d17f934de03b85af1e324074804903900ae2b640c780c91a670dac697c6bf0db934a6217837b07f934367778f791ee23dbc56c818f0db648bc0fe85ad0b5e3dd48ba8ced8a2e0612675c359068d33a61ac8ce78562339605183468ddb00dc10a8ce503f61cd4964921f0dda38a4043814f1e11339610a85ad22ea339478c85af1e25339601b8e290dba1ba43de8087080e053c8014bdb9f7e3ed47de8efb07ae085401780610db648bc5ed8bf91f62063c0ef8fb299c73d6c7b68f531eca01dc0b080cd19c3105c6684cdf8b5a16bc8ba8f8299a301649cc4137818e053c0b08137259a04025fecad926ae2fe25f9c6190ece097c2038215229641825f0d08520ca186410a825e97bf01540154bdb831a085c5fc4bb397660a3c1a14bb385ea1ace33a86b323052ec633c8656975f0294051860c90cb09744328bf89753063410981f8974318641314b9d81ae0452543c429150d2e660ad924302092e5e185824d06812e561858706972716d419181f306192e4613f8774969f07d42ef90d896970ccc8d44b438866453259ec5470ac903ee23e84dc81eb03ec00c80f4965f177c3554b2d849a0d1a595c5cf0d492bee05a8466950f0dec1df43a98baa18ba1cfc39f003a0ea2537c3750741299e8c186470add1d563aa82a294bb094c3084a5b8d6e09ec3134a378d7214ea518c0bd023128b635a84590a8528ae142832d057d0dde328856f0ada01541bb83a0940b1d8c13f86c48627080c1894a018aa617124e0c67b021612aa4b2c06f07c9242e3f28686917b155c2aa802a913b2b741a8488f911e13c444e48938406171a445c20306190c06143830090f30654104486d80f201dc3f948598fce1a1a42bc425107b117c05647f38a9216da3ddc07908361eda3d7c07b016202b23b6c3d707a243148618761816a1d7e02792168e131d7c0b087088ebf1d7c800816920e91d7e0b3816302d6401a388c06107ae40122bcc0bf0af11c260b2816320691c0605f92708de70d3419c468b8ab217122d8c34d107e15fc19c456b881600ec045454f81ae05022a5c4d70d1514b6043856b02e5142608882e5022911e60b382b701fd0ad6282818f00ae01dc0188ad9018e1b6c36e86bb242248bc4778733250207f433882b5056e153c0cf82ff01de1d8c23887ba8877063c21d443f88fa145c26d406386e6129403142358ba208d221cc213031a28d21ffc6db00c10e2e03a805b02c647ba1bec03300c10dc62c285890cad)) (q (ReplayFast.packedGroup 6 0x462a6dac08f25cd36c63bd87e29b5f15442b74dad8d6e338a6d5d19f054d368633086a89b23062c3ef4d8f8652469a3f7c1610fdd36268cf82a29b0b17542b64d8387321df436e4739850a1ce26bfd2f104bd35f60e691f1020d35e619691951aeb0d3c6b7c7770ff935ae13882088de705743794d6782c2058c8c94d6186360c3a6adc18b10f9355e22487158e2a1e3a021c043015e01c26a9c41308060fc41cb877f0f0d353e21883be9a93029405186109a8b0dd41fd44d789ae46b26a0c4d3027934ee0b5932e8d3705840668106822f045c088462d89b2452a314c6290d3618b269bc0db09420452694c167020d2d6e0b080cd02922d6a691c07919db063c3ef4801900217c25becb8909e22df2675d12f0a7533a621685bd07060ff247dc8fb11ba03a44984ce78fca1ec42b14ce38d220c5c3524ce18cc61a0a636c67b0cad310635c916a9187230c1f24c3b87262ff62a4856297e719ec2554be188fa2a1c26d4bdb872216842b14bb38cc21a0a57ac5510ad929be2b7856d00aa29ba532c5dd0a9a16ca1cdc39b073a00aa51fc32d06a11d26040807f0e9122be12c861e8f6b15242b287558eaa1ed2159c2b300c1229e42780e91065221e040807d09bd206640c88a709ea221a453c4f3103121de89386aa9033207c278881890eb09ec317485d8bb61aaa42ac5f90c4d210e27a84e9111120363d687529013106c2fa88018f4220fa3ffc33322591fde2a4856485e31ffc40080e91011027e42180a7013e1fdc1a4801f021e0bc4406883290871fdc04f801f021e029c1a0880d05e620ca406c11f0236210a3fbc7f710ba2154274880c906b1b5430e480d906a203242ec01f10ea045242ac8af06662152421c07b00fa208651f8a64813f007c08a88750fee029c04f88a7104221dc1a488428daf199c36b4843803e045443a8855021e217403d8af5147e05ec4218b559fce053c7d14a3f947e3f3c0a78f8895eb01ec03e90731f923e04421815302f6411243bc7f710422154333828b01fa029c03d834110ee0c9440782bf147e0bfc5f4875895b346043fd4a6595b2411236bc2bf0d0e1b5c3f64835866620d2453c4e909ca207a04fc01f013d21d6040807d08fa138242ec333115d2146333828b054a1bd415f4843912e12ec453480f8cce0a2c19291928fef203c3fb887510e51fde57a884310a20a1400f810f01fa029c03d807d0cce0bb41a0885d0fee0afc3ac875b233e1dd415283510292299257ac01f05d6043a56ccfc914cb054c7c04a3f8292052c7af4a2f829e3e323fbc85d0fee214243ac01f05e6043a3fbc32d10e9068e8ee80fe834306840d186568feb01dc41f46bb80b6062c35d47ef819a33423d7c0fb08011e7e03c84190f6d1db60b591e88ecf14a4289473186160502391c6690d551c4621883c28ddb108c23245698486087c0ca820689a3011c038443b8b42167462043f58b2e166c2c98c3a87d31fd43f1436fa2661a12198c5490ad10ad620384031ec1061e2788c6c828b187c09bc6d50fd504d644e912482670fec2e640eb817e02c47b2408d8c32021e2d7843880cb162c0ed400980120d641588bb300120d6467381868013192c32a8359056204a4092811f095610bc674872517fa14140998ced229603ac0048f251dfa3c7c79580370b5e021c6758251048e3c74790818f042a01940454087885e101c2058f27028a3c8a004c129024a047c32a864b095633a415883590e4a2ff40998ced229603ac004849702c20334080870524161c8c0438037026a3c02043c161019a040438286e9010610bc28282b106b21c9404382b51e023cdc51f8137011a0bdc0fa834104a2001a15ac161019a040438286e9026a053c044413582c203340398f0708363342043c42f0a0a021c780840708163c0c0a28efe810f03340b08073026e053c17b8341048e021c79b83e919a1021e08087050dd201cc0438cd1042a0fa479d4009885e14147898efb1e323c3c7848037029e00248a08f148013106c2d7840701121b9c917877907e60fd400480130f7604d40fe40eb8c96195408f82b106b212ac392842f19d21414092813319da452c094802f056a10ec075836f09a20cc420386ed1c510cc601790291f7640f40a783d70f96085c19846ed8dca1e4c36e86e9005e02240a781851f7e3f0c29283d7082e1122268c02f204a3ed481083d7029e101c116436f805e0ac4392914b06de4094813902107ae105c30c840700c24c7c225436f886a0ac4392836f04a21bb21b7c215005e13447e1836f1f651346017814f09a234ea376c43517fa1c941a082f70dda2f6a075c2b119d204cc15a843b06b21954325811f09562ff46768347005e0ac41ac8725085e141408f812505060c8c128824701d640bc80a8a65203d03ae2bc8fbd204640640a780ea8877192c32a811f06b212ac217850517fa33b48a5843b023e0d6432a864b09562ff48028725201233b48a59003005e1c4420386e519d61e4c12387671ffd0ad6099802f0c96195408f84ab085e33a428282b106b22ff439282b50e621db4203841319d6091c71486e30dca1b343c981850a4a11241eb8be120d91db615a802f06b21c94217850517fa33b48a5907d20f20f5c03086e30dca1b343c98347048e2fcc834473185621954325811f095633a409982b506b210bc2828bfd19da) (q (ReplayFast.packedGroup 6 0x177c30e4c9d809207c2634cc6919392ec632d85511761305e60284ed182d3cc627c8f309f8312ec25e891c9f7b199c3318b1e9f7732c425f8c2296732ce425c8b0a9d130a1433382bc986b2f4c25f8bb6985b2c6c25e8b08984b254449084b9126d12ce6128c2d1d1212ca612cfbb184a30d27ddcc91195e12dc60b4c25896212f46124c35986a12bc66944b3993212cc6104fb98cc2199c3318b489f6f10ac7d44fb58a9a17742da4311861e0c4403f829a9f6701f403f831085370a6c14e802a9f63090c1044fad838215c27d5c0ed236205ca7d4c37507f93a9e2ef8da097273a9c1fe47238a9a17a45c987229aeb19e40ea85510b1d20d66ba86aa88871fac22185a310693e9e0a2887a9f4b178c2cb861c9f43163c21883bc9f3b0e0c2b64f95835616747c9c66110f6362689a87e50c6a36227c7c6330ea93e2e2ed86269f1345bc187824d04113e1e14291a49f0744cc3414f818aae06d42b74f7f8baa2bd27bdc6770cad203640683309ef30a5419f830c98ef31dc4f184ed141931de27a84ef18ed3dd619691251d921f8c293912723293dbe7b78f7389da13bc4ed4f719ee22f2427a89ba9ee313b427789b49edf31c427a8a069c3719e470d4a0f9ede31e427a8a0e9edf13b47a5c4ef13c92a8e5518aa1954213d44c44aa389da13bc4c2498b954613d44c54ea78baa3a9a358c5d50d613d2627389d28da71b4c3424bc589ce2f12650cca109ce315a7a2cca509ce317a79fc29506291ce6196873886df0dbc5fe4f3b89ce317264ecc9d09ce138c6294f3798ae13b46544c9d98a213b464e4aaf955e139c54e4f3589e626f254fc4e5153d31be27284f118dd3cc62f486690d51242e14292f512152a7e2788a9e98d3139427884eb18d13cb647d918a9e5713d45234f27953a13d44c34f2589e2278a791c4f113bd3c8627989709e3f13c427989849e3b13c45514f1b89d6266278cc5470cc64ada338c2850ce21dea78ac27d0c5d16062a685e90b01203640682a69e274a0c31747ada58e18ba3a9c549050a19b477f87530e9a1eb43bd848906613c460638df89e1f06ac769ced322493c362758be49e171a1c3f287b1233e0cc424982a69e1313ac4c44dc784fa371a783c4f518a93c0e27889da9e0306ac77fc28505451ac635886249dfb06946d74ccf896212ec6674efb8a9a17a42d94ef988b2189273fc16d1cfd3bce7798ef513a613b44f54ef589de13d46294ef389e213ac27989d89de327d427a8c5c9ddf2f1427a89b69dd7108429d4e9b865a3a6a773c5e91d7d3b96242813f09b93b6e21083fc99eb0e546734cd799ea12b466b4ed786f610a41fe49fb896227ea769c285235d3a8e05180a51d453b3e36282a5050a2bb26d5cdab0d0d216633088589d970c9409a4ec9865a04d223fc47f00553b168fd86869d871ad429d4ebf8cda0cb43554ebd87061002759c6b90a7610d430e4c31897a30c2757c32910f6461420f4eab8d8a468443d4ea787060dd42b64ea3841e00a42004e739ce61fea619c4bb097a30ca670c59719c13a7e2d186829d3b035c0a14e9b8ea2462a74bc59d0c3d32ee66185e319753a4e2ef85e919793a3e07488e69d1312d425f8c149b5736ac3f24e8580560a74741c4810cad39fe35a85409cf7177466043e987d21a1a73bc329174539ce3f3887a973301645cc48db81d2236a737c1bd0ae939ae33091349ccf093c3134e658336092c1074e618146083c0128140985b12e425d84ad1859397625a892a9cb3093c3064b4b8cda2d2a0a3c163028d339e2c98ce69baf19a46eb4d5386d6354a3b6c05b0ed9395621285208ecf10543b3423b82ce08ea1b2c0bd06c9382e2e98e0a9bc703246f1408b8072022a6a0c1651a8110ee2c9843a9ca3091c6c649118d6a244228ac16b0a291f2e01787ca9c2b104c70a4de5806e379259ec5911679019612980649c9f0cb48ca4e43851e390a500c5d114010c0e12683028dbf092c36f404d809a070a725c07500ee0c02724c4331c8f093c0564e4386320c321b2c365030938fe2a985d10add38ee05a80949c6f084c4554e31885a093c2e0860a9c5b063c0e64b9f80a203e24ebc4e513ad2d562ce8597173d275e27984f113ad22ee5aa9072909f213c45d8833112203a41ca8d9a9bd703a447a84bd1201234646a88d1097a2392517cdeb145e4122337c66f0cca19ac68f4c43925a13a446a45998b3e16642d18d06987316442cf859d18850fd661e83f51871389624f91aa89af037c26b4e23a3e2041270fc4170fc1386e32b83790ab600aa70bc373118138561b5840307e10c5e1a48347062e45ba38bc19b0e2d384602083cb0ac20e62706c0311c5118260c981da8c0f181c05586089c17080c11c4e09a59a04f2702c61b229d06060c08c4102fd339e331854719ce1a126d8c5470b2636c43424e0189ba10026fed19d0d511bf626c814286070c0c37e4df982b633426facbf925921fd26f8c2b1172d37be24b87c29bd7054c0a48f849bcf096c1a9408f82b6023a6f2c1530111378e01b814f01d9378615b87be811f023c7144ddd8db638a2045c21901151e6628787a30e1912563cc84949bb3062c0e34dd78bc616026eac5e3065a1c8a6e9c6650d0d37463db8cd10db63af26e6c6b90d4a0d8429f4dcb8af6356a6e1c3e910f5370639087429b7b056c0bb4db98f8a) (ReplayFast.packedGroup 6 0xbf282ec55920b92fde2fc868a96c301fc1278caa95ff2fdc5b0833315fd360e01a836b0816360c0305107849e083a882c423078544061c88562a1fb35bc51f4dcf8a7602fc29f4a1f943e0fac5014d6d93e20fac4f44d699ada373c0a98d689adb053c0a48d6ca1f33d9c7e6814b1fa543de12a860ca1eb1c7c3a3497589ce25d2878c0cd020143b6978825c9f530f7470b442188423ea2875c3e709b50bfe14582fea1d31b3496e50e580ee01d47be4865831a084c43247859eba3d5c3c28f5a8fb33d7c7a88f531eb21f647ad4d0781ae0442678ccf1196612ec683495388520dec1e249158af6356c39787a90b4905be48a895302de239a7dbc38309c213747db8570a16f174485b4eeb883a17da160c05900b60b0270ac61d1c2a4052753c5191dd6136a6c4cd890c623a9a6c4cd890d0935fe6bf806083ef01540fb81c28897104c22550e383a602b23aac4b50ea943861b983a6a1bb0c641574f219e42291a86dc45907c91aa633185e90d510e0e32884dd09c20e0c7e847ff8bc6165c3ff4b3597360ccc59a50d98ab2163a1f1c27b0d6e3f1c31786270ade15d421385530c22352412981f105da01241f150d5863a09d435b8366a1a3015482046f58cda1bd2866cbe509d62f5256cc66d15b24652865c07d017e4912864c36b00821b1a862c0572659430e0b4849b2075430605d9270a17f01fc12580ac80c70f74031422d87a2102c11650bb8a56057c0b94cdf81ae1bf21afc03119bd0d561af83550d4939662e08e5887f702d42109217003a0fea85bc5530b8d42968528772a1671b8403050a7a14e0b72858d18f0d8942b67278d6f205d42a62e083fca14f0c8c1f450a597d24272850c0e92315427614382fea12f04b49554137826e1a12849c0330d760ffa697cd2f00c1423e2eb86b704ea189a445c31b1115224e2e9889283cb062c0f28dd8a0bb173c82e4ef589e63bd2705c31b1c1506de2ec81b6822f033c08b484f8cb6213a845c05b244d0e1e02c8386901301e4404508780b248ea6b3c1591acd16c60ae85b0a107056c81d507f8e561b84714800510f91fbe03a87eea0fb17e41fe507b808e4662022c04500e141de0e9858e9f5b1e243134cab817e4a7a44ec89d0d0930ce1248d8c97232e4481747ad8f5a189260ecc290a2e307214bc299052e15441d7839b1f5a3eea60ecc33183a12fc65550759e5241cc82c9363200941c603e808109c141ae086903109552f463008628978f154433c81d51f412f165e28bc709e22f42444c4e509e22222834c5750ade15541d05067a3fe024a831c4bd096230ba830c4f90a7d07460e88610982f17546d781c110cd2c2e60b84eb09e230222abcb0b167106de2ab81b70add2d4e5a98c0299b349dc049466f8cde336280cc5fd0b8d2ee680c84b1097a2ee282fc51701f52f162728bc4a0bb17e42e3505b98da2b9282bc07d00fe45ba82acd490c514106040904098db1a3c636505386520bfa636cfbb18d9414654881c898db11f4636504d95220ef2825c2430492171a823c0550ad9411606b810ea0830dd4015503f8202002c3db503b818e0402616d39101252c2e61684bf16151d463a882a2a07309543085035a0da0d348245031885e0efa515c66d14552d4e5da832516a540be1948350a05b12040704df9819a37e237aceff0dea28aa788c07908363c42585cb07161212ec58550298cf23eec32b4c35a04630d2813c2450b1d3f8606d86569d0719ec7414fbb852e0a640154425884a118a3aec75d012537f648c84bb123937463308fe097eb43a488682f921051abe35486af0cd22eac1948bf49a0719846fe4c3780b6374261acb6706662c0a5f3c67b09020a6432b4be3986e2f8c7dd4ae786520cb45734b3996722c8a5e0cc3517822f5c25c8be6986b30d425e84bb177930de6268ccd0972340a5f1c4bd097630da579cebf15e61aaa5accbd909ca2f8a57ccb5906662be2811c32d15e70ca45794e73831e051a66cc66319b130c67398da0927730c4652492d925a12c449d446b8bbe11aa810c16d0a8524864908936a03b167480e501f8bbe4076196912c992b12f449548ed91d612c44764c29992a12f42588c28992b307425b8c94a0332edc25b8bce952319dc2c74921924212bc4a24a8b9522139c54550178a922f6a5a8c6610cce2d42569c5930b3a2b4a80ac5490b6540462ca8d1a9f2706ac7c94c11865a0d3a55bc39518212abe2788ab6953f2a7c557500f94d206ac56f4f4598de3d12805cd6f0d553cee0528522830f061c2728f3a830f061c6514c118726304236cc4f90db1402625a8c929f1f13b45874a7f8b4229fa753cf8f0ac934660d5880c90b316747398ea687d319841f447559a3221643fd43318eaa0cc2803c619238d242e333890a87e3106c1f84f0b89623b4a406cf0b091a123c406500384fa117431447f78d0644cc3fb493d896224f2800c4ed12493ffe1a88bd698e30e541c98c0e90ef13c463847cf90ee1f3a7fbca790f2a143a7f9ce4f231e3bfa7f8c5490b691ed614281ab0f692e465c882a49fd313b462a4fe585760f127f0d12b0d0d3f760df85709fb3177c7d34fd5873615b2596d16f165a0c3a30fc25b0c3d0e761ce85709fa310ac1fe4fcf89da313a670cfa5026e33827e5c1a51f9315442b84fc78baa36ba7e2c5d50ae93bf62ea8efc9f87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196432e814f0d260d041728bb902322b9c75448138d321d4e34f86268d27196466e906319350d0617286930c861a84053905706811a4e08c85570d321a7c34982730c4a1a6434f8fac8d27027c08c85570d321a7c29f853b08ae02b472882550c4d118e32d839e829f2b0432c8c9901d227fa04fc119013e053a22ac6671139053e32c85570c82053c1768e13178211548388c6888ab115441d882888ab1a6434f82691d22189c1a68692829f053c414823b1075053e34c869f08c621d40c2409f8232155c1e3806f08aa357401880610dba23bc04f823b015a01f403d88a71bda362c0a78de30976208a11dc6990d3e09a4313824f04a6095473a8e531d5208ec08f8dc8813f0f1c08c806f1aba00c403086e30d9a11542ab861301c61a6434f812b1c260b9404f80ad04d23a4431392dd0d27095475445578d2633ec2ab46938d32117c8aa45578cb20b942ab82ed17822f8c672832d1d510466648875302321a4c4098b0a88c70284054846290531a6434f86251e260042409c65b097a168425f8ca68d271a4c64887531052204c1ea83db079e287c59b48138d2632443a981191052196c34c869f1026124460c887f0b26226c60d885f0a7e2b2442b485f88be115c34c869f13c5204e32186a10d32287c29d889b0a2e01f401190571102204c8b58ddf0262217a50fc65b0c7619041cf8a1f0a6a288608f84aa943f0b94176861301c61a6434f853f1c0e12940958dbf03de420c3138e810e161c9436692dd1d31226e34c869f0a763c4c2a1862f0a363632349cc910ea6046434986590cba23d448c80e911a11a4e32d84bd14410466414865b0d32196434f88a711360f541ed83cf166e0464612845708be0e7c6a580710086007409d869313c7456c50f80ac8d27278c6c04119966e04643498b1e966f196c75a8d5110c701244314b1f914e18ec34c86590d3e190458f8069166a04842558dbf05ca079c0f78b391c8a189c15b82731d312cd632d8862963f1a6434f8d4b084645140568ac98c02287e13486268d27196c035811d873e352a08cc11900d6117c6a84119914e1a6434f81190cb618ec320839f1a961a4c6c089e3023a14d425549e3914e1a6432c869f0a7e381c28b885702a6452c13489e31d62189c2fe8a1e913719642478c209053226c247865b0cb220a244dc65b091e226c2d085a3196928862d089309137196c60c859d183d20a665b8cc90b3e30823a9cc910ea60ed4178889b144220a2563c65b0cb2212a510c3b505e2226c32c8a3118ed258632c8b23199a0ccc5c5489f8a3633aa44dc65b12c2227c518889b12aa27062cb8958913f12ec44f85931299258632d89330b2624c24a7c659126d227e25d894e913716742c9895e85e31974178484b996e33242c88cbe9053196c32c896112d216444ad475399220ed4414865910961d4c2478cbe8ea7029c172889b0ea6123c8b74753814e01bc32d86990cb21a7c32e8a3104d233c431382530bfa07c40d28f3709762b2467e875319f1226e32d8659163e2d1c59d84bb0b3a2cdc5188b44909720a4425884d1136028c053806f01c6190c35086990d3e45b451882690c4e093c12a8253061a07c417681850256153c6868d6891371964427c48f13e9213632d86590cba2702425c5930b2e212c053865b22de28c47f48ca69097029c32d86430d421a6434f84910976212c4268cf31e2609a41ee8627049e09541728e99061a2cd467b484d8cb628c4509484b8cb6197451080e914622b32414cc910762038c32d865d109e0ed4563884d0b26226c42580e91051213632e889f105603a44264ac7876a0ec432d80ad22b233ec8b784bb22e633cc2c98ac6a2e7196c32c85970b3a33c28b7c65b22de45c62cb859d196545be32d8fcf996a164c65e4cfb8d321a7c7e74ac7876a01bc1d886990d3e2b1c0568ceb19f63f3e22e8f14958f0ed41d886990d3e129409587011b1a02b4317915919f5288632d865d097603a4563484f8cb6196432e884f138332dc56780e91429213e4538c91109e0ed44e048a78cb2197445388a093831964056900322dd027e32186a1013d213e6488fcf01c618ec32186a10d321a7c3208431075a45c425589c1144245b4427862f04fa027c056484f8cb219741ee845d015a213c4504a218cb245cc2c8917d015a45ec22e8a20a2f745f4037917b07c945f632c8832a2f71a6432c869f015a45ec8be80bd0c5e28828bec659018609f4510517b8cb645de02783a6a2e7196450d5171875a10c403780e30d32196434f84a502560bb42bc83e522d63634317916fa2ce45b632c865d22da164466480e915bd45b632c865d197e03a456a516b8cb6005c1d3409fa0ae027a8b3ca1b0b2228827e7c3b519231964648848f1931115634c869f08aa10c43124c91891e196c649859d0b42325c60a889514623f3c6484a318d321a7c518516598661892518c459122228c451649618cb225828adc6011955456634c845b22ab05e42a148f98cba23e446b80e91255453e33c82dca293174c2ac85c687030e0426a84008343068410451438356362289ec93d125d44de0de85d90add30ce2198c32a2671754312512b83e201bc17a5115886610ac345511380ae29e2876d0ed25cd444634786a489fb13f46d0510d89ce27527d5c0c702b63eaa0a3c41b0b5e051a884c3330516) (ReplayFast.packedGroup 6 0x2d045f78325174926ae4d58afd06662d7a4d5c32d06522bb24b7c49f094606724b0cc3516a5253e6a1834d1a8d23ae5eb89c501d22a22474c4a90cad231e47588c701d223a249dc93b1fda102c7b2493b881e100c7b147158e2a112a47cd1692191234638292750fa9232e02580f8807f013c32d803e8897100c22548a78bf24362451c6530b7e0c5a44fc329065a2baa022c0bb008922765928b8d064a2f6244dca4309e625ba44cca6f073d225627984f518ad22261ee856c90e321c425884bb114521c644a84b511310fae0fa808100f601fc03e80851f323df41f5813110e1220651790f890ff43f4727487583be08da437c2710c4d213e1438b9087c717541f1484384263d72411cf570ac23d8240fc14b02e5201e05480a70c1a10dc3084805828213823e4cf8317f91e7612380ac8ea71d4c27484e513511d4e4d584f317051bb627684f5135908d603f808104691afe101831b1c1608fc05992168d5f0c7c0dc82388d270ca4805902e81cb0a2407282a48c7b0ca4852902e8acf1a642a14557872a2ff2260c5170a75121e34c869f0c5d11ee8ee8102874b2b4c565859715990e261ac8724830b4e3c2c741578cce1f1477f414f8c6a0a8a08cc2551955039e3f587b31bad008e01188f90cba196c47d81190cb2121c07388f709220612073c023023223e424380e901ce13bc49740e78046046447c8487029e11ec07483b5123207544038805129e039407382b10cba196c47d8d89035215dc32d83b91ca6073439386bf07123ae41d2804f02ae362a23dc023023223e424380e9100e20144a780e501ce197432d88fb05e224cc33185470d0a1f943d884c1126a2cf467382a103524bd4274836d08f60052260c925220228c448c44878cba196c47d865911aa239446888c90922121c1da88df0a8e198c3428db10fca0a843d88566829f008c47c865d0cb623ec32c814f090e130407488e511a2232c3338285076a36c446f44c18922197432d88fb0cb223240c2c1851bd50dd634c889f0159061632e865912020ed467388fc829f008c46a802300d101ae1cf8eb880d313d4492403f86ea0e9a011c2ed007e053c0348b35007e01ac0a780230232061475c83c90dda3b420c2c1191d7200fc0a781190cb6196432e8491182a30845468bb7183236248a181a5148601ac31d86a10d3e19040f7812902423a4411c8e1309560d3421785051d5100fe0a78119007e155c231818506820184370878b1d723b44248852f09810d061e883d71d6906160a7855708c604640c2832b87a23ae20c2c423029e155c2318023007e046432d86a10cb21a7c32e80610dc21e2c75c849118422a3460c84c10a4a36248a18469034a290c0609348807f196c018803f0239053e0c2814f065508ee2098d56829f01bc07182e50256008c08c865b0d32384c0a781491bda2e741d884a5075a14fc57d917707c9053e1e3811900de357401880610dc21c7c071812b0476129408c8e1301c60b940958b9d029e279c6f684bb02b205ca195c06f030a0f1c08c8d5d0062018419586dd0dd2384c6c58ec71bca054c1168407040a3b42195c06f01c6061409583c7023200c403086e10e3e0cac6b483411bd9130e2528952868300c41e380610dba23bc064886e8657337c7098d8b02a608ee77190bb1c2508161ee8eb881131ba40444185891e18f4018863d04760ed4172802302da0f1c08c865b0cba018436e86e111de1c843c584c31f7a1a143f287ed0f621ddc0c28ab515722a040778ab3167a379c00781ae830b01bc11d8341094a0ed417283c70c7a0184370878b09863ef410281190d0a1fb43bb87e30eae1f948cf86dd11de1b6c915816d065637240638103030a0d960b3903a830b0a1432d86a10d3e0afc06380ed232206141b282a3219a02c40d281ab048228f231ec06f0aaf04646ae432b8cb2046432d8b1b195e32a46538bd309821154673879d0f160cac01f922b0dc240ec0308d2c868308ec31d8641144108ee32c81190cb619742478bcf1932324c5568d89007a196464c816d00de0f1c6ae806105ca047c36d8b171b9248ac22a832b20750816292806f078e04646ae803100c21b843c58204829f196432e814e840b123c260409f9112210c40f40238d321a7c04f82ed004601bc4888459145a436c29d862506e645ac6194023813e04642ab869906821a4c011863d015a081411d853e8c7b1a6428d84570a75008e32d86430d4218f403e807f002e008c1d28eb91bda39d4754849105f21f22102c693013e145c27c820502321964172882310fe1d4c2ed860123aa226c440887502da213c32d86590cba227435787f90ffa1ec43bb88a7159e2aec61d8ada914f196407489611ffd227632c865d15c203a4666489b913630c4274893a9137123c61889f69103196c34c854324de0e7c75c8e131bda3b1c24881491ada274a43fc63f0d3e40623a9c69904d21d4a43ac6590cba308454c80e913a108163498341013e04642ab86430d421a6434f9057061e0c34102851b015a4d1473342058d42190c82b863b0d321904255853b021220ec0a1820510bf3b5c26d469386821a4c04f86430d420c3c18690570232155c34c869f10be14fc29d8b6108ae4d14313485f8c7e1a6434f8641104602b442b8ea7085610cc0a185c50c5600946b548238d321a7c1348e668d27)) (q (ReplayFast.packedGroup 6 0x1b2630b82628a03126c7b344d9903202b42828251048e3d6c7ac8f5d031e136443e872f0f5614042d78ae71ec5140e208842f084610a42fa8f691eca3d8c1ec83550a06113a305c4310789134612984310c1506c60f381b11eca0f8426841b18d922d7440c80b708621f1c7ad80ad16ba3d647b582491eba186c0f6818f1ec23d5c411804104262c5c6e081b089a33d645ae87c71eb6063c7b586c9016e04a426880711eae208c00e802d1a9e15dc94087270e4206c40f7884296bb2d74364c129009202dc3644b5d9ed63d647b68f6116ba3d9c1e781ed14c52d767b586171649298e7ab88231229025e04b810490030f1c1e983bf06e63d823e3c431016e01fc72344d9903215ec5318f6c88d3092c7ad8077048a3d741298f6d00b202ac20b86190df24ab43d5920b0be217d42d786a71ec63da429184c709b23d4c31c82f9027910967b68619082e15dc0558497076a11a47a8805902ce07347ac824b1eb61fd43d085f10bea16bc3538f631ed210948a541cd82ce016415b84b923d235cc947800f039912e6005800d1af911a61dc87c6884b0ee40f981331eda125c2bb80770146129428b84d91ea23d4c02c816108d23d742128fd11eca16b430c880088d309141238f591ebe063c15b81cd23e21a6a21bc61916b904ce7b680ab0146105c20e841b1eca3da47b183b9076a3d9c21b855920ba04cc28b8468886f0ed48ba851722a610dc5f185eb183a311467f84b91989337620d8d22997f056c0ae82d59ea20b547af4c9981b23f82648c4971fc930ee9bd8520986735946b18413082a3d8c7b4896f12a530961ab87249837125c7aa8f67025614cc2528f69082a057c2894537842643b429b8bf8982b12947b44bdf882a4c825ecc3c71eca02ec5ccd2eb1dd9170e89785c31583105c7b245c3878e14948978f650c32113c56085f089af170437742d78616135c1268e650dbe08441a4842f0a0a35946b182b105a20b5c16a82bb0cae3d442e185870b7e3d8c8188fe51eda01e420d83c700da125c77692eb17321b8c7aa86cd01d6186412f4bcf83be3d5a5e0c30b09ae10bc2828d651ac62f047b181c909b23a8c25191ad0b86461a5e0cbc10616135c21785051aca358c7b38059082601e453c871f061601fc299817706961cc47308b970032009c2ac9028978340c401387309723125c05d842314862e445dcc57b1ed5290e393872b24ea1c848b4810502020adc00180cd0c723d7c03e81ed0a0a3d5c0568f5b048e290c7ae4b919ab62e360f68f569717003c43e4b838f1e1e34600903e817302e40564b5385ee050256dc12115b52d1e04e8413082a105c7b18f691eda02044a98c3300123d7256dc2cb1eb23bb408582b108223d9c6b28d63059e0b1456d8f6507ae4bac7f286db0aee2d1a56dc10b056210446b28d6302423bb416582cf058a3d647f282bb0aee23041ee8f6115b63daa5a4c6db168f48440e54b3d86f644e21bcc37917bd2ce66b28d6325ce38a47ab802d032600d401583791ec12cde20b8f6c966b003c0e34b2583de3d7258fc61b089d2c5e109825e961701dc6764aff9eb62e5c7a94afd83961f7490880011bb92bee05d8ac9903209ca383c4d922e90c1e30b857b103214042088417083a106c7b28f691ec60c1c002818f1eb609348608eed159201840e586e305621b349488346860f0dec7b486170af6176c0e2887d0e5e1ea42d48ac91dda0f8489c913f15223d9c2ac8c1d1d79082e30b857b060601dc03a800d1eb63d4c489887d06160934108872f04161eac2d685f08607016c3ef883f1b22471c0c4818f0f423d5c1088f5b0be20c0c5ca87070b5a0c1c7c44aed8af62bae15993a295cf10a430b857b0a0a3d6c940872f0f5617c42d68ed68de3452c57086f11ebd2b860b581631ed213647a94ac18f421e42378cf6506f6185c40c8d651ac61bc47a9815902c205947aa8f511ed2129426a8953023e04440898019205215641c146f18af6027426c8f6902d23d4406b87311eb64a0439787930f56113c28185f485a73d54061815d04e63d7a159c001001a0aca004c577085e162c7ac8f6b10321bc438080ad1eca02dc77683d906aa3d8c169800886ab01e420993a285a73dac7b280b71dda0f642c58f590aee35946b182d31ebe2b047a88355056e3d8456dc1cb23b24b7a560c3b50aee2b0415881cb1593484436d92ea85a70ed405b842f1aca358c79d852107ca13540bc835506e20b4c0894009885e206437880ad016e3bb42c58f591aca358c0e484a5093e3d44556837123d600247af46f19ed6162c7ac857704aa093c30286011ebe3d6c03b818f25021f7c947874515921bc47b2861b0826097c7b1821303923d5c25281ed155a3bb2564c42f076a148429a8f6508263b5c7b1435586e6162c2c285891aca358c7e8862d0b5a17042dd87d904aa0d541a38345052a195c26a8e249583045469b80d906e12ab69b18f5095330d347af4a8195023d54394811f01ae3d4c0b18f5f06b2339492f4a8182b2057c7a98f6914df12945ce47c7882e0ef41df8497094a15dc7b48f670d4e05ac2fa87670f2a1f1a14fc8190c2a185c7b2829f1eb9290e0c68213035e2fe4502ca05213928f66128a2f9bfa3f0425f892e8d5f175c13886ae91b3235427288d8944339dc5f64a1f97aa0ca45c249e395fe2eb41928b4893a3) (q (ReplayFast.packedGroup 6 0x2b418b8f5501d608c47b68d8d1eba186420b81791ebe1ebc7ac80d71ea601d41d18302862f0b647b182311eda007c01383a3062e107420b857110463da47b28f5d0b5a129446085c31ca90e8e1188f6d0f5e2ee47ac431781ae3d4c0ac87af1eb208c47b68bb90f5e3d6402d80d71ea601d4107883f0f4229e490382d91ec608c47b681791ebe031401387dd05620d2417b813d098e10042d685f1053e3daa16cc2311eda106c0bc8f5f0f5e3d6402d80d71ea601d406c80c505b2043415483491ed20bdc0b292031a810b661188f6d08360f9c10781791ebe1ebc7ac80d71ea6036c0628027078a15dc1d186ef1ed108c60bc8f5f01ae036c06c80271aca358c1fb82310cae228c08683168463083c2ad860f0c26358c6b280d701b2036c0bc8f5f07ee12a47b1801f1ea6031416c823106920d1c17b834b04d63d741318743241635047b484a709ad156e6b18d6501b2036c1b844a98b7a1704118865687ef083c0bc8f5f01b603646b28d6306e240e21d1c05b00ea05943ee8a790562481c1a482f71a810c5e2ac860a84630b6418b420f8f5e3d641078f5b031e104406b8f5300ea10bc2188f691eda05945dc87de841f05e47af820f05922a02107c42901ae3d4c03a84110f5e3d6402d8a79240e10c406280251ec608c410782f71a820e8a118cf63082201d402d86f9088a47a490f85ad140208c426983a3885e3da2118c411004e00641fb836b1ec20e8c1e383df173105e60bc843102f2036c06c8d651ac60dc40138179085605e406b8f530f5e3d6401380d901b6156c1189207064603140128d651ac63da42e68f631a820be47ad87b90b7e195c254860a8b9b3d4c700805b0b5a17047398f5a8ab735946b1842b1ed210647b185158c16156c474442b894a182a118c17901ae3d4c0b187af1eb2016c03a80db01b2009c00f8d651ac61b8453c8411015a10ac7b4823108263d8c252837112a508c601380d901b605e437080d71ea6058c03a87af1eb2016c53c801f082202b46b28d63046110ae6b28d63082a08c61b88bd91a9d05e67b680d71ea6058c3d78f5900b601d40bc820714f21e54118849701ae3d4c2528f690a2a131c2698311a2963d8a118c0d71ea601d40b187af1eb2016c103883f0f4208c47b48bb90d4e3bac2d687368463009c118420781b2035c20e841b1ed23d8c154895282f33db43d78f5900b6035c013801f0aee20ec32386770cf2044c39b81790822107420b8f691eca148489788c082f316b42bb8f6d1ea6058c1918075004e0064012883f14f21e84903871f0bee1a9c7b48179085644542e686a30ba60c44103417982c6031400f80ad0a461484263852502f204f47aa832902ed1cde06b8f5302c60c8c3d78f5900b603640128736907715dc7b680d71ea6058c19187af1eb2016c06d80d9004a35946b186570ab21cde3dc8f5b031e0be439b81fd0b5e3d8c5858823804e10441fe473780ea031439b9275240e4ab409e841b098e45d47b147b9841e358410447af8596036c06c80251aca358c0ed87ab8b0e163432b477f804e0094032858b0b7a0a64741860a8e8f007c05d883a8b773da46a08f6289af135c24285228ab710b42de87ae8a0705ac54082c91ebd06762bd887d0e5e1e4c3d585028043156c2ed8029004a35946b180211ea2045469b83bb0cee0ed40ce904c804315dc01081cf1eb100862dd818900421d1c03b80791eb63d8c121819508523d5c05c8eed10fa484436d92e68e8f105c0c487de8b7700840b4815b02ce3da47aa8f5f085e39422b8c41708363d949ac8f6289ab03140a086388987105c8f44451878e14cc0238f69082a0b4e58f8f6a808f0dec21483c70a6610d47b583e5163e105c7b68ed719d2452c16985ad0b8216ec27d84d51eae3d6c023860b0c0a01b40564047808e186c6b28d63094631b483d81970cae019414981c31eb208440c78a34889310d47b1893b08261122169c16d086a096440c845105a615c2228cf6b103206941e383df1ec2208c2288f5f00da09ca228c61b0a6610d41a692dd0e8a1d1c3a587b90e3e1e4c2d28dbd08a215dc7a884c3127515c60b6843504b23bb4061827315321c3a1bfc4310492206405c41eb84924a7a033cf6b00ce0dec7b183731ec20da41bf8f651276104c7b283cb03623d547b38533181211243c7877f1c223d5c0f58f5d0c36303c35a854286ff019c00e80bb00e20dfc0908f5086ff019c1b98f611ece0f3c21780bb003a01c41bf81b11eaa07b40f782ed05e6208c2b88f5d177e30f460c834d1ebe12c457d8f6d03623d540ad81e703da3d647ab8a431b95019e21781b11eaa40c41de8497094a3d9c7a880671eb2162c7b68f6b10322e447b280bb21c52e4620b815b00b214cc30a83d51706113a033c06717223d940d88f55206215dc21783bd092e12947a8815b19be3d7c58587ef1eb62f047a9406797223d940d88f55085e0ef42528f5102b6127c24b90310aee35946b1841708263db47b183710102337c7af827304aa025c158834900ce0a6a66fc2b7012d2e460d88f55085e0ef42528f5102b6125c818857701762e447b68afb1ebe206415b80ad020a093c3858f5b23c638b25c8c1b11eaa3d440ad8b90998b0f5c7b34c45a3ba4baa60ec5590b82163a573c3d915cd2d761ed8f6695cf1054862484383ce3bb23e3c1e31eb9) (ReplayFast.packedGroup 6 0x3d9c1e38f6b25d6186c37287930a5e113a19ec02701720f1403181071dda0efc1e384971ea20314188cc450201041e01380b9078a3d9c1df83c7092e018c7a880c5003e06c41ef8f551ed63d840ad8533172204047b6870d06fe1e4c7ae84510891040e01380b9077e0f1c1e2849700c63d44062810119a245a400090b28173018c7a880c5082210bc2148f691ec605a403c8cd100c63d4421785011ed1025e0318f51018a025c208842f08523da47b1816900f214046b9409780c63d4401380b9077a0efc24b8577020e3d940818eed03621d1c7aa815b03a6025c7ac4103804e02e41de8f67020645a4370864d1ed5041e05c81071ed2019c776802701720ef47b3810322d20f5c37092ea820f009c05c83bf0aee0ef4240849700c63d440628d651ac605a420a8d7300ea12e47a98f5901ba1eaa05cc3c7020e45a437080b917310bee1ee8f6b04634b7c7b040e180c600946b28d63082e10547b68f6900ca1dfc14c87070702038205cc1070e1a1e4c1e3801f03620f841ef8f551eca3d847b38533089211447ae80b906fe2cda083c3c700c63d440138d651ac60bec7af8311013a05a40ad81611ed23d547a980dd01be041c7ac8103078a0cf41b880eb0461040e0318f51018a125c081433d81723d740138d651ac60f142bb837103963db439786190f2630ea188c0631ea2031407f42fb80c63d44062816701fd034e15987dc8173018c7a88059018a009c05c8245048e090c7ac8f5f1eb6059c03b80d323d102e60318f51018a007c0568967017202f47b28eed1eaa056c07f908722d200043708cc500c1041e0318f51018a009c6b28d6302d2056c0b08f691eaa3d4c0d8854b01ba3bb43d583c5077e125c1e3847b25d500260048f5d020e07860f18f58820f018c7a8816700ee016415b8107082210bc2188a791ed23db43b58d3a820f018c7a882b7031e00247ae816700ee0164062802701a61cd43b491e903fa0cf42f58f6d06fe03668f58eec8013018c7a8816700ee0164062802701b23d8c0048f59056e041c069876923d20ce4379841308320d2c7aa8f650af23da2083c411085e10c43fa8f6903c23db2004c0091ea6037c06e80631ea2059c02c80251aca358c3d5810701561044217843103b61fd47b48f6d056207862bf8d3a820f358c6b280091ea6037406f87ab01b23d8c03b8027004a0f141df82fb092e0f1c20d81071eda0ac403240d980123d4c06f80dd00ee009c0128d651ac610a406c8f590f560f141df82fb092e0f1c08382b100ca3db40ef841d1ed63d5c7b486170e0e16b421c410780c63d440b380c51a521c14385916924ea15fc370833d0de63d540d88eed020e4c540fe41078b5a17ac52e8f6c81b310a40048f5300c63d440b3807700b20314013818f056e034c39a876923d207f419e85ad0e0e1ccc7b4872b0a1645a469440d398024a3c0838b291c5900260318f5102ce0c8c0f980c5025a036409e84c7060607840048f6322ea16b43ec4009818a018c7a8816701b204f403b84c7060607847ac82b7070e3da40c7802700120f1424b8d730d360fb406940098aee33747168f6d0e5600243b586f31ea90c0e21784291ed2134c7b141e180ee018c7a8816700b204b40f08a7922d21fd43d08027004a081c7b682fb0aee452c7b58f630c2e16bc2f842fb80c63d440b3805923d2487c01383bf078e079c0ef8eed06fa3d5a103c2530b1605e20f0c063004e009420881e100ca162c14c902d078907867b6841b062103660318f5102ce07cc03b8059004e1c4c903921f180229e406c8f5903c2094c7b684171eca081c8a2913f1ec20aa677692df1ed5081e1298f6d082e3d942088027026644e41de8eed078e4baa0f0c41100c63d440628027003e009405681790b163db420b8f6501d62f643a38f55077a37bc776417983b60f1415884970d35036617d871281af0adc0e34063818a009c6b28d6301ae036406d8f5300ea05e418180631eda095412782531ebe3d6c7ac82f900b607842158f690a2a3d8c6a0841924050786031855b1ed9018e0bc80631eba090c1228f5b1eb2078439382070aee4a02103c17900c63d741228f5901ae3d4c1238f5f04863d6c17c80d9062a02ac01383c505523da47b586a70af62eb20f0c0d71ea605e40318f5d048e3d7c1218f5b05f209147ac818f060602ac062802724ea482c0fe813d0b5a16bc26384011ec5018e0318f5903c23bb402b80d71ea605e418180ab00ea009c0e98207077e47a41d1c3c70fe1078606b8f5302f2018c7ac82511ebe092c7ad82f91ebe06c47aa834d10ca07847ab40638606035c7a9807500c63da420e83a31dda2ee46c88b8c87470c0c089831796ba3daa089caed1ed5018e0138019004a0c5c20b841b040e3d947b18577094a23040318b3d078e3d847768f6b0c2e4b7c53186db0dc6484436687970396097c2d282b10422157c08982eb03850c5e02d830302f2035c7a98075107e1b3418b8f5f07463bb40d88f5525ba185c7b543a38606035c7a9807502f202ac01384a5078a0ef42bb83c727450c5e05580a3041d0c0e0bc80ab0146035c7a9801f013a05940b18f691ebe0b6613982319eda083e26c8f6a82f3035c7a98027003e1ebc7ac820f015a08c47b682d91ec60c5c7aa80bf1b1a3d740bc81651ed212941de83c70de23daa0bcc01f041e)))) (q (q (ReplayFast.packedGroup 6 0x3d542998f66810f3d7430d843108523db47b182b50326066c7ab80871eb50ad62148f63085e3da42188f6d0012076c15a884304170f6410542b582d205ac16a420b80ae01e42088437218a0ad40168373033105e60f18f6707ae10bc02b8d651ac63d7418483c5094a25bc7a892eb0db6487c915831702f23d4c03e820b01590c5e128824b04a63d7c7ad8f6d02ce01dc261430986e63d8401a837b1ec63d9c1eb8715060f186c7b542db85ee1bca14fccbf05623d7400482c71ebe0b6c14f82cb059a0b0c7a88b3909aa068a16dcf5f1eb601f47a98f3f05f20b94401429f997e0ac400482f7052a1bcc3b4857f243e493459c82db1ea1082e14f8f5d03be3d5c37186cd0db648bc00483071ebe0c247a882cb07de082c0ae8f5486131b6c91783071ebe077c7ab86e30d9a48ac0528d651ac6059c10582b1059a0b0c64881048417028c10581db224230cc7ad80eb1c6e3d52183c0a303be3d5c16381db2242062429b8f5a853f0df45e7429b9ea2059c556425f8aa615ca10ec7311ea5082e02b91210c123d6c7ab8077244d064685f8f5b0dc61b3436d878300ae2064056938f04a609447ae8f6d1ebe185c20d87bb0d920cbc28f40e19ed60f747b08eed00ae00247ac80e11ec606447b692df0db6484410e8f5f04163d545b08f5b0e660ac415b87291ea1082e02b800902ba082c5568f69094a142210ec8190846095465580ad225e3d5422e820b1ed214741da8e548417057c3cf419181c23d8c7ac8eed07ba3d8440c83c7084610d420d8191015a03ac0898f5502ba057c0ad81591ebe3da47a88f53059229ba0c8cf6b1eb215ec20d8eed014613647af92df02261b6c0b392111ea2072c1588a8081c33d6477683dd1ec200d47b583c707ce03847b6857b041606447ae82431eb64a0490883fe83233dac7ac857b1dda096496f861703e21b6c37181a524221e0c366928110fa072c364825f1eb60644126821d1ebe1cec196876f0b6e17ba105c3dd1ec200d47b58819078e108c21a80ad12ce03ac7ae8ed700c23d5430b85ad0db61b8c3c186cd060e4b747af40e186f63dac40c83dd1ec23bb421192df0db6484407080ad08ba3b5c2e08f5b250215dc30740e19dda3dac1ee8f6125be1b6c908921f04aa093c7af8f5b00ee4a043998577056e3d442158f690eda037e77683dd1ec200d41e380610dc21c7c36d9211013a20647b38009083a3db406e8f5d01be077c7ac80e104aa093c7af8f5b155a1ccc158872903d73d54295834d02ed038640c841d1eda03747ae84191ec60f747b08035078e0184370871f0db602747b38cab1eaa3b5c29585ad0b8205dc7ad834b069a2d347af40df81ba108c0f882530b1602b422e860e81bb03040f540b9a6c63d6204bc8191eaa3bb404b8411015a02e47ac80dd10ae162c30740dd9eaa3bb404b80fd082235946b185210b1625bc0ed860f1ece04ac22e82e7147902e604b809d0f7e37841588f5f0e4a0d241a5835b05ee02e431c8f5301ba149442b81770a3a1c7c2bb907e81bb02742088521253a125c2638e090f8502e620880ad1aca358c18480b90a42127c25183710cae338c2dc8d488173215c28e854b06e1025e12982551eb237847af40638b82441a004c0631ea201646b28d63012e02e42bb800901c23d642c58f6d1ed603747a9807502c220fc36687a101be3d7c0f18f5d0c2e1b24081c32d0be9037e0318f5100b200246b18d65017203847ac80dd1ea6058403a883f0f424ab49058f6b0b163db40e9858d0b0e15dc04b82b1018a009c00c801f004a0a7c1a482f705363a143d58485027a17c418185ad22ea148c2dd40dd81ba037c3d540e1862e3bb405c8577012e0ac40318f51056e040c7af815b02c23d547a98359172e3d6c94092110db60382081c0631ea2025c15b8f5f017215dc00481030562082c7ae8357068d082e0318f51062e3bb400480b90aee0314013820b086241fc8b48101092e0ef41e38aea841700240318f51012e0adc7af8f6d04163daa081c24d02050c5e04b80631ea20c5c08380b90012018c7a881b11eaa056c2bb8d651ac607bc0f68f5d1eae3dac6c8820b00ea3db47a985890b0a4622081cb0b1eb500260048eed012e018c7a88103062f3d7c15b810783ce3d62081c0091dda104405c8027003e040c056850504aa04cc7b691391581040e03680bb00ce3d9420a8f6880130024070c31725d5002602e809d0822025c15880631ea2031436d922b2422040424b80091eca104c20b8b471ec63db40708f59056e041c7af8c25018500260138411018a02740318f510db648ac0808497077a025c7b38f6b09363da40818f5d0012116c29040098dc61b3436d9211082202e404b801f015a041c7ac858b04a242fc7b68f5f1eb61b241928008820f02e42bb809700c63d4415b92811ebe14147ad410380c63d4400f833c8173018c7a880c5004e02e41e283bf092e041c7b283e11dda040c04e810123ba0bea081c02701720efc0838f6507c23bb41ee8f61006a018c1e383c5092e3d4406281031ed205a4080916921650cf63c480c11ebe4e3c15b8f588207009c05c83bf020e3d941f08eed1ed6018c7a8801f0206056c0b38f551ebe03ac13984d91ed9041e01380b9077e018c7a8801f020e0cf404e815b02ce3d547af8e5106fe3d721c0c0350e2a18b47b1437f9dda) (ReplayFast.packedGroup 6 0x10bc0838f68802304f40088f5102ce3d7c043818e802300440898f65010e019c7ac80471dda002408a82b101361b6c9088733038e072c7ad80050aee01fc4a985e5015a3d8c7b0824f00423db204dc01102263d940238eed03224bac7b083c725d9004604d8f5f027a021c0088f51031f05840b48f531ed201f416c401182263d940438011008e3bb42528f671ed20f5c29487f10f1e0b4a04dc13d02ce05ac04d413d82263d94043801100ce3d640238eed0012063c7ad807f027a3d8401a83cd0322431415986db0dc601e4006857724221e943668f6312a6071c21482b10a0a02b47af824f056e3db47a88ba1021e1ca41968c1a827b063c7ad807f02263d94043801100ce3d640238eed00ae0dcc09e91e900f23d8c2148505015a3d7c1278f6d033a15dc21282b3078e07220cec0671eb22ee4447413d831e3d6c03f81131eca00440e6813d077e141405683bd1ebe093c212413d839a4a3c2148f6300f204f41e08577033904f60238eed00ae004404380671eb210a47b18079255a482c2178f690f3e1d040898f6508623db430c8263069602ac0c78f5b092e075c7af83470d820ac417b830b038e3d4c00783030279075e0238eed00ae021c2148f6300f21be43d1842f1ed2044c7b284311eda1a9c3b38f66831f044c7b280870022019c7ac80471dda015c03b818f16161fd48f4857725921e8490f81911ec20dcc0e68a871a9e0efc7b18f6d015616bc30c883703fa17cc1a5832906ba3d7a0e6c04707463bb20c8c035079a0182089c08700ce3d640238eed00ae108c0898f6b103202b41278f5b00ee06448f48b0b243e15dc96f91451ec106460898423103202b412a81908363056c7aa411382263daa0cec08700ce3d640238eed00ae1f7c00292188227044c7b180791eda108c043801100ce3d640238eed00ae185c2bd84d91ebe064440487bb0fba0cb43a086c883233d7c211816702d605747a88f691eaa1294099c5350a41044e7b6808700ce3d640238eed02663d7c0898953150e0f1c7b5829b15da12940b58f688227019c923801104b23db409982571ebe021c7ac80471dda00242bb8191078e0ed414d8115022619e45708c1d22e906460338f6d02663d7c0438f59008e3bb40e48497039a3d442528f671ed205ac7b583db15d904ce211820f010f019c7ac80471dda1044043829b1ebe14147ad81911eca06740998f6d228a3d8401a8e290db63dac908857b250106460c88f6900ce3d640238eed010e0a6c7af841708263db47b1808104e504ce0ce8f6d08363d8c923841100ce3d640238eed010e0a6c7af85051eb615dc09992810392484436d82fa833b06447b480671eb2011c776808705362b247af419180ce3d640238eed010e0a6c7af8415083a10647b28f6d1ec609549234087808e3bb40338f59001235946b18087021e044415884a1094a3d9c7b48415083a10647b28f6d1ec63dac40c837b248e0f6c1278f5b0e66484436d806125be00b47b08fbb1c364512043c09d008e3bb4008800915b604542528f671ed2105420e8f651eda3dac40c83db088e1fc47af871d023e07aa033c067010e094c7b68011033a3d941288f5f04963d6c0238eed1ed60f640d881d31eae2a1c0c84067810e094c7b68011033a3d9430c841704963d6c03b82511ebe029c0238eed00120f1c0d88f5703263dac0338f6902f215dc1da81d9022a3d440b3846880cf011c7768057001205ac57387b7005a1e3403341b180ee015c0198213031a018436d86e3245e1b345d48bf9162e097419385e10f6d0676043824b1eb6094c7b68011008e3bb47b5861703be3d5c21c8b170b5a16bc3a28f63243e108411841918326011c77680870156029c0048f6303224b7c7b0805503330dcc0154087810e3d9405dc423103202b2043c01104b23dac40c80ad010e011c7768f6b002200242c5842f08520eec7b68f691ec607540e781150176082a083c503017705a47a840119eba00447b54021886a0f3449d871506d601842ee86db0ef20fca008c1e1004220642bd80111ed9008605d8f6d008e3bb40108f59020e4d147ad928124221b6c975804716ba3bb2010c19d01763db440c938f0822091440c800912ce10bc1db8f651ed206c4016819903ae00820d8c0471dda091440c89671eca0f6430a80610dca1e4c22785291ecd06760f080bb1eda041c9a28f5b2502484436d80471dda20040238b98820f20640238eed0156259c21784291eca3da47b1861507b20d540ce816502d6063c7a98f5f1eb60c2c2b4818b1ead02ee40c80118492004204dcc151ea1019e015837306f63d847b183cb0895011e59281ed00ce3db440c80471eca02ec21180ad1eae041c7b5861703623d542bd818b10fa244c94782130e8a3d6c96e824d1ebd019e40c80471eca02ec21180ad04b206c47aa800904a6093c12a8f591eb63d7c1a681ed1eae1e14432828d05620adc4b68f5080b70b6c0a04047820e3dac30d81b11eaa00240238f5100b61d2c3c98f6707aa1f347b484a50242044202dc1b11eaa002496e8f5f02424a5a023c2b51ece026c0d88f5502b6016c7b5861b10320f545ef8f6900ce01b41ef82d5082e104c7b68f6304e6011c7af90e90f210b5602d8e04813706c47aa815b00b63dac03c809b001a3d8c1bd84291ece0f5458f878f17064a3c38142b58362)) (q (ReplayFast.packedGroup 6 0x7d47da40df81aa11fa06cc5cb085a3512004c0090b3203642d0859b1a0903662cc8d0f0abe166480840d38ba6080c18d823e81871a3459540b99dfe463c75f409d8d6e175c13a862e813717f42fd40998aa20e7204bc4f1180d021e0438951126e12b44a24087a27a12ec72e40678dce1b6c3a085070f79016e2ed90b6808f0afc24d9194805b174c8a482390bb622ba010c5d30406172a008c5d9037a36ba006c2b703c9002e1248623050100261fa843b18723122001c6070c1e10b42e54001804200440238eed000200b400180eb082e002c7b68f5905360e247af40038002011c02d8011018600247b18f5500423d4477680671eb2000c36d922b242203840e48a87092e15dc5c587c2801300847a880470836106400440039eaa019c7ac80211ea2011c776805b0022030c714800d05f6000c7b091451c2e15dc24b907f22d21f0a033cbcf008e3bb402d8f5d005a004405192e70db61b8c91786cd010e3d6c71b80671ebd021e37186cd00b63d74016801122623db47b586170d924b741a58ce51ebd016e0168001013a00847a880110146011c77680c10ae23d947b6800b1eb230949b18f5e805b0004158802d1eb202740108f51008e0362016c2b1013a00847a88011008e3bb40ef8f5700163d9407580c11eaa4b9c07f924d053e1b6c31c86cd2456041424b8f6b005a3db42c580970e22037c7b4402d8022002c7b280c11eba03ac7aa8617083a4b747b482d71ebd002e0238eed082a105c7b48f6d0b1605e2004cf6d012e3da2002c28f21b900060108f51005a06c4016800b00023d6400282d1002203ac0108f5102d23da40b08f53008e3bb46b28d6302f2152c3d54005802200b404d86db245e00847a881611ea6002c0008f59000a016c7ae80a3008e3bb400487311eb62f3c033c18d0a6d00b600580011eb200140238eed00ae486401680350066019c7b04005801201dc03a821d1eb5000600580211ea2004405180471dda00240028f570316000436d922f2422071c15880871eba14dc7ad809906b23d543eb8075043902660238eed000a3d5c0c580110146002c00086db2422071c158922f010e3d7429b8f5b00423d4404c8b97211605847a94005801600847a880b90696000437083590e3e3d540ad817109de05da000c0471dda38a404d8001000902e60438f5d00160264002809b0db6484400880211ea2056c7aa80eb02d23da40b08f53014a02840238eed001235946b1854b0172034c7b083070701034e02a8373005606240cb887d09461f4a05cc01100423d440ad8f5501d6011c6628eec813700440108f5102b63d5404d80ea800b00847a88011014a011c77680570f6e47a490c8c370db64a3c002849725d621f41e38577078502660108f51008e3bb403b807501323d6c7a98df123d5021e00580211ea200440238eed017a3d540ad91eb05620d5c02d807700ea2bfa02dc0211ea2004405e8f5502b603047b280471dda015c3db86db010d002e0108f51008e3bb47af816701721f1c00880471dda015c0108f511ebe059c00591e9251e30043db86db014a00347b0805b1eb20adc3ee80d70aee003c69484970bc9016e0108f511ebe059c0238eed00ae002c3db86db001a3d8402d802d0066019e7ab819300220284004819880b700847a88f5f02ce011c776805700164862006c0470551002e7af80211ea20004006800b1eae016c36d921101ae077c7ac405b808e38a4776400b80423d7c0238eed00160a6c7ac400b80223d7c02d80671eaa03ac03b8f5b224215dc0238eed001600847a8816725ce03fc36d86e30f061b342c58f6d1ed6185c0818ba080cf011c77680751ea601e47b1800b00423d440b38009069a4b9c36d86e102821bf43b2922b0e3e0bdc7b487c302ee13fc19d405b9ebe019c7ac80d300b63d8400480771eb6066c03c8f6321a23d5c00582b100423d440b380471dda03fe07f91dd25cd016e069800b00020ac40108f5102ce00440238eed00b63d740608f65079a068c030405b81a601d47a9800b056200847a881670022002408380eb1eaa03fc385857f00b5041e15880211ea2041c91580fe820f011c77686db0321034e15880211ea2059c0238eed00ae1edc8f486db1802041c06981911ec1041e0108f510022011c776805700123d9407580c11eaa3d7439685b116a63d4a069c0211ea2059c0238eed002202840048d651ac60b0c16680d31eae00cc66290c481a7064c1bc406780423d447af8167008e4d8c776402181a63d6401082b100ce011c776826103d23d5a069c2cb0043019c0f08009021e034c3d2801100ce02f47aa80c11eca008424b80a3008e3bb42528f671ed2057c3b382ed03d20d1c3878f571ebe0cb413040d38db6004403380c11eca026e0238eed010f3d9c1eb92ea80cf3d9c0238eed00ce0f6c7b54067804212947b48f67008e3bb47ae87f10e3a1e3c0338f65082a14a41694067804212947b48f671eba004405f8f5502be14ac0bb834b069a3d7c1648ce48043002408a811115b60ac400880a5008e3bb46b28d63004203ac7aa82cb05920b3c1628f591ebe3f940ae857715f900867b38009022a044456d82b1002202940238eed1aca358c1eb80211eba02f47aa81e305920b3c1628f591ebe3f940ae857701a500860238435001204440088259023e030a008c13d0022) (q (ReplayFast.packedGroup 6 0x411482331fbe06347eb403781220584066805900ea020c0938fd3006e05ca041cef707f608cc3b08f471e6643247a1403780ea04b444083fb04661d847f78fd721923faa017c0670a4a125c10880830296056416c852d0e3a00dc0178c0104c60246048811b024e3c5a048cfbf02423c12041c535092e1494041812d0162098c806812102363cbc44080908163020c096870501621ba409381ef03da220484a8277211102f61998992816330048b4871d0dc20b640a88f2e80cf0504252831b026e475418f80f506aa125c18e869d0d46019c1a18499068a1b04158817f04aa150c44083fb0b9202c410383c1026205244a49091214616bc84f40b19fa63f347df8ffb1fde01d40ac80cd083635ca033c31b026e05048ea851b063e03d41db8355092e0c7435086970d3a1a8c108812f0a86060405b80b1017a22ec17c8fcd1f7e3f8c7fa8f050002051c0178fdb056e1a6c915806685f3081c194835d09d22a0a103c35b11e5051e35086971f9a3efc7fa8f050002058c02c802f028e3fbc17c8e1f0f7a3fec3758c0112de0dec10342f9881e35147f54147880e0e22097c31b026e475418f80f5092e1a8c8a0888100f60fec1148233045e1d8405a80ad025e094c2e482f91f9a3f9c7df8ffb1fae3fbc7ef8059031a051a17cc3c10292426484f909121460be42d7890c8783412480290791e224212097c3c1001a4124802907320ca04bc82c400d80ea0524064900d2132427c844909b211a01641b5803d00190f067e98fcd1fce040e7eb8fdf02063f8a1dfc58b077e116430743b786aa04dc274894a8713104c3f0437d89d22b121aac13711b10d266e78ee083ff05b483041fd89d232920bccf4913d1050635086970d3a1a8c6e781810a7d04de18e831b071205e409b869d20be153c28b843f08fa1a8c255853b1b9e14fc8ae81411dae19dc8a390cb003207fc8259217046e15b40d281fd17ae13cc4e241fd83fa26fc78c89bc83fb13cc77741cd93ee13c44f2419189e62af20c7c93711ca03a448041378d3a0c6c0bc905f0a9e04b428b843f063a0e2423e9071063e1a8435184ab17e614ec6e7853f22ba3b5c32f8677086a451c865816d02820dec54381ff2096006422c85c7242e15b42ed8237034a04dc1e090230d2607f40e68bab0b222e8a09bc137031e1a4c0fe8b55039a13d41a4418f831e3c6456b8bad13c6067a0c7c30915a2067c5d24137826e27dc4f28a1719ea287209bc69303fa26bc2cb813682f30e2418e831b063e05e4507819109de31dc27589a9031e26da0c8c4ef131a064425d898682f30c7c550831b07e60edc33d831d071219dc507817909e628344dd8a0913321ffc1be8a0b06aa123c3624179876e19ec18e8389063619dc5078647098e125c5e98caf19522c6c44f817909f203ec89b812d194e164c3ed43b7941e0edc1ea831d1ee10f561ea831f15450f5618d83d509de0fba1eac47d07aa137427c83f71b1e0ca414383f5064e1fe43fe919f0eee0a941a8848f029227aa1fbc31b07e71bb45bb43d5825a0f5427c83b7141e0c7418d831f07e613bc27984f508020fdc5e94401863e2ac21fbc3f516ed0fce1f98989135a26ec1facd8f17e20c1a1f9c4ed136a13ac4c383ef89da063c4d343d58636153c1e1c47d09550f0651284f319990ede1c48c76832326340c8898e87470c9417f419189de25fc0c88980873b0ca419289a287130c6c779867506b311f482f851706b10e1e817889d06a10e062798f0886ff13cc499428d883a0a320bcccb102f22c6a1bec66d06660fa434384f90fca03ec5f4909686bb03a4487435b919a03a44844179864a0a2c0bc8e4e86b3153c2554355865a19b434e86a30e9a467c89387730d560d3c2ed82590c4d0d26194832d20b50d1e8588d8e867b0524817433b837a3f12193c32907d10c5e65c830b89e6285a184c9ab13a10c1e194909c86070bfc17e826323e24a0217dc6670cc22c9a16dcfb322fd0b660ac881e83c319a40f0407780ee444a16bc3d906f90b562c584d08017030400542d3a2de2b1a168c42d1cb10aa633f82a8859f174427d42cd8b9e2fda039c07321c9024e34684310d1e45d487b8092858702fc40c8446856b105c80342b38bfe41f2154c6610cdd0a7e0e58920853712ec49e428d8f3240ea13ac5c50b9610c4723426382c243c2022c12700890986600928f166a11e212fc24f0b8221e212bc373244909362ed8d74848b1174118c5e507c905160a28684843b305c7bf420f955e2a9a105cdcf08ca14ea0fec69314f626c45c48af101d23a6a0faccef026228920f5c1eb1a3617a469041eb8bbe178c68b41e59a3e349c2ee8d2483c315342f4858283b7090411b831b220d07662e585c503af093c30741cd8f9e18720e5c1cb096e32520e5c9190962246a0e3d1650c5d06c617282df01e9068e0e29178833b09440ed41998bc63e9a0cbc5d104bd04de33181370c39053e0d587b1233e053c2b241938a8a18c442e85c683230ca48cd83e90fda149c0c8418f865219840c786ad07d21ff429881918eee40ba0bccad90ff21ff48cf8be90eee05e4362418f89f2149c07d812d0c7905e68178b5b20a505c62cf859d189904f66388c1f0722316a089c2bb0779043e00d802501e5041e46f893301d223f2082c5df1fe1040e1a682f910c903ae064835e81c3) (ReplayFast.packedGroup 6 0x84424b806700ba007c0a0831f02ba168c2cb859d152a0044549415d8422125c033805d003e05040ae8667064a0a2c34e831f02c216840b181651b1e13e429f816d205e203c3b9877517d21d6c18182bc82cb2b440088ad682c70a2c3fc87fb17d21d6c15e8303057d0586108849700ce017400f8141026e0c7c545415d863e1a7435185930b362a5c54981bd04e23f1431381b71c7e0ea40a8c76103b50506333832505162144152874f0e9a467c3ab8d150ee63a2417f834f1ace033408083030e16017e2cb926a80bb019c18f8091063604dc00386b300ba017c0a884f9028205741a389a109d22cc20aec14102c203a40ae8b2302920fd20a8c69d0a7e05b40a8814102ba0586247899682bb03a458c81310c7905464278140828f0a2c8cf8be9054a0bfc09880f8828329b4274897c825f01ec11b412d8262328c0748ac282070d4456e887a81f332940748ac4817b0ca442783510ee2449c8d380b081230b9409b809111ce13cc0fe4091863e04dc033801f05ce02440c7814109f20ca48d387fd0eee40bc0aa88d88123007c033831f063a0b9c34e809109f20d22048c091017723dc27988c881632b0c274898c81230d1c041c93709e6239203bc37d131d01ce013801d01f1019e18e8137178901665dd85a117b900be0db8fd4800f001c1728066803f04dc18d8752800f019c003831b026e0c7c18e82110d661a741a1854302da14ec27c91d5003e01644d28ae314e6455c5b482850cce00bc1f4405980b2017657484e91321016643f8a7d176a26cc14281350cce01748d2401f82da007c02c8325026a41cc85681f480b3007c02c805f966613a44d1405d81d2227202cc32706522684598813120e5007e00f8b051606264c535866107d20a1c017d1a501d22be200fc12516b20ccc5a588eb1fcd003601b8860800f019c172831b026e019c8ea8007001a08bc7c2822b209e00e4292831d04220d0c839801f2092057429688810236049c0f19074803f001c033831b026e4754006822120e608bc0398497063a15e4092811f21023f34802870906ca01648a58c01003e41e2006c06705ca019c18d813723aa001c8368525092e0c741a19073001a40d42bc8125023e42043848fcd200a452c81d805920f2300403c801f883247a2006c497042200348248125023e04a47e690051e5238348ee8364801b0574017400780ce1a74006853f023e001c34e800d1b9e149409b84972296007c13280ba803f43ec87980912055001e033869d001a14fc6e7812d0a4a04dc24b831b063a017403b801f0846452c88b903d0a0a059413190df0e161c348f187a306860ac41a2825104aa431c003805f223638b42f4851280ef042c1a1401f892e108c28280b1003e410c0b2841901061e5403b80bc803f125c211850501621a8c8ae83e70b9604dc18f821102c2098c382870d22d249d43d18083003e040c03b81291e99040e20d83ed223e07ec08c81311059007e13187052416058406681390fde106c88f8119002e007c44b884501f203a47fc40b1a1ce4094048c165025d0176033869d001a14fc2928137092e0c74108805d07f608a4119809102c6047c05881470206439c0979024828f42e4809812f89a610643cc82628207125c0c687d50e6a487c60092e704c602f60948f168163437c85a903d031a23441314091a216440c86b816509a6106428787a70f2a300403b82631e82458c819405d80ce1a74006853f0a4a04dc24b805d2216059408f903304c6452c38691030f46020e26984190a1d01d60d981bb005501760b180670d3a003429f8dcf0a4a04dc24b811f0252108c03a808300ba452c81e8f470992431a041d0431e9a1324867407584b242fc43a405d80ea134c20c8ff70fde015c78b402f84ba43d40bb400d805e14d403a8067026e0c7c0068057010601747c68fd307f608a411988cb0ec2427c8489089018a426c0c680331a664b9a02ec52500ce14d4017800d0106125c0ac809100ba3ddc131870b180245a48f1871d0dc205dc0588f9f04564b9c7c840b186360c74973834d1f223e8c11281df06863e6c2d58f9680bb14d4033800d00ba00bc2928083012204ac02b8137092e0c7c18d831d04220fec1148233045e232c3b080c5017a02c4685805700ea40cc88190d7215e43fc131836b031a00cc35e40bd80ea434c85590f321de40ac0c688f904c502c60ac834d02ee43b438e90131802098a048c31b063a042c08d834300023f9c1148233045e040a041c05d01c612940954037873a02f44e3400d805e14d40338525092e00dc041800d22d2098c04840838a4a019c29a802f006e032403a8137092e0c6c18e871d0e361c64600920b04c6020c0a480b1021604841a18ef71e8208a44298f3881633c5c7bb83fb04661d8481e9013206e0dac01e86bb03ce406a006c52500ce14d40178037001a02460418159029205ca041cf2f02424032006c0c901c600bc29a807500ce149409b831b063a016407e81610256020c04883fb04661d8417281e7068600340b9909f2112432484d4091825a0242041c16101c604b4292808301233e3444081728107038c07e812b02c2149418d831d07f608a4119876105ca079c1a1800d010605cc8444083831a062c85e4037826e125c0488263180245a438e80370106049c77b822904663ce40c68f328107))))) (q (q (q (ReplayFast.packedGroup 6 0xeec1fe843f00b213940b1cbb70b422f5203bc16f030619e40ea8113068e05bc0dd807703fe2a441c088a709c6058c02c41bb82de0e041a3811323361f8c89386610bb61aac68184fd064613e402c847d0bfe07541dc8c2d0cf2229c40c84ab1b8e0b14150400b83fa002c0dd867903aa044c1a382e500ee07fc35a834883770d1c08981d507760ee433c88a707fa0b6a005c34703fa044c0b781d50772176c2ff86010566466c6e88d030fda0c8c19484f90eee002c16f81bb09e2287c2d08b6c85bf0ee433c88a70d6a0ff421f8819052a453c056845f0c5e3a741c3400b84b209c40058e7f06a50ace15982db887e3d120fec16f03f907fe27c84a5214d07f617282b103fe13ac49885a103f907fe0ff85a112990a8623e83710d3e1a643178edb09b5068602a8c9c82df0ed4089c2e1062e0a8417282df07da05bc08984b711e905be53f8a8482270d1c150831705ca0b7c1f68dd30fc61e6c1e184010cc205bc35a81d50342044c22b862904b215040b68ec4834319841f683470cf2229c2ed86011ba20c8c194835508061a4414a835b229e341c16d83150d420682201ca750b4229da200c4f91a06176c217811285430c5c33f82a107f70b9414f411383aa19e48d980770b1e18fc0894317862e0b7c1fbcf1f1e4d0fd617082e5121e13cc4674317868e05bc172819f054219e40ea88ed0d02229c18b892b1282346449f419f84e2067a18bc2e509620fd2150c3170cc20b9415083f5127e235c074838885430b9418b82a107eb01a446a42a1868e19e40ea88a709e611bc8cd87e50cc2238446e854907124bd4150880c862f0b9418b8947096224e218bc2e507e6199418b89391d1e0e221f9cc9b09e2319a1f7c3b304fa02b21f6ca8f0b422afa1eaca8d0b422aca1e1ca9b0b422b421c0cbe50b422ef214dcc230b4232e20d8c95d0b42248a0b7c2e502de40044974183978616845f7416f85c20c7c17282df07020a6c0c181b109d6236c1c48fd30cc205ba1e0c4f311c50ede50c84f319790e762788c7a870f1a8c1874347868e0e1c2ce82e509e624d21c4c6871b5646943f285610c6e12521c3c34705ca1674471437d957213c45544365a25e150a1aec4b112610d6e14a82dd1a0e35821aac67908da195416e80fd09390d1e1728931068b13cc78143439a0e0b72193cf3109b50c9630b834e86070c0c659431f9ee621da181c4f314210bfe06f8f7a85f717e452d42f98a2e0f0a16cc6b50a7d0afe2788916857b057c20e84e51fed08be0f98192829b0534117428b86660a2c3308147224a3b2c3f287e31696057c5f48757083a442458582bc82e330fc0b88c4a856f180c30280ac851b180c214868a84cf09945c742618146094c03881f084a302940bf410f821e0aba11bc27904cd08be4e584f51809025e272809684430e544e4414d89e608ba09cc221183d033614583a3064a1b5c6b38351019a053409c844109ed08ce143836f09261d3a117c4f1139108ae5868f0f148908a682580b3050108961bb84da844313c4607420798422adc61e405b83e6016a0ffc91d05ca2c220fec91905ca2c1a0fdc6b51df107d62218e9e8223326408841458b2e05120f2c51717c1051633185dd0289076e2ee861c83772dac2d08b7882a3054430e407d80fa02b20dbc6990a7506ce33282fa833f175c48841918d1e195c0c6c485090600aa0c0c4170c32113a010c021085a224a0bbccad1a02336c2568cc882e70adc45582610e89059689085c682c7194442f4161896224d20aec42d2151035e0b382b71c46035a01bc07f1c91003600680371365054620185b2828f44948948ebe828340c48ae413789ea13c44e54131981613d44e6412d89e225c2064c0c91de1040e47180e911fd03e627a8c5e81db13d462740c989e63c9205ecd1f1a4e164468940b194c229a42c88a5e812307ac0f240778c96194c2c740678b2a151c880405f8d3a1a8c13881bd1c7e189c34e86a3037a39bc1d481b702a101761948102800f001c09b8c68803f44ec2e24007826e125c18f831b063a1494003806701221acc02e801f064a017c03b80bd01f205945f482ff0162032424789e881930c940b28be905fe03248cf8eff007a0a2c24780ed099621fa076c69d02da14fc07684f90df62b64915908281f301dc07c848f13ed03e624b869d01c602f433383250686051c07480f90eb21dcc3f2838702623a241a7868523aa05b40cf81c504b2150c41081a522561d8461183cf20dd02f605e8191131d02f6192852502ca2fa417f80b1091e261a058c28b0cce359c09881490d2621fc146880e80ef1a7424b80b100ee33340748a2480ef01dc31e887f025a132c5014077864a0a2c292816d0a7e13e47278ad90ff2056c8418be918020bfc38e812d02e5017e02e8067003e0c94145831b01221acc09b8497063e017c05882a50e9a449c3ab8d1505fe392c0fa866d109e2bcc7278a2b083a37e202fc05d00ce007c192828b026e1a743598497063e1a8c1088667028205840ae807702ca2fa417f805f02da40bc34980bd101e1dd427c80fd0eb614ec8ae82bd08b20ed4444857b15a62b2a02fc667064a0a2c24b853f09f2363c6bc8ad904c61c2c02f816282cb1a743b987f906a207fc6c741618cce0c9422a868502da1f943f1853f17d2449c27c82ff1b1e263c0988ac482bb) (ReplayFast.packedGroup 6 0x184c00581b304e21a1c3f1912709d613c45e581471c9e176c31386b5116622c4098409d813a0bb40d840df862a037c152822b068e3cd41968147026a0fa420e815f063e14942798827104a2dea06fc2e9062a037c03c8577001606cc15f86870fca467c07e829b0786428450b40fd870e1a1c3f18757224e1f948cf8ed31f0e03f4850816302aa3b2207ec28513fa25dc41389bd034e051c7279179083a14343ef40df862a002c03c81b305da0afc47d8f87070d01e607e8079062a053417583c080f303f432e8079000e206410781cf03720c5461f85a31a22175c06f41cf829a0c5407e80790422002c2d181cf167e22e445b91250fc6449c1748beb0262393a0e7c20f01fa197403c80071032175c0dc80df84e21abc120804303e2073c7329239051e001402580df0f550b1e05f807c857b1ad4313420f85d603f2098d1250fda1ddc0a3841d1d9230440af91c681fb04c407e81b082e30e3c63e409d8bae2064847809d0c020d5c65590d4826301e433f881902620a6c1e1820f17c612f40b885d704e20af2107c30b001616846238b0d0a92199c1c4848b121504c603c820f062a04c40a685a3097a32d2098c3150bae09c40988819097a12fc65382bd8d6a189c31785ff0c0220f2152c00b163a0a5e005829680f301e4115c29b062a0c2a03cc411058e10441158497062a0a94174807906460af40a685a312b10af600582bf12623cd40a391250bb61fb42798f7509e213941dc8777069e09643148a0708ae0ff421f8c6a80f30c5417489571262002c15f8e430e2e07cc33b84971e6a0cb40a391251d920fa42ed85eb0fca3dd427884e502be163c3e085450b6e01e44468ff6854b15dc174800b0612240c1ea82a50a4a0af41458f34857b2d7c4358869028e3b2415e83e888230bac115440f89e6284a1eac14d0b422e141458162854b3c341458f75173508ae07e829b078608ac34084bd187e311c68c8a4484570f0c185800b0b4208aa07ec2a501fa0b1e18a83c1123d03f61638315070e002c18a919b0fc61d5c19183e909f237442ed8677057e3a2414281c50dae163c07e915c854b0a9418a814d097a0d1a152c577062a0bb40058387054a0afa18ac5a102990b1e0a682c70b420c541e0c4bd12610c562d08315070f3c741ea431580160afc142866111f64692163c20f058e053216ec4f11e410b1e33b800b0b4212f41e783db097e2c7465382ed02c60e7c62a832d1e7a048427382f9193d083e0a684970aee002c2d0919b0fc6449c17682bf054a0f541078849108e2a147648ebf1c9e057c7ba84e50bd63fda152d19b0fc61d5c89387e5233e125c1428ed3054a0b1c7278a2b22f205a481d91f11ab50b1e8cd87e5233e2f5485089bc857f2c7414bc4f3133509862a883731f41050616381f0821b12041c340db89ea273a04dc31505b5002e06d83c10b2e002c04d810d1c7e07042e88f810aa60b3c32d88190cf20dcc7dd82e50322310a04dc0db0782165c04d810d85ca24ca04dc5a304c2026c005810d05ca246206dc3c1052e036c2cb831481b7002c71f81c10ba23e042a982cf0d1a098432d88190cf207546ba85db06e605047dd902903220b9406d82dd06460afc6e88f44857f12c449684e7124d0a5e1e08597052e13c41728928852f098404d800b057e04366ba81d50126206414b82e502190afe2d182e5057d101e27884f313c1100e62d84f513e50dfe0c684da84c3002c04d82610782165c172837e87830b9404d83c087df3b5c21f43c1878224d2130c65b103215440ea8d75076a0ee404983bb17ce0b940a082c50ba2098430642c5838206d4015426184923f240d08260828320646d78f81038200aa088cefb09f243aa086c5510cf2196c2c783b3021900be2ec802e821b19e487b8111229d026e00585d51de60434488827d08b207ec40c86b51e260fbc04d86b502821eb2106c3b301590506219853a821b002c77986b50baa2064086862f226609f404d800b0baa3bcc35a810d1e2644cc10e83770c2210b42014113829a166c44a410d80163bcc10e85d50226070435a84070c4e1c4422b845f05c2196c40c867b0282043404d88bd172636143ae82c50419101e22b81d19032371a089c00b1de6087435a85d50aea38fc834804902260ea431381f108ae0742089c00b0baa15bc779821d1c7e0ddc35a811322661eb467484038866136c201411384d209f477988190225100e0a689d70b363282200c65b0d1a154c5f343ed8ec21d7c0599054870327ec4f54141828236141b98380870f19ec83543818baa361437f856e86af1adc19183571f1637421bfc37f11bd05062aa814086e30464095435d922207ec1adc27d0135002e005835286ab0d7449f4353868a0d1e78389ec867f23ec07a8001068a27b4527808518a90c5e22c86b512ca46342f2400b8b26002c16d800b0b260c5627982df89e2277216dc89513dd0ace55284f115690a861388e0a84d705ec51641ff8ca2136a0bec6b7103228dc2a1851902fa02b41358bd083fb173c2fc8624837740246534183867e02b20b7cc2709623062089c4570159025e27a84e713d101de35a902106a1016635a8dce80170b841a3811305ca05bc02c867903aa229c1dc83bb07fa10fc0058c43097a025a02cc00b02de0b94517400b868e044c0b781d5077219e4453800b00ee)) (q (ReplayFast.packedGroup 6 0x16444b4429d853a165c2ce8d0885ff21c445088b5095a2292107c5dd041d0bae64284f514350b7e7dc868482e305c465a410d804e043215fca5f0b3e29a215ec5cf0c5d0ae66a281d8855f000c2e342a58cf6042c17c4271857228b211fcf2b12e505be0b784f512e905be4b884e9149104c62eb827103aa04c412040cd860e0cf4362403d807a044a04bc1a51b1100f601e81f680f301fc03d823e807b01a41758079019a3bcc333800507de03f434287e3224e00f44eb83f7012e3bf40ab4097812e317c7738c56807b00141a983f705be00f2066c0cd01db0bac03440cd819a0fda072cb6d096e2e02066c079000a01a406680e502de199c34287e5233e462c152848f01da0532152c157034a3f1c18b416f8cce1a143f2919f02f213d48508c53096a313a0a3cc97096e307a072c3f700f203f40028157034a03347e38146819b001406683f70cce1a143f2919f05be0d1c85082bc81bf037c0b740cd81fa0bfc1fb803d800a14941a986670d0a1f948cf918b02ae00f43f18757050a0b043f687770f822fa42a487c910da0abc3da81a9057e242c27a80e509d20a9423a80cd0d861cd43c38bf91fe20fc43f942ff954603f40028f6f1dea0abe33387f70f92010434287e50f8221b42a487e30eae2fa48cf8285231606a448582bf05820abc23a847711510ba605080a705010916052824485bf199c34287e5233e462c0ab803d0fc61d5c14282c10f821524436836f03520b7c27992f501ca13d4274836d0d8e00543678781096e0e5a16fc03d0d0a1f943e0854910da0dbc0d492f501960db419a864e85b7177c70a41478136051c07c4103820624d215fd1250fc6199c142810e855f3c04152c04110da15243338285231606a448582c106da032c36586c725921b3c26684cf0fe60e8c5fc429189e213cc469428b851613d42748c60851744344fc40478cd6011a06cc0d90b8d08b602b8d2e837f01ec3ce403b807608b20d9c5d30d7d05e61c084bb096a279a03cc07904d5058e838809e821f15241b784890ef5035606a8c2f0962308a079c4bd1271035625b84bd193501e6002811303ee03f480f80f880cb28a4279896a800b002c0898065039e058c03c8819052206fc175865b000a06cc2a880991b5e1a5435182af021e03cc17f80d501a23edc49684e902f1001640c807905220ba40df82eb054a165c04d8011013236bc35182af021e03cc07e80d501a200147db8753051603e214ecd110b2634720a3c5e9028d0a4e33f839c8523194c148829307363f720b1c16307ed08ae27a822b053906ce15285970135058e03c8ef303660a940fb816300d301a415f88d480d313cc03442bf89e2234a0b1c00b0226199c03781a301fa058c07c41a38d722c0204cc1c10131058e14285df02c63afc05c82590ff606940f8875b03450af625889fc854b0194135416182c2250a14eca190b26284a14dc9d7052f05e427a84e918a10a3e0058b3f0b262d120d9c06500f209ac2cb81f707ee06cc1da809a83ef07dc79189f083ef13cc27a8c5883670194135807901f207dc2ef828f07ba165c0058113052e13c44ee8fcb03650a5e16d8fc9034a02e44db82ed11a905e64eb8178851f002c089806504d6165c03c80f903ee13cc27a889507ba3f240d280b901fa0bb4492426b880e100a115c5970b3a0c0a10eccb509623352107c5df1a1107de03281cf839e0d1c2ce8402839f101c2ce8344839b002c590859d163906ee2b089148373199c3318b3a834f00440d3406580f201940cf8ef282ff3b5c26f4077999e06ea032c07900ee3bcc35a845900ca17540fd84310f59019607c8065039a01dc779807903720bac04ac17f145901960e6807700f206e404a8065067e164c0058113039e0b6a032c0771de601e422c800b0cfe20644b2831703ee0dcc1d883a70036371c314806522550736174807900ee3bcc13586b508b209ec31485db0a7613e46d087f9233e002c08981cf05b6164c796898a837335248014005853a00120beccc1097633f2002c319037e3e24068800480ef05f403c800b02263bcc33384590d6a03f407c832d00ee14ec36c877081f3073427980f881fb3bbc27984f11369027604e80fc82fb0ba40be410f8522043a0bec07902fa196c2ea8fc7034a0ed40dc417d8016044c0e78f2700f23bcc22c800b0226083c4f6897313a63c04273919f13d228b40be877302da3bbc51f89f6841f002c08982851de601e422c84e909ea31447908c5518b206ac1988385145a05f41f2896500da05fa0e7c66709e613c479089db13be34644c241b98016044c77981fb0bb6244422c81b3037227dc4c389d30172139c777817d13d106e677986b509d213d46288c5f153a1a3c05c86a51dde0d8c51641b389e613c44ea8f0b1309044e08981b1961e13d44cb411389e613c44ca4079829a166c03c811305be27ba0d3c5d704e2017c73781bd07da0902098c04303e101e60a680790262168c2014163865a30446b78b2e826b03d40004131829a01e42d1840681db12dc07689e680f3087403c40fd9f1e2c6a04ec4f31e3501e603c814d0b42168c65a814d0b461684207407980f202740a685a101bf12dc25e8c92813b0c5406f85d700f2002c04e80fd163a0a6c649816304e20cb40a387550bb60af465340fd862a0c2c03c80df062a027414b85d70422) (q (ReplayFast.packedGroup 6 0x1fac36a831b0b5a0a84705826b038a09640cc405d87ee032c006802d001603f48a184f509e207dc07c89a910362074330832900ba370c89686d302be177c1b140cb87ee003400580e51b1206a406582110b5a13d427880fa828b3abc194822e81f703e44d4881b103a3abc194805d03f2370c8969275083a057c95640cb81960032072c02d01f9019e7a58c78801b3bcc00680e500ce167406dc9e109e6316a033c02d01ca0f04033857704d6044c07e86670d0a1f8c893875701b6039e44284f3102d039600f81cf00ce03b401684f509e215dc135811301fa0fdc40e86670d0a1f8c893875701b703e40ab8285203a28ac72791790bce05a46c8406781da03e4292802d003e19fc0338c7b06ad019e016801f0456198443d87e309ea13c43ab8067056626fc4ce8d89065a11546dc8a2b035a3eaa033c87b0fd61b54673840d1f4a09aa006c02d007a00342c985a100ce02546438201182502562d08593007a173c04a80ed179a2a945888c0d033e07ec79085db035602e2033c5a1005a00f4033809584020532033c819005a00f42e7835d0b42164c06d400d805a00f400682a100ce025407681a11555025607680fb07ed019e033802d007a0a84076819722860512033c02d007a0a8435a80670402156416685f920a2078c0c9406781da053c03380e5062e0252033c87b0fca1ec40738f9300ce226a073c0e70565003600680f88327173c42a400d805a00f42e786b5001a05c489685db10de21ec3f687770fca2fa48cf80ed07ee3e4c51d8971019a28ca006c87b0fc6449c3f28be90f6200b401e85cf09ea13c4006912d0bb607ec0a68bdb0c6a064c0f982fd135105be005837a820f173c17d402d805a3bca065c00b0195040e00f83528197032c1fb40fb9f260192033c87b0fca1ec47c984f500ce25e2073c4f500ce260a016c2e101f6007c0e782ed0059032e8a1806585ba08fa016c01f01ce00b41a980ed07ee36240d481ad022607dc33382850a921a146dc829b06de1f943f587e3098e1f0497a86d50eae21b4065836d05821b0c3c38e150bbe03e2016c01f06a6039c1e0914301da019408986670d0a36e43f287eb118e2fa436a831d04da00b470581f306e6442407c40e781f609aa032c103020e0bb4076801f00ca0fdc1c4867f0d0a1f943f587c10daa0a6c26381e5013607dc1e381db14ca0d4c6c481ad19ce12346a9406582060194176826d01da007c70583f701ce06e447d87c51d9d039e7dc8685013603e42a380e6820703ec5a882ed01da040c4838db911fd041e17680ed01f63ee434187e5233e041c00f835304d6339c07c829119c210344924107820e23f48c58904829f21ec3f2816f029e2a7a0f2c1e5053d094635c827b000a0af422b85cf14b617f440c883c81f70a6c35c827b01f6206400285cf03970af4313845f08ae17f405640fb8d1e01942eb819f05da310431d8edd03960be428b904501f5019617680ed003e03e41a9866104a201920dfc253037d039635a80e4837f10c41df40b3816606fa032c8c700ca36e41fb42519f260fda0fec56307220e144e941c593e227cc4f78203005905462ef81508343450c525419789ea263a0a2c4f114ad042e22c81fc81cb1164260401f803e00441c3801f1f8e0f5471f80e51f9207546ba8baf07be0cd40f840e59c7e0e1c00f86791f8e0f540ea8fc91aea09841dc8baf07420cd40d040d9a0820dfa027c0e5096213c45b9401f803e0e5415486850fd61ecc71f81f70136160407c401f9de60f540858387028a0fac2ec81970aa6013c06c81c50572094428d853d084e007a0e2c67b06b1042e0a28e3f034d03662008553032e08d4085867b0bb20be406c839b068d05161ea80ed072a38fc1f481c501ea03f40fb826b013617740a2825b0c0e231c7fe41c59de60fb41f483d50cfe071414f8271074d07162ea83ed07d238fc1ea80ed070e0e5432d81f701360a6c34483ab0fca1fac3f1832101f21f043d99127052a17a40f08efb0d5246d40e283e709f20c8c19384df0c920d0a1f6ce3f1de60fae1f7829a87d30b941c343e384f60e9a1eac2e1070d0f0e49284b1124d0e1e1c383e31de609ac71f8387072a03e40fb85df10f630c43f584f90daa3aca1e0c0ed07ed013e0d9804f01a50eae35a9110864f2ecc3f19127053607dc193809a81e703cc49143959c7e0012042cc5d010a295218fc39514b108062e7831e81b3080406c43a78baa24421d1ccd7196d0e3e50689f5095a27fa14ec2cf0009012602481f0846310bc11840a1814201c2103c29d040d091645f883310e6210444883eb11590256122806d0129091612280948713198c04d43879c7e00f21c2c38f0726276a0a3c147096212f461543818bc6187a1bdcb3f0b2e2cea1b9c373135213d45b8437389e613c44d34363883a471a1abcfb90d0a1f8c893809b04d603f46ea8112869f074c897416182c225a21a3ca870dee1712110c4af13e905d64e582211399012602481751e2a01c21a2d04b05010cce01e818682e305c4199832d16ad05c6572832915ed04f609e817086630cc47498cba867f10cc290433d81460294307433584920a02198cccb1cf6331a185c37b0756076214ec29d061632da18fc5f903f50c667e78cc8862b26cc5bf808514710c2e1c7839318fd0a761c8839318b902f614e80bc860f) (ReplayFast.packedGroup 6 0x3bcc002867f01aa0a7c06f8661000e051c012803d0d72068c0bd8435019614fa012c67f07f5006607c8ef3000a02cc0fb835300d2001c13585df004a043400c87eb01361ecc2a68dd6804b0bb401e40198aa2196c0028679186213e4443802f004a006414c8190816700340fb80f9034a1524087402f83ee03e413585df001a069400281030aaa00bc03280ed07ee055c089810d019a0ebc7ec8c310fca1fac0b5809b04b61f043d980b282df0a3c2ce816e82ff459c50a4179863245c442541718332257c4aa859d05d5053e319814380161a1209fc27f0fce3bfc0bc86848177362405d40a18b5a028209cc3d1033d036644380d8805b15740164119825e4ae2086c00b10f5042e34287e50fd61cf436a805b8436016c30f4105801606641754103858a007a061c18f002a23ea054c5970b3604e202cc1a5001900a60ab80ba800f016451680070baa0ddc08184e109b61464838843f0cb60eac34786b50152030c0148027003a155440290690ada0c141bc8dc70752189c42b86010cfa038617980688187001c2ea83770206136c28c843f077902a605482e7019102a60548f7f0216007c32d85d5000e0eac35a856d0ca215541c19071067603b4162813f06420f8c07040a9803e015402c8a2d10cd027e1568b9e80fb411c2b74007800e016416c4007800e01645164007800e175435a807d0152148a003c5d51f0203b4085865b0d6a146c0d3817102320ea4313845f013e02b4139860101860414086814303060b8400341058d66061c2ea86b50232189c1d4845f013e09cc2ed810b034e38ec7c0817109f2196c002803d05da36b48ea8c3101e6041208cc51b013e371a082cfaf17ea0c5203ecf3b26da458202fc14f14e101662ea86b500b214d440c81c680b3042c2ea8ec308b204140de805f00b201f404f811880fb1754761810b020a017c02c84570d6a189c40c8e5080bf175432d86b50a7206e416190670c4d016635a853b08ae01640d9817f02161754155836103860bd47c0805f02e20c84368807d1e7d070e2ea810b0d6a14ec22c81bd06c206cc08582e5066506ce2ea81b30d6a460c29a865b0c8a373417983488367175408586b50d62201c0e38ec282ff175435a8a67038605fc7e3810b0baa1ad40d9817f0d6a44ca0e1cec302ff1754085853508b205fc0dec105044905fe2ea817f08b2050c00c906882ff042c00f81870a6a05fa0d9c1b3038d06e632d85d507561ad422b80c28367029c05486108217042c35a82350baa072a085c10b046a0d6c500418383063cfa0b8c2091f62399a09ac171162903c60c781348097012c06880f0835b00a400e81c2812f0e9404b41a9975200cc3f441a1865a20d20c2c0871db9028e05182490309067e01a8060833306644e0895a8333164c1834197887a37920c9cda71b4a1a920bcc1a5072905d612d87388223044435440c38186336435241518c0e094c89082ae829f26840748b22812f025c56741458016005209dc749056d03fe40c8236813b027451340c7818e03fa09bc005225904c60de801e825f069400f410f800a39aa050c0051fb1005e00b80a08217040c779410782f20e3a081c1030102175435a83a90c4a10b46e341038baa040c082cedb08423e72081c2cf0aa603ec2ea889881f7116477940e587be2bd2070cd4f0276189206dc4270c1d034e012801903850336005912c819713e423540b383c23ed4059844d0e6502ce0708338813b2954074897a812f2b7c2c88ad4812b0cf419a407b80a2070a033c07f00f608f2023c07f025d00b61d7830a804335543e58d86802b157c076800d034a00b401083f7008e01742c985a1013a3bfc3a68ed3050a019c04a84ef1792302463c83b5065a0054631409593b2272425a83b513a9019e00681a51dfe467c3b98bcd18e627748c8832d00cd008602383f7005a00340d2867f004216742c985a1012a323463a8b13029a3b4c25a83b518c90256002810705da24a2023c02d001a00842ce809701b6164c0028095008e321a04bc02104a2073a016cef3001a069401683f71b12167478c826b069600f4006809b008f1ad40c9810b059a17e42ac81dd20a100b627a802d008e16742c989c7000a28740838a22808f011c02ec0970019011e2788986805b198400681a5005a001489a854909e227c2016c0210b4200340d28f19039e04dc04d82011de5008600681a51b120fda00ad1270eae011a006c00d0205001e0038320801b03b477980f900420174006800b005a007c330887b0fca1f8c3e0912707ee03f40fb829b2286362403284c7035a06a405982f7052a0c6c391809b002a13cc44180cb04d6177c42c8b2f020a40540b584191be9032e18d819f05ca04c200ac66106de1524073887b0fd61b543f287c10f621f8c40a89d303fa043c1c68175051200540cf844505b609aa059c87b0fda1ddc3f28be9233e198406589a70466274a010c05d001a002c01683f701fa450c03285d3004202cc07c4021852a0082059c87b0fda1ddc3f28be9233e02cc065c4f3019a2dc2059c87b0fc6449c33089a713a60a1c755814509161dea010c0d303660c4c4458e0b016600640a180210a320fe40ff405d81da017427884f5001a002c00f83f701f23bcc8a1887b00ca1f943f587b10f821b5406581f70a922ff480b815102ea067c13540cb90f6)))) (q (q (ReplayFast.packedGroup 6 0x357401a8423078e15dc1d7813b06be01e46e4812b093604cc771407980723a4407f811f173a01e4709413b8d4200e434f8067018a01d205dc0f31dba081424881a50cb6196432e89310176020a07fc11f05620b8c16582c900b203f4720834d1bed03ce0a680ff01e6357207fc0ff029a043e1e983cf1aa903fe0a68d4b01ba3ada051c0550113196c12b40599692018201cc03900b2053404480ff021e0924051843125da07bc6a589670149028e07f80a2821f07bc31f869f021e04ec2e2803900b2072209dc0ff000a3572087c0ff00b2196c32c839f040e352a07fc65b00b20e7c0a680f381ae03761ed832a81af3adc060c3d31db902ae01a80331c4d02961e983cb1aa1028e0f78d5c811f0e7c75a40898c82058a02cc81900b101de03b83a280b3016404481ef0cba00e435086990d3e028c0a38e131aba023c07a81550325023e03e85250066023c6da8dc902b2341c6f640a38cb2020c0f1865b0c7e18ec34f800b000a2bbc13d827902e204ec2c7408980b22dba03ec659030901e60a48dec80b300e4037805900f23bca00cc019000a3b7203cc0a50156114c1068231036d0166176863f0d3e3bcc8ac8a3100b2099c1a282e5007901667798a3122b20bb4133863f0c76190c35086590d3e0a041778335068a4d14051809105ca0c344b08eac8073016401c83bb01fd016601c807d00f200e4174808922a2030402c40898c7e18ec04440c185d218fc31d80c101ba409c1404079807207a403c83bb04cd02a632c8bd7065a333204ac0150611022605580a280fb0eec0e840598ace3bca01cc05900721964176808280b33bcc01c814f1032196c32c8059001202f403e8aef0152025404440a984de09941ba40898cba196c32c8097001218fc350869f01620224123824320963de40f581e91c6a3ab40d58a2081131a648a8836480fb196401c82eb029e196c02c80bd0cd2002440c82590c7e190c350869f05ca45641d88d3f268a453413385c7061a07ac61a8835021d016624b86a10d321a7c0a381e31ca6062c02c82e51dba34fc0118ea90326035c08d8dc880b300e432c80828073053c02c83b7029e03cc02c80a900fa1fac36a87e517d218fc34f904b055e05ec0be8d8b03c6394c12c8e970c42105c0c381470072356c279872709e202220c3c1e31ca607cc32e8cc1156a3e54528821f040638cc5c3818b0602107c884838a82f7016432d83028153053c32d829305a5016631f814f01e61a7c82582af1032196c32c805902f602a40b7800b017a166c89081910b8a10a40c38e570bda07a40f78e191a7a00cc0c18337015a08dc6728e40830f165c331814f0af6061a0c8c14f0c7e1a7c8258699168633ac77941878cb6196405e816f04b206840b882ed17d505ee02c863f029e03cc34f904b055e06440f18e53150e0f1c1688ee90cb6198c34287e30332067c0a3857d0cb619740c581870bc62b3465a867103de11c4239817b1ab9061e32d865d15a232e40f786711aba11c42398033030d067e5a085e3167d06661e382b1028e07bc6ec8d5d242200cc1ff4191829e18fc34f80f303b210c42e2417d844605f202cc5930a8e198c02c913482fb18fc34f822905c20052079c14f000a181c774833104b205f407984f1190103ce32d80f3041e3412079c331000a005407987e50f62155c64380a1190505f6002865b02fa17a42ee8d11002a03cc3f287b10aae323a0bec4f11912178c645414f903209f413489671051051e0f48e3282873b446ae814d0dee0f3475c40798d421a7c03c82e880bb002c02e410d84320972072c1c1003d03664b9861f13e501ee026807b0001026677280d880fb03cc16f4031882a05ac018404f882a051a018c14f0671004600880310d220a5432d867905762f1a018c011078203cc3f2919f00620464027403180620f0407987e5233e007c0d292b916e200442a8865b0cf213941518b7505061a3c32b8483178d00c61e080f30fca467c00f81a52572004477984f10546001c5b68b890c6609340fa40118022154404c85d100fa19e407280f30fca467c00f81a507820a8c141828d059e08d4153865b00163bcc292810d09ce06d41728191125a00c2086c0991de614942a885d100fa19e4072828d059e08d407987e5233e007c0d283c105460a0c153865b001606d41728191078600c6086803081330f0407987e5233e007c0d282a70abe002c00c8ed7013207b4779852500620f1c88c8f4f221e0f946c1927b1f5d00c61e38fa922323d3c88e8031080a08ea079c00b10f603cc0a1866507e503ce0a1866300161a2443d80f3033205f2079c00b10f603cc005868910f619fc1da8be281e73d14005868910f60a941da80f28333050c331800b10f6258c66082a518dd053e2bf814680b70694005814f0e7e1f4402d83f4829f09fc3f3814f0545032e0658b7a832f032c7fb4187819608b20c1c0cb218905ee065909282bf032c15a4147819620fa097c0cb238d043e5ff8c0312c22d9c5208b4f17f504366a282ce81cf039c10b82191cb5039e70e82151c41037e93e8d8681ab054c0af8e0d0dba1b84374871f032d030e0c7800b018503361038d9a8197039c27884f5103902ce0978efe805f367c6cc86191b51009621881d680330064145801909620a5a00cc01918520064012854901aa016408740258032) (q (ReplayFast.packedGroup 6 0x2cb2023c69f00721a84120865b0cb2001438b8046809b006432d8659001e19741cf800d018603d40664047806a0afa020cd390ac2352a01ac03901ce35ec6b882131aed00ae0488e951c6a084c73c402784a6036a00ec00f004d006600c802b08a63bca00ccedd003a357401583c70032003c01c83dd1d2238cc01080610db61b7490886e91ab6394c01a8e75035216b416a8ed71dd216bc76340359c6600e474886a10d3e066c28280bf016a384c1208d8b172a09dc0a58dec803b357401583c70032003c01c86a10d321a7c2bb83dd040a008403086dd0efa00d44a983c51d8e00741b48041032612441cb840b1b1602d493d85050471010632e8072806b00ac1e3800f07ba00846ae80610dba1c8436d922b245e15dc00c84970d421a6434f8023032638cc01c8e91064605040f89121033a19cc73a81891b92084c5fc8263140a06ba015cd5d004a3b72014c39f1d6d006600c800f007219646ae8e911d523b7401283c7040a0ed401a807d05fe0bb40f8802903a6162c7098701005500d67198033078e0184370878b0dba1ba435086990d3e149401a80410326124400684c48083010429a81171dc6126c6e4404180723a4475486a10d32010201ac0391d223aa435086990d3e008c0c980350a2201061b380291c2500d671980391d22196c350869f0482362c10c808b063e2932012c4230d421a6434f814d01ba4bb4044849700a6008c0c940198032003c6ae8e3300723a4476e914501ba00ac01286071cea00b62d681a8805735747198ea91dc63ba4019816b083a060a013c03903e1006600780390c7e190c35086590d3e190400c807f010241c402390570b9600341224019803200e46ae800f1c66451475c80211c2600ac37186cd004e07c2015c0610272035a013c0391d223aa41a68e37021a39d46c5824b004d00a61a680fc804302ac6a580411a71006629a8ef2801f028c0074013878e0e7a007c65b0c7e18ec32186a10d3e03cc00c8029001e038c009832303be0bb41728021000a00ac0b781cd076a163c1468605005a0c3c278813480570064010800500520b9417681df00260c8c00780e301e6069432d863f0c76190c350842300560ed42c78605005a0c3c04a402d973a0b1c095402b800a1a7c01686590cb6197404b88c3092e008c769402180520b9417680130cb200840548b22804300a40098021001d009e05a9270804313cc17282ed0cb21974475805f065a2892009c1df001e00a400c881901e6004c08f802b00420b940138497075a1294084802300ea3b6470780d501bd009e46180270229008608f863f0c760ed42c782e5173a008474c8ea11c06376c0a480ea80432e741e3865b0d32196432e811504aa111c0698365016a08440108d69020d00ae08f88190cb618fc31d86990cb2352c69a8d471aaa0b24248802302f2125c2c78b9d04aa34c41b28149020d004e00780290032004c07188191c8a390401582d309223932015c63f0c7600d2009c00f01c600a400c88190c7e18ec0158dbb006a004c6dd402b801e00a400c881901e60f1c0158d471d324bac36d922b2422013424982d2809b038c31f863b0aee163c9408e5f1d4204ac12790c3017e457c752402b801e038c01488190c7e18ec015803586e2163a015c00f00520064009c2d301c6206431f86590d3e04ac21180bf137214142e3800505d615ec76f84911d75003e00786590032196c1ce82d2801f00a400c881901e60f1c01c865b0c7e18ec34c8659075e0ed40ef858f0026046c092800f1a863a2c6db8dff1c7a132473e802b0a7e0134746400f805203cc1e38019075e077c0098125023618fc31d858f076a206432d86990cb2003c6aa8d2d1a6a00d4015853f1ab201360bb80770a56126c2ce8cd2806b34d401c86a10d320d9c4a780fc80571a6412a8365067d003e01480f3078e00641d781df0026049408d80510c7e18ec2c785771032190c350864125d61b6c37192110d9a00d4026800f032a00ac17682e501a21c94187806309c20a6a010ce0f0042361c0a58de8801f00e4350869f047a39b471c8db31bf602d443e84c902b6003c72f831104e6126c738404d8422206401c86a10d321a7c0f99281047a09746fb80b5069a390401dc2730a7e3bca01ac65b0cba034c04f40138c7e18ec2c785770cb619746958da31b36365496f80350db61b7490886e90efa4a0443e8d970312004c026807b04be3674205803b09e60e5a026c211044e00042b5815d1b3900a601480190cba013407a8da2809b196c32c865d018500a600c80f30cb619640b88083076a05141aa401981e60f1c0d286a10d32196434f865d040a357401a80190326018436d922b009a03dc06780d11b9237b4396802901050136176922b009a046c6e481df1ca6049470987bf05621324754815b00ae016408080c5013d016624b89531d8e1c943dd8ee8809b046c6e481df1ca6049470987bf05621324754863f0c76163c1768724803303cc6ae8205006a3b741e381a50cb6196432e84910046018424b86db0dba48444778019035a077c4618e530aee016443e8189001e01341af80ef1b16055c0424019817603cc1e38d5d040a00d476e80610dc21e2c36e86e90046125c24884230c7e1a7c108807912a63b1c2b58d8b016a089c23385cb0a4a006426240799dba008c24b820501c6) (ReplayFast.packedGroup 6 0x275c62884f513d1000e3a6919f224e1dcc19286aa8003000c00483e10012000c037865d01ea000c004806f000200e432c86990d3e18ac00d800f092e058401782f1010e06dc036865b085e02b400981711dd23a4430c8ed0801f000c004800f078e006c00080390d421a6434f80231b52366c01781ed03ce364c6ca81bb0325003e00183df0013005c00080030cb618fc31d86590012000c00780450036000431f863b0d421a6434f81930046125c00c9104801f0004001863f0c760064007401b800200e434f86990c4e0004001865b0c7e18ec32c801b1dba01bc0f3858f02e1006e00080030cb618fc31d86591dba0026004801983ce163a00bc0010072204a009c0010c7e18ec83b400f88c6053400080390d321a7c315865b0cb200247748e911da23ae430c813c800319640128083003a000c35086990d3e053400d81270002368c0c983cf08c6366a000c00300421a7c01c86a10002090411c80af002e009434c800f0032004c01b853e8033196432d8cb71c5e3b742b08018801f006c00180210d3e00e435080010482079c05780670422048400b814d0d32003c7078e8b1b8a39340b9803b1d4100860f680028003000c94d80030036049c00b814d004a196401080350002009c6f98d711c5e054c1108022804f000c00d8127002e00944268021029a196432e81ab05ca0bb455d898d151235a45cb800f004d000601c8d931b3208640004021829a000c32d86590cba297c52a809d0726218c6cd401b829a009400180390cb61a8434c86590d3e19740f680430482063c01080f11b26366410c81e70052064c02482be802f009400180390c7e1a8432c869f016e04a40f68071002e010c00d824111e200d412782090b8209d2014c69f00721a84120865b0d3219640c98d931b32366c00085610432297a013c0391d423a2c1a68e0e804b000c0f6800c8043000c32e812701e9007603780038006007407d8026803b00740a6802907b6000c0128020805305342318d4b021e3572013c003004300e4243401d9aaa196c01480c10299004e32c84b3092e008a007c4af0045000e01c800303e2003c009814d0cb60f9402a90e08027196c1e38013023a003c0098d5107923552009c00f003a004c1a08ecc803b0f5c1e683c70033118c75b40138cb6004a001c019001e00e432d86590cba000c7438ed1012e014c010801d0356084c6878e6904b644841708bec803b00e400780190cb619640018ed103be1a8434f802b047244841728104800700e400e80190c861a8434c869f0cba077c0018211004e448436f82b102820b94165830f005a3a447198ea91b9208640b38d8b0096031c0c9402d8cb619640824027805a014c01982e5004d00ce32d865902e100b601c8e911c66084c73a400383be00e400e80190cb61964001912102820b9416581050072003c02b8e911c663aa46e4803302ce057c7748e3102863b1c1e384130305000e0ef8039001e0064350869f047200ac7488e331cea000c1e38143150e3ba40468ec6800700e400c86a10d3e077c11c802b00060072015c65b0cb2014c0584003807218fc34f8e911c6600b477482530005009e89080390c7e196434f81510b8e00aa00ec1df0032357402986590cb600e46a1800f1aa2186c68788c50cba025c350869f1a72010480781ab048208e401f91211a9a050416584131a8e34b40b3812e8033007400c800f004e162c7688ee9008e077c71940478cb600b41e383cd00d500b6019865d0c320df432d8d7f00c206ac3728cb50f2613ac0c040278032357200ec01900723a4200cc1df003a00e400c8d43001e3a1c1ec85771c420b5c37181d50f2e00b200ec0390032003c74386150b163a5200cc00f0032185c30d858b1da900662bb8019001e00740ea83c7004e00b62d480150b49009e3d486e525d500860ef8e2a803b196c0a680a507b2023a00cc00f0cb600640a680a5023900660078d510c36355440c8659076a0ecc0b0817722b2438a007c0390cb619640078019008e013400e8d431aaa01040f880210b160ed46af8617043a343a010c00f00720064026801d1a8601040f8865b0cb2014c6878617004e357a00ec019008e013400780390cb6196400e8e8b1c423a042b081f10042014c687802d075a3bcc32c805305d600e432d80bd037e178c74a402d80720b4c2488d990846197403983c48043206432d8659076a074c8978076803b003c01c81f1003a011c1e3800f009a008400c80610dc61e5c01685770b16014430b8e351d76158400685a680a30ed42bb83c7103216a41a78cac805b007402383c7001e013401080190cb6196432e809705a6014c01686171a1e35fc0d5805080a718fc34f800b000a05440b2402d8032003c169801d009a00b4028c48d1c4d00b600c82d3003a011c02683c709e601442468ebb1cc600b416a40518cb2196c890800b02fd007602383c7001e0134010801900c21b8c3cb86cd1c5e3adc2b080511d82007402980590c2e3b7c16a8e310b5a06a473640598cb619646878b17001644847364053878e15dc2c585a50c2e3b7a028c00f1c5e00640268eb70ac2011c1e3802100c21b743be836b08120e62026c3dd008f006400780390cb2196c02682ed03e200240ea814d0c7e190c35086990d3e1184211858b0416119405a8241008e171c2e286df0c5a))) (q (ReplayFast.packedGroup 4 0x1400783c10006007c0d281570225000e1708009056203e4000800f000e13c4001800d14662df4002887b0fd61b541c0825b0c3e02842ed8d75174d0036002887b0fc6449c3f586d50cc2216c5b18b65003a2cbc0188fc2800703e4002887b0fca467c001800e801303e4002887b0fc6449c3f287c1233e0004007800707821a4414a800d034a06d40e082a701d213940048011176207dc088809a802321ec3f586d508fa0634008882b1022202c1c08830800704641e0400181f2000407e82ed00d1000600780070006001443d87e50fd61f8c3e086d5224e000432885510662005c00a8cbd198604440044001869600f40078021002235d41dc80930776000430680a702050086198826b002f04dc1978017000a21ec3f586d50f661f943e0834b007a0ac430f861d10722944529804f0a9a078409185b4802b13a406c4003801e001c00181b1001e007c0d286610016005427a8065021627ca001c0e507821984003813f065a1d8c3ba87fb06a23afc727816d0bb613e485b8a010a7a07cc891801f034a06d40ab8003053a2e2404c913a801f003c1a9401d8b5a177c00b40038cc23bfc001815680370694085400f81da003c1fb4019832e13a40654017800a30c2000c00117cd005662d810b148d004e142832d0ea1003e02e80148013) (q (ReplayFast.packedGroup 2 0x3e4002800109e6000c330800f0012007c4b5801b132500261e0800109e6003c001801f00b604b2003c00f000e09aa002c00500020f040078395034a03e400580070a4a13cc4e1899f105e02e437a80131da63fcc20e816909360062002c00f01f200041e08065072a069400584f309e226540ba89b48007) (ReplayFast.packedGroup 1 0x7080c9001e04c4779800300020bb4148400381f2003c1e0800510f61f948cf80b3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37371 : (runProg 6 (evenMask 217) (s37371,get4 s37371 0) p37371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h12 h23 h28 h30 h46 h64 h78 h79 h84 h92 h99 h102 h106 h108 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3988 u12 12),Z7179,(R u1 Z4 1)⟩,⟨Z1056,(R Z5032 u78 78),Z1056,Z1056⟩,⟨Z1923,(R Z5651 u127 127),Z1923,Z1923⟩,⟨Z2858,Z6308,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4484,(R Z7392 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1232,(R Z5342 u106 106),Z1232,Z1232⟩,⟨(R u121 Z2125 121),(R Z5743 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3079,Z6502,Z3079,Z3079⟩⟩,⟨⟨(R Z515 u12 12),(R Z4797 u12 12),Z7782,(R Z515 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5439,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,Z5850,Z2409,Z2409⟩,⟨Z3417,Z6742,Z3417,Z3417⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4939 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1703 65),(R Z5542 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u35 35),Z6070,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3641,Z6923,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u78 78),Z7232,(R u65 Z29 65)⟩,⟨Z1104,(R Z5054 u78 78),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z5670 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6358,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4584 u106 106),(R Z7477 u116 116),(R u71 Z318 71)⟩,⟨Z1296,(R Z5366 u102 102),Z1296,Z1296⟩,⟨(R u99 Z2230 99),(R Z5763 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3206 126),(R Z6586 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4847 u12 12),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R Z1547 u78 78),(R Z5470 u106 106),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5869,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3489,Z6768,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),(R Z4964 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5573,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2680,Z6152,Z2680,Z2680⟩,⟨Z3729,Z7003,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,Z7282,(R u1 Z45 1)⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨Z2041,Z5699,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6414,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4719 u127 127),Z7599,(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),Z5388,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u12 12),(R (R Z5782 u106 106) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3320,(R Z6658 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4872 u12 12),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1600 u79 79),(R Z5498 u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2504 u110 110),Z5984,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3545,(R Z6852 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z906 84),(R Z4987 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5596,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2761,Z6212,Z2761,Z2761⟩,⟨Z3803,(R Z7051 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4380 u102 102),Z7337,(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5305,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z2077 u102 102),(R Z5717 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3019 57),Z6460,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R (R Z4747 u12 12) u78 78),Z7675,Z436⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5417 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2346 u110 110),(R Z5822 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3355,(R Z6700 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4896 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1644 92),Z5516,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2576,Z6028,Z2576,Z2576⟩,⟨Z3591,Z6893,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5009 u78 78) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1851 99),Z5629,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2828,Z6264,Z2828,Z2828⟩,⟨Z3854,Z7122,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4012 u12 12) u106 106),Z7187,(R u1 Z11 1)⟩,⟨Z1072,(R Z5037 u78 78),Z1072,Z1072⟩,⟨(R u46 Z1929 46),(R Z5656 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2873 u127 127),Z6320,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4524 u102 102),(R Z7407 u108 108),(R Z269 u8 8)⟩,⟨(R u57 Z1245 57),Z5350,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2141 46),(R Z5747 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6516,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4816 u12 12) u106 106),Z7786,Z523⟩,⟨Z1485,Z5447,Z1485,Z1485⟩,⟨Z2415,(R Z5856 u127 127),Z2415,Z2415⟩,⟨Z3427,Z6748,Z3427,Z3427⟩⟩,⟨⟨Z811,(R Z4945 u78 78),Z811,Z811⟩,⟨Z1715,(R Z5548 u106 106),Z1715,Z1715⟩,⟨(R u99 Z2656 99),Z6092,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3670,Z6937,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4100 u78 78),Z7242,(R u65 Z33 65)⟩,⟨Z1110,(R Z5212 u106 106),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5676,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2927 u116 116),Z6380,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4633,Z7516,(R u71 Z326 71)⟩,⟨Z1322,(R Z5370 u102 102),Z1322,Z1322⟩,⟨(R u99 Z2235 99),(R Z5769 u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6594 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4854 u12 12) u102 102),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1557,Z5482,Z1557,Z1557⟩,⟨Z2459,Z5956,Z2459,Z2459⟩,⟨Z3501,(R Z6775 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z873,(R (R Z4969 u78 78) u106 106),Z873,Z873⟩,⟨(R (R Z1764 u102 102) u106 106),Z5578,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2691 u20 20),Z6166,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3754,(R Z7023 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4291,(R Z7303 u108 108),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z5260 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u8 8),Z5705,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4735 u12 12) u78 78),Z7620,(R u1 Z392 1)⟩,⟨(R u92 Z1373 92),Z5398,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u46 Z2297 46),(R Z5786 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3324,(R Z6668 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z653,(R Z4879 u12 12),Z653,Z653⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5502 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),Z5996,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z6871,Z3550,Z3550⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R Z4991 u78 78) u102 102),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1829,(R Z5601 u102 102),Z1829,Z1829⟩,⟨Z2769,(R Z6226 u116 116),Z2769,Z2769⟩,⟨Z3823,Z7059,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4397,Z7347,(R u84 Z181 84)⟩,⟨(R u84 Z1215 84),Z5310,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2081,(R Z5725 u102 102),Z2081,Z2081⟩,⟨(R u57 Z3029 57),Z6474,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R Z4768 u12 12),(R (R Z7683 u108 108) u116 116),Z459⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5423,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5832,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3373,(R Z6710 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4901 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5520 u127 127),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z6038,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,Z6898,Z3609,Z3609⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5013 u78 78) u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1873,Z5639,Z1873,Z1873⟩,⟨Z2836,(R Z6278 u108 108),Z2836,Z2836⟩,⟨Z3861,Z7146,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4072 u78 78),Z7209,(R u1 Z16 1)⟩,⟨Z1076,(R Z5042 u78 78),Z1076,Z1076⟩,⟨Z1977,(R Z5661 u102 102),Z1977,Z1977⟩,⟨(R Z2877 u127 127),Z6340,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4548 u102 102),(R Z7430 u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R u121 Z1270 121),Z5355,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R Z5754 u106 106),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4830 u12 12),(R Z7833 u108 108),(R (R Z541 u67 67) u79 79)⟩,⟨Z1497,(R Z5459 u102 102),Z1497,Z1497⟩,⟨Z2425,(R Z5861 u127 127),Z2425,Z2425⟩,⟨Z3443,Z6753,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R Z4952 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,Z5559,Z1724,Z1724⟩,⟨Z2667,Z6108,Z2667,Z2667⟩,⟨Z3694,(R Z6955 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4112 u78 78),Z7259,(R u1 Z37 1)⟩,⟨Z1118,Z5223,Z1118,Z1118⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5686 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2939 57),Z6392,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4649,Z7540,(R u71 Z362 71)⟩,⟨Z1341,(R Z5375 u106 106),Z1341,Z1341⟩,⟨Z2245,(R (R Z5773 u106 106) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3301 126),Z6606,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,(R (R Z4862 u12 12) u106 106),Z609,Z609⟩,⟨Z1565,Z5486,Z1565,Z1565⟩,⟨(R u46 Z2467 46),Z5966,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3517,Z6800,Z3517,Z3517⟩⟩,⟨⟨(R Z887 u20 20),(R Z4976 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1796 99),Z5582,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2738,Z6184,Z2738,Z2738⟩,⟨Z3776,Z7039,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4316,Z7320,(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R Z5272 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u8 8),(R (R Z5709 u102 102) u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4739 u12 12) u78 78),Z7637,(R u65 Z418 65)⟩,⟨Z1378,(R Z5407 u127 127),Z1378,Z1378⟩,⟨(R u46 Z2304 46),Z5799,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3331,(R Z6682 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u46 Z661 46),(R Z4887 u12 12),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5507 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6010,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6884,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z948 84),(R Z5000 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5609 u106 106),Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z6236,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3828,Z7076,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4408,Z7364,(R Z189 u67 67)⟩,⟨(R u84 Z1221 84),Z5325,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2091 57),(R Z5732 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),Z6482,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4782 u12 12),Z7718,(R Z487 u78 78)⟩,⟨(R u92 Z1439 92),Z5428,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5838,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3384,Z6715,Z3384,Z3384⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z4926 u78 78) u102 102),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1680 u35 35),(R (R Z5532 u102 102) u106 106),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R Z2610 u116 116),Z6046,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,Z6905,Z3614,Z3614⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5017 u78 78) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1893,Z5643,Z1893,Z1893⟩,⟨(R Z2848 u23 23),Z6292,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3868,(R Z7161 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4080 u78 78) u102 102),Z7222,(R u65 Z21 65)⟩,⟨Z1088,(R Z5048 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5666 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6350,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z308 7),(R Z4564 u106 106),(R Z7457 u108 108),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5361,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2193,(R Z5759 u106 106),Z2193,Z2193⟩,⟨(R u126 Z3200 126),Z6570,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,(R (R Z4839 u12 12) u106 106),(R (R Z7838 u108 108) u116 116),Z574⟩,⟨(R u126 Z1533 126),(R Z5465 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2429,(R Z5865 u127 127),Z2429,Z2429⟩,⟨Z3469,Z6763,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),(R Z4959 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,(R Z5565 u127 127),Z1735,Z1735⟩,⟨Z2672,Z6126,Z2672,Z2672⟩,⟨Z3708,Z6976,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4213 u106 106),Z7271,(R u1 Z41 1)⟩,⟨Z1124,(R Z5234 u127 127),Z1124,Z1124⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6402,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4683,(R Z7561 u108 108),(R u71 Z366 71)⟩,⟨Z1359,(R Z5379 u106 106),Z1359,Z1359⟩,⟨Z2253,(R (R Z5778 u106 106) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R Z6622 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,(R (R (R Z4867 u12 12) u106 106) u127 127),Z621,Z621⟩,⟨(R Z1574 u23 23),Z5492,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2500,Z5974,Z2500,Z2500⟩,⟨Z3524,(R Z6825 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u84 Z901 84),(R Z4983 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1805 99),Z5589,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2746,Z6192,Z2746,Z2746⟩,⟨Z3795,Z7045,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4356,(R Z7328 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5279,Z1182,Z1182⟩,⟨Z2073,(R (R Z5713 u102 102) u106 106),Z2073,Z2073⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6448,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4743 u12 12) u78 78),Z7659,(R u65 Z427 65)⟩,⟨Z1386,Z5412,Z1386,Z1386⟩,⟨Z2336,(R Z5810 u127 127),Z2336,Z2336⟩,⟨Z3341,(R Z6690 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4891 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1638 92),(R Z5511 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2544 121),Z6018,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,Z6888,Z3574,Z3574⟩⟩,⟨⟨Z961,(R (R Z5005 u78 78) u102 102),Z961,Z961⟩,⟨Z1837,(R (R Z5616 u106 106) u127 127),Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6252,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,Z7101,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4455,(R Z7384 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1225 84),Z5336,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2100 57),(R (R Z5737 u102 102) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z6490,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4790 u12 12),Z7722,(R (R Z491 u78 78) u106 106)⟩,⟨Z1461,(R Z5433 u106 106),Z1461,Z1461⟩,⟨Z2401,Z5843,Z2401,Z2401⟩,⟨Z3390,Z6730,Z3390,Z3390⟩⟩,⟨⟨Z802,(R Z4932 u78 78),Z802,Z802⟩,⟨(R u65 Z1695 65),(R Z5536 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2617,Z6056,Z2617,Z2617⟩,⟨Z3620,Z6916,Z3620,Z3620⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5021 u78 78),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1911,Z5647,Z1911,Z1911⟩,⟨Z2852,Z6300,Z2852,Z2852⟩,⟨Z3882,(R Z7167 u108 108),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3996 u12 12),Z7182,(R u1 Z5 1)⟩,⟨Z1058,(R Z5034 u78 78),Z1058,Z1058⟩,⟨Z1925,(R Z5652 u127 127),Z1925,Z1925⟩,⟨Z2863,Z6314,Z2863,Z2863⟩⟩,⟨⟨Z247,(R (R Z4513 u102 102) u106 106),(R (R Z7393 u108 108) u116 116),Z247⟩,⟨Z1235,Z5344,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5744 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6504,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4807 u12 12),(R Z7783 u108 108),(R Z517 u12 12)⟩,⟨Z1475,Z5441,Z1475,Z1475⟩,⟨Z2411,(R Z5852 u127 127),Z2411,Z2411⟩,⟨Z3422,Z6743,Z3422,Z3422⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4940 u78 78),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u65 Z1704 65),(R Z5543 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z6080,Z2635,Z2635⟩,⟨Z3661,Z6926,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4096 u78 78),Z7233,(R u65 Z30 65)⟩,⟨Z1105,(R (R Z5055 u78 78) u127 127),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5671 u106 106) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2914,Z6360,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z321 71),Z4596,(R Z7485 u108 108),(R u71 Z321 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5367 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2232 99),(R Z5766 u106 106),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3208 126),(R Z6588 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z583,(R (R Z4848 u12 12) u127 127),Z583,Z583⟩,⟨Z1553,(R Z5471 u106 106),Z1553,Z1553⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5870 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3491,Z6771,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4965 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u102 102),Z5575,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2683,(R Z6154 u108 108),Z2683,Z2683⟩,⟨Z3742,(R Z7005 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4260,(R Z7287 u108 108),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R Z5248 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5700,Z2042,Z2042⟩,⟨(R u121 Z2953 121),Z6416,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z386,(R Z4720 u127 127),Z7606,Z386⟩,⟨(R u92 Z1369 92),Z5395,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2266 u12 12),(R Z5783 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3321,(R Z6660 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4873 u12 12),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5499,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),Z5986,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3546,(R Z6859 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z915,(R Z4988 u78 78),Z915,Z915⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5597 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2764,Z6216,Z2764,Z2764⟩,⟨Z3818,Z7052,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4384 u106 106),Z7338,(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5307,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z2078 u102 102),(R Z5718 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3020 57),Z6462,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R (R Z4748 u12 12) u78 78),(R Z7676 u116 116),Z440⟩,⟨(R u92 Z1426 92),Z5418,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5828,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3357,(R Z6702 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4897 u12 12) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z5517,Z1646,Z1646⟩,⟨(R (R Z2581 u54 54) u58 58),Z6030,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3593,Z6895,Z3593,Z3593⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5010 u78 78) u102 102),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1857,(R Z5631 u127 127),Z1857,Z1857⟩,⟨Z2830,Z6270,Z2830,Z2830⟩,⟨Z3858,(R Z7124 u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4056 u78 78),Z7196,(R u1 Z12 1)⟩,⟨Z1073,(R Z5039 u78 78),Z1073,Z1073⟩,⟨Z1931,(R Z5657 u102 102),Z1931,Z1931⟩,⟨Z2874,Z6328,Z2874,Z2874⟩⟩,⟨⟨(R Z270 u8 8),(R Z4528 u102 102),Z7417,(R Z270 u8 8)⟩,⟨(R u57 Z1248 57),(R Z5352 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2143 46),(R (R Z5749 u102 102) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6518 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z529,(R Z4818 u12 12),(R Z7791 u108 108),Z529⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨Z2418,Z5857,Z2418,Z2418⟩,⟨Z3428,Z6750,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R Z4946 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R Z5549 u106 106),Z1717,Z1717⟩,⟨(R u99 Z2658 99),(R Z6094 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3683,Z6940,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4104 u78 78),(R Z7244 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨Z1113,Z5214,Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z5677,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2928,Z6382,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R Z7518 u108 108),(R u71 Z332 71)⟩,⟨(R u92 Z1325 92),(R (R Z5372 u102 102) u127 127),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R Z2238 u108 108),(R Z5770 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6596 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4859 u12 12) u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1559,Z5483,Z1559,Z1559⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3503,Z6778,Z3503,Z3503⟩⟩,⟨⟨Z882,(R Z4971 u78 78),Z882,Z882⟩,⟨(R u99 Z1792 99),Z5579,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2692 u20 20),Z6168,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3756,(R Z7025 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4292,Z7307,(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5267 u102 102) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u8 8),(R Z5706 u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2957 121),Z6432,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4736 u12 12) u78 78),(R Z7621 u116 116),(R u1 Z396 1)⟩,⟨(R u92 Z1375 92),Z5403,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u46 Z2299 46),(R (R Z5787 u106 106) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩,⟨⟨Z654,(R (R Z4882 u12 12) u127 127),Z654,Z654⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z5998,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3551,Z6873,Z3551,Z3551⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z4992 u78 78) u106 106),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1830,(R Z5602 u102 102),Z1830,Z1830⟩,⟨Z2770,(R Z6228 u116 116),Z2770,Z2770⟩,⟨Z3824,Z7062,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4399,Z7348,(R u84 Z184 84)⟩,⟨Z1217,Z5314,Z1217,Z1217⟩,⟨(R Z2082 u102 102),(R Z5726 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z3030 57),Z6476,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4774 u12 12) u106 106),Z7699,(R Z461 u12 12)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5424,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5834 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3375,(R Z6712 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4922 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5521 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6040,Z2596,Z2596⟩,⟨Z3610,(R Z6899 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z1008 84),(R (R Z5014 u78 78) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,Z5640,Z1879,Z1879⟩,⟨Z2839,Z6284,Z2839,Z2839⟩,⟨Z3862,(R Z7148 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4076 u78 78),(R Z7211 u108 108),(R u1 Z17 1)⟩,⟨Z1077,(R Z5044 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R Z5662 u102 102) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,(R Z6342 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4552 u102 102) u127 127),Z7438,(R Z296 u102 102)⟩,⟨(R u121 Z1271 121),Z5357,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2154 46),(R Z5755 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3195 126),(R Z6528 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4834 u12 12),Z7834,(R (R Z544 u67 67) u79 79)⟩,⟨Z1498,(R Z5461 u102 102),Z1498,Z1498⟩,⟨Z2426,(R Z5862 u127 127),Z2426,Z2426⟩,⟨Z3445,Z6758,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R Z4953 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5560,Z1726,Z1726⟩,⟨Z2668,Z6114,Z2668,Z2668⟩,⟨Z3696,Z6965,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u78 78),(R Z7261 u108 108),(R u1 Z38 1)⟩,⟨Z1119,(R Z5224 u102 102),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z5689,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R Z6394 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4651,Z7552,(R u71 Z363 71)⟩,⟨Z1352,(R Z5376 u106 106),Z1352,Z1352⟩,⟨Z2247,(R Z5774 u106 106),Z2247,Z2247⟩,⟨(R u126 Z3302 126),Z6608,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z611,(R (R Z4863 u12 12) u106 106),Z611,Z611⟩,⟨Z1566,(R Z5487 u127 127),Z1566,Z1566⟩,⟨Z2472,Z5968,Z2472,Z2472⟩,⟨Z3519,(R Z6802 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4978 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1797 99),(R Z5583 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6186,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,Z7040,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4328 u102 102),Z7321,(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R Z5273 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R (R Z5710 u102 102) u106 106),Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z6442 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4740 u12 12) u78 78) u102 102),(R Z7639 u108 108),(R u65 Z421 65)⟩,⟨Z1379,Z5409,Z1379,Z1379⟩,⟨Z2310,Z5800,Z2310,Z2310⟩,⟨Z3333,(R Z6684 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z663,(R (R Z4888 u12 12) u127 127),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5508 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6012,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z6885,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1834,(R Z5610 u106 106),Z1834,Z1834⟩,⟨(R u126 Z2807 126),Z6240,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3829,(R Z7078 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4416,(R Z7366 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,Z5327,Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R Z5733 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4785 u12 12),(R Z7719 u108 108),(R (R Z488 u78 78) u106 106)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5429,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5840,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3385,Z6725,Z3385,Z3385⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4927 u78 78) u106 106),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5533 u102 102),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2611,Z6048,Z2611,Z2611⟩,⟨Z3615,Z6906,Z3615,Z3615⟩⟩,⟨⟨Z1023,(R (R Z5018 u78 78) u106 106),Z1023,Z1023⟩,⟨Z1894,Z5644,Z1894,Z1894⟩,⟨(R Z2849 u23 23),Z6294,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z3875,Z7162,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4081 u78 78) u106 106),(R Z7223 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5049 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5667 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2897,Z6352,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z310 7),(R Z4568 u106 106),(R Z7464 u108 108),(R u7 Z310 7)⟩,⟨(R u121 Z1279 121),(R Z5362 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R (R Z5760 u106 106) u127 127),Z2196,Z2196⟩,⟨(R u126 Z3201 126),Z6572,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4840 u12 12),(R Z7839 u108 108),(R u92 Z575 92)⟩,⟨(R u126 Z1535 126),(R Z5466 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2432,Z5866,Z2432,Z2432⟩,⟨Z3470,Z6765,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R Z4960 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z5566,Z1741,Z1741⟩,⟨Z2674,Z6138,Z2674,Z2674⟩,⟨Z3716,(R Z6978 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4221,Z7278,(R u1 Z42 1)⟩,⟨Z1125,(R Z5236 u102 102),Z1125,Z1125⟩,⟨Z2033,Z5695,Z2033,Z2033⟩,⟨(R u121 Z2949 121),Z6404,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4688,Z7572,(R u71 Z367 71)⟩,⟨Z1361,(R Z5380 u106 106),Z1361,Z1361⟩,⟨Z2254,(R Z5779 u106 106),Z2254,Z2254⟩,⟨Z3317,Z6626,Z3317,Z3317⟩⟩,⟨⟨Z623,(R Z4868 u12 12),Z623,Z623⟩,⟨(R Z1577 u23 23),Z5494,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2501 u108 108) u110 110),Z5976,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3527,Z6833,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z902 84),(R Z4984 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1808 99),Z5590,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2748,Z6198,Z2748,Z2748⟩,⟨Z3799,Z7047,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4369,Z7331,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,Z5286,Z1197,Z1197⟩,⟨Z2074,(R (R Z5714 u102 102) u106 106),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6450,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4744 u12 12) u78 78),Z7661,(R u65 Z428 65)⟩,⟨Z1387,Z5413,Z1387,Z1387⟩,⟨(R Z2342 u110 110),Z5814,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3351,(R Z6692 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4892 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1639 92),Z5513,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2548 121),Z6020,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6889,Z3575,Z3575⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5006 u78 78) u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1838,Z5625,Z1838,Z1838⟩,⟨Z2825,Z6258,Z2825,Z2825⟩,⟨Z3837,(R Z7103 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4456,(R Z7386 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1226 84),Z5337,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2105,(R Z5738 u102 102),Z2105,Z2105⟩,⟨(R u121 Z3060 121),Z6492,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4793 u12 12),(R Z7727 u108 108),(R (R Z492 u78 78) u106 106)⟩,⟨Z1464,Z5435,Z1464,Z1464⟩,⟨Z2403,Z5844,Z2403,Z2403⟩,⟨Z3412,Z6731,Z3412,Z3412⟩⟩,⟨⟨Z803,(R Z4935 u78 78),Z803,Z803⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5538 u102 102),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2620,Z6058,Z2620,Z2620⟩,⟨Z3627,Z6919,Z3627,Z3627⟩⟩,⟨⟨(R Z1047 u23 23),(R Z5022 u78 78),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1919 u102 102),Z5648,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2854,Z6302,Z2854,Z2854⟩,⟨Z3883,(R Z7169 u108 108),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4009 u12 12) u106 106),(R Z7184 u108 108),(R u1 Z6 1)⟩,⟨Z1064,(R (R Z5035 u78 78) u127 127),Z1064,Z1064⟩,⟨(R u46 Z1926 46),(R (R Z5653 u102 102) u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2864,Z6316,Z2864,Z2864⟩⟩,⟨⟨Z267,(R (R Z4515 u102 102) u106 106),(R Z7394 u108 108),Z267⟩,⟨(R u57 Z1239 57),Z5346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5745 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6512,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4808 u12 12),Z7784,(R Z518 u12 12)⟩,⟨Z1479,(R Z5442 u127 127),Z1479,Z1479⟩,⟨Z2412,Z5854,Z2412,Z2412⟩,⟨Z3424,(R Z6744 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4941 u78 78) u102 102),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1712,(R Z5545 u106 106),Z1712,Z1712⟩,⟨(R u99 Z2651 99),Z6084,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3663,(R Z6928 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4097 u78 78),(R Z7234 u108 108),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z5056 u78 78) u127 127),Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z5673,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2925 u116 116),Z6368,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4616,Z7495,(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5368 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2233 99),(R (R Z5767 u106 106) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6590,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u92 Z584 92),(R (R (R Z4849 u12 12) u102 102) u106 106),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1554,(R (R Z5472 u106 106) u127 127),Z1554,Z1554⟩,⟨Z2454,(R Z5871 u127 127),Z2454,Z2454⟩,⟨Z3498,Z6773,Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z4966 u78 78),Z864,Z864⟩,⟨(R Z1762 u106 106),(R Z5576 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2689 u20 20),(R Z6162 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3750,Z7010,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4284,Z7298,(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z5257 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5703,Z2044,Z2044⟩,⟨(R u121 Z2954 121),Z6418,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4721,Z7618,Z387⟩,⟨(R u92 Z1370 92),(R Z5396 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2268 u12 12),(R Z5784 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3322,Z6664,Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4874 u12 12),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5500,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2507,Z5988,Z2507,Z2507⟩,⟨Z3547,Z6869,Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z4989 u78 78),Z917,Z917⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5598 u102 102) u106 106),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2766,(R Z6218 u108 108),Z2766,Z2766⟩,⟨Z3821,Z7056,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4392,(R Z7339 u108 108),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1209 84),Z5308,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2079 u102 102),(R Z5722 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3021 57),Z6470,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z446,(R (R Z4749 u12 12) u78 78),Z7677,Z446⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5420 u102 102),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5829,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3359,(R Z6704 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4898 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1649 92),Z5518,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6032,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3606,Z6896,Z3606,Z3606⟩⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5632,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2831,Z6272,Z2831,Z2831⟩,⟨Z3859,Z7139,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4064 u78 78),(R Z7198 u108 108),(R u1 Z13 1)⟩,⟨Z1074,(R Z5040 u78 78),Z1074,Z1074⟩,⟨(R u46 Z1935 46),(R Z5658 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2875 u127 127),Z6332,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z272,(R Z4529 u102 102),(R Z7419 u108 108),Z272⟩,⟨(R u57 Z1253 57),(R Z5353 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2147 46),(R Z5750 u102 102),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6522,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z535,(R Z4822 u12 12),(R (R Z7792 u108 108) u116 116),Z535⟩,⟨Z1495,(R Z5453 u127 127),Z1495,Z1495⟩,⟨Z2420,(R Z5859 u127 127),Z2420,Z2420⟩,⟨Z3430,Z6751,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R Z4950 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R (R Z5550 u106 106) u127 127),Z1720,Z1720⟩,⟨(R u99 Z2659 99),(R Z6096 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3689,(R Z6942 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u78 78),(R Z7246 u116 116),Z35⟩,⟨Z1114,Z5218,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2929 u116 116),Z6384,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4644,Z7533,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u92 Z1328 92),(R Z5373 u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2243,(R Z5771 u106 106),Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),Z6598,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4860 u12 12) u106 106),Z599,Z599⟩,⟨Z1560,Z5484,Z1560,Z1560⟩,⟨Z2463,Z5962,Z2463,Z2463⟩,⟨Z3505,Z6787,Z3505,Z3505⟩⟩,⟨⟨Z884,(R Z4972 u78 78),Z884,Z884⟩,⟨(R u99 Z1793 99),(R Z5580 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2719,Z6172,Z2719,Z2719⟩,⟨Z3757,Z7026,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4296,Z7314,(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5268 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u8 8),(R Z5707 u127 127),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2958 121),(R Z6434 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4737 u12 12) u78 78),Z7622,(R u1 Z398 1)⟩,⟨(R u92 Z1376 92),Z5405,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u46 Z2300 46),(R (R Z5788 u106 106) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3326,(R Z6674 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u46 Z656 46),(R Z4883 u12 12),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1614,Z5504,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6006,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z6878 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z943 u23 23),(R Z4996 u78 78),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1831,(R Z5603 u102 102),Z1831,Z1831⟩,⟨Z2771,Z6232,Z2771,Z2771⟩,⟨Z3825,(R Z7064 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4405,(R Z7349 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1219 84),Z5319,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,(R Z5730 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z6478 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4775 u12 12),Z7706,(R Z462 u12 12)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5425,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5836 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3378,Z6713,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4923 u78 78),Z758,Z758⟩,⟨(R u1 Z1668 1),(R Z5522 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u116 116),Z6042,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,Z6900,Z3611,Z3611⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5015 u78 78) u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1885,Z5641,Z1885,Z1885⟩,⟨Z2842,(R Z6286 u116 116),Z2842,Z2842⟩,⟨Z3864,Z7158,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4077 u78 78) u102 102),Z7216,(R u1 Z18 1)⟩,⟨Z1079,(R Z5045 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5663 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,(R Z6344 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4556 u106 106),(R Z7440 u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨(R u121 Z1274 121),Z5358,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),(R Z5757 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3197 126),Z6530,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4837 u12 12) u127 127),(R Z7835 u116 116),(R (R Z545 u67 67) u79 79)⟩,⟨Z1499,(R (R Z5463 u102 102) u127 127),Z1499,Z1499⟩,⟨Z2427,Z5863,Z2427,Z2427⟩,⟨Z3446,Z6759,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4955 u78 78) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5562,Z1729,Z1729⟩,⟨Z2669,Z6118,Z2669,Z2669⟩,⟨Z3703,Z6966,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4120 u78 78) u127 127),Z7262,(R u1 Z39 1)⟩,⟨Z1121,Z5227,Z1121,Z1121⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z6398,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4668,(R Z7553 u108 108),(R u71 Z364 71)⟩,⟨Z1355,(R Z5377 u106 106),Z1355,Z1355⟩,⟨Z2248,(R Z5776 u106 106),Z2248,Z2248⟩,⟨(R u126 Z3304 126),Z6610,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z615,(R (R Z4865 u12 12) u106 106),Z615,Z615⟩,⟨Z1569,Z5488,Z1569,Z1569⟩,⟨Z2489,Z5970,Z2489,Z2489⟩,⟨Z3521,Z6812,Z3521,Z3521⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4980 u78 78) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1799 99),(R Z5586 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6188,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3783,Z7041,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,Z7326,(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5275 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,(R (R Z5711 u102 102) u106 106),Z2062,Z2062⟩,⟨(R u121 Z2963 121),(R Z6444 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4741 u12 12) u78 78) u106 106),Z7654,(R u65 Z422 65)⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2332,Z5804,Z2332,Z2332⟩,⟨Z3335,Z6686,Z3335,Z3335⟩⟩,⟨⟨(R u46 Z665 46),(R Z4889 u12 12),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1635,Z5509,Z1635,Z1635⟩,⟨(R u121 Z2541 121),(R Z6014 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z6886,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5003 u78 78) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1835,(R Z5611 u106 106),Z1835,Z1835⟩,⟨(R u126 Z2809 126),Z6244,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3830,Z7089,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4420 u127 127),Z7367,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,Z5328,Z1223,Z1223⟩,⟨(R u57 Z2097 57),(R Z5735 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3047 121),(R Z6486 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4787 u12 12),Z7720,(R (R Z489 u78 78) u106 106)⟩,⟨(R u92 Z1443 92),(R Z5430 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5841,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3386,Z6726,Z3386,Z3386⟩⟩,⟨⟨(R Z782 u8 8),(R Z4929 u78 78),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1692 65),(R Z5534 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),Z6052,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,Z6911,Z3616,Z3616⟩⟩,⟨⟨Z1032,(R (R Z5019 u78 78) u106 106),Z1032,Z1032⟩,⟨Z1895,Z5645,Z1895,Z1895⟩,⟨(R Z2850 u23 23),Z6296,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3880,(R Z7163 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4083 u78 78) u106 106),Z7226,(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5050 u78 78) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5668 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6354,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4571 u106 106),Z7474,(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R Z5363 u102 102) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u35 35),(R Z5761 u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3203 126),Z6580,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z577,(R Z4842 u12 12),(R (R Z7844 u108 108) u116 116),Z577⟩,⟨(R u126 Z1541 126),(R Z5467 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u79 79),(R Z5867 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3471,Z6766,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z4961 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,(R Z5571 u127 127),Z1754,Z1754⟩,⟨Z2677,Z6146,Z2677,Z2677⟩,⟨Z3725,Z6986,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R Z7279 u108 108),(R u1 Z43 1)⟩,⟨Z1126,(R Z5237 u106 106),Z1126,Z1126⟩,⟨Z2036,Z5696,Z2036,Z2036⟩,⟨(R u121 Z2950 121),Z6406,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4709,(R Z7574 u108 108),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R Z5381 u106 106) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z5780 u106 106),Z2256,Z2256⟩,⟨Z3318,Z6628,Z3318,Z3318⟩⟩,⟨⟨Z625,(R Z4869 u12 12),Z625,Z625⟩,⟨(R Z1579 u23 23),Z5495,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5978,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3528,Z6848,Z3528,Z3528⟩⟩,⟨⟨(R u84 Z903 84),(R Z4985 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5591,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2757,Z6200,Z2757,Z2757⟩,⟨Z3800,Z7048,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,Z4372,Z7332,Z141⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5299,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2075,(R (R Z5715 u102 102) u106 106),Z2075,Z2075⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6452,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4745 u12 12) u78 78),Z7673,(R u65 Z430 65)⟩,⟨Z1393,(R Z5414 u127 127),Z1393,Z1393⟩,⟨(R Z2344 u110 110),(R Z5816 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3352,(R (R Z6694 u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4893 u12 12) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5514,Z1640,Z1640⟩,⟨(R u121 Z2550 121),(R Z6022 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z6890,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5007 u78 78) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1845 99),Z5626,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2826,Z6260,Z2826,Z2826⟩,⟨Z3839,Z7112,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4472 u102 102),Z7387,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1227 84),(R Z5339 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2121 121),(R Z5740 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),Z6498,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z493,(R Z4794 u12 12),Z7770,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,(R Z5846 u127 127),Z2404,Z2404⟩,⟨Z3413,Z6732,Z3413,Z3413⟩⟩,⟨⟨Z804,(R Z4937 u78 78),Z804,Z804⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5539 u102 102),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2626,Z6060,Z2626,Z2626⟩,⟨Z3633,Z6920,Z3633,Z3633⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5023 u78 78),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1920 u102 102),(R Z5649 u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,Z6304,Z2855,Z2855⟩,⟨Z3886,(R Z7172 u116 116),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4011 u12 12) u106 106),Z7185,(R u1 Z7 1)⟩,⟨Z1070,(R Z5036 u78 78),Z1070,Z1070⟩,⟨Z1928,(R Z5655 u102 102),Z1928,Z1928⟩,⟨(R Z2872 u127 127),Z6318,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4516 u102 102) u106 106),Z7405,(R Z268 u8 8)⟩,⟨(R u57 Z1242 57),Z5348,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R (R Z5746 u102 102) u127 127),Z2140,Z2140⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6514,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4810 u12 12),(R Z7785 u116 116),Z519⟩,⟨Z1484,(R Z5444 u106 106),Z1484,Z1484⟩,⟨Z2413,Z5855,Z2413,Z2413⟩,⟨Z3425,Z6747,Z3425,Z3425⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z4942 u78 78) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1713,(R Z5546 u106 106),Z1713,Z1713⟩,⟨(R u99 Z2655 99),(R Z6086 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3665,Z6931,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4099 u78 78),Z7237,(R u65 Z32 65)⟩,⟨Z1108,Z5206,Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5674,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2926 u116 116),Z6370,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4624,Z7506,(R u71 Z325 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5369 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2234,(R Z5768 u106 106),Z2234,Z2234⟩,⟨Z3231,Z6592,Z3231,Z3231⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4850 u12 12) u102 102),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1556,(R Z5480 u127 127),Z1556,Z1556⟩,⟨(R u46 Z2458 46),(R Z5872 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3500,Z6774,Z3500,Z3500⟩⟩,⟨⟨Z869,(R (R Z4968 u78 78) u102 102),Z869,Z869⟩,⟨(R (R Z1763 u102 102) u106 106),Z5577,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2690 u20 20),(R Z6164 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3753,Z7022,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4289,Z7301,(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R (R Z5258 u102 102) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,(R Z5704 u127 127),Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z6426,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4734 u12 12) u78 78),(R Z7619 u108 108),(R u1 Z389 1)⟩,⟨(R u92 Z1372 92),Z5397,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2295,(R (R Z5785 u106 106) u127 127),Z2295,Z2295⟩,⟨Z3323,(R Z6666 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4875 u12 12) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5501,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),Z5994,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R Z6870 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R (R Z4990 u78 78) u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1818,(R Z5600 u102 102),Z1818,Z1818⟩,⟨Z2767,Z6224,Z2767,Z2767⟩,⟨Z3822,Z7057,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4396,Z7345,(R u84 Z179 84)⟩,⟨(R u84 Z1213 84),(R Z5309 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2080 u102 102),(R (R Z5724 u102 102) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z457,(R (R (R Z4750 u12 12) u78 78) u127 127),(R Z7682 u108 108),Z457⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5422,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5831 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3372,Z6708,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4900 u12 12) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z5519,Z1656,Z1656⟩,⟨(R Z2584 u58 58),Z6036,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3608,(R Z6897 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5012 u78 78) u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨Z2833,Z6276,Z2833,Z2833⟩,⟨Z3860,(R Z7141 u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4068 u78 78),Z7202,(R u1 Z15 1)⟩,⟨Z1075,(R (R Z5041 u78 78) u127 127),Z1075,Z1075⟩,⟨Z1937,(R Z5660 u102 102),Z1937,Z1937⟩,⟨(R Z2876 u127 127),(R Z6334 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4535 u102 102),Z7428,(R Z294 u78 78)⟩,⟨(R u121 Z1268 121),Z5354,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2149 46),(R (R Z5751 u102 102) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6524,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4828 u12 12) u106 106),(R (R Z7813 u108 108) u116 116),(R (R Z540 u67 67) u79 79)⟩,⟨Z1496,(R (R Z5454 u102 102) u106 106),Z1496,Z1496⟩,⟨Z2423,Z5860,Z2423,Z2423⟩,⟨Z3441,Z6752,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4951 u78 78) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z5551,Z1723,Z1723⟩,⟨(R Z2661 u116 116),Z6100,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3691,Z6953,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4109 u78 78),Z7247,(R u1 Z36 1)⟩,⟨Z1116,Z5222,Z1116,Z1116⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5679 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2930 u116 116),(R Z6386 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4648 u127 127),(R Z7535 u108 108),(R u71 Z361 71)⟩,⟨Z1339,(R Z5374 u106 106),Z1339,Z1339⟩,⟨Z2244,(R Z5772 u106 106),Z2244,Z2244⟩,⟨(R (R Z3235 u61 61) u64 64),Z6600,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4861 u12 12) u106 106),Z602,Z602⟩,⟨Z1563,Z5485,Z1563,Z1563⟩,⟨(R u46 Z2465 46),Z5964,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3506,(R Z6789 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z885 u20 20),(R Z4974 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1794 99),Z5581,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2735,Z6176,Z2735,Z2735⟩,⟨Z3775,(R (R Z7032 u108 108) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R Z7316 u108 108),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z5271 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u8 8),(R (R Z5708 u102 102) u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2960 121),(R Z6436 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4738 u12 12) u78 78),(R Z7627 u108 108),(R u65 Z415 65)⟩,⟨(R u92 Z1377 92),Z5406,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u46 Z2302 46),Z5796,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3327,Z6680,Z3327,Z3327⟩⟩,⟨⟨Z657,(R Z4884 u12 12),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5505 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6008,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,(R (R Z6879 u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z947 84),(R Z4997 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1832,(R Z5608 u106 106),Z1832,Z1832⟩,⟨(R u126 Z2800 126),Z6234,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3826,Z7073,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4407,Z7362,(R u84 Z187 84)⟩,⟨(R u84 Z1220 84),Z5323,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),(R (R Z5731 u102 102) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6480 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4776 u12 12),(R Z7708 u108 108),(R Z464 u12 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5427,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5837 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3382,Z6714,Z3382,Z3382⟩⟩,⟨⟨Z774,(R Z4925 u78 78),Z774,Z774⟩,⟨(R u1 Z1677 1),Z5524,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2608 u116 116),Z6044,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z6904,Z3613,Z3613⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5016 u78 78) u106 106),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1888,(R Z5642 u127 127),Z1888,Z1888⟩,⟨(R Z2847 u23 23),(R Z6288 u116 116),(R Z2847 u23 23),(R Z2847 u23 23)⟩,⟨Z3866,(R Z7159 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4079 u78 78) u102 102),Z7221,(R u65 Z20 65)⟩,⟨Z1082,(R (R Z5046 u78 78) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5665 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z6348,Z2885,Z2885⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4560 u106 106),Z7455,(R (R Z298 u78 78) u102 102)⟩,⟨(R u121 Z1276 121),Z5360,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5758 u106 106),Z2189,Z2189⟩,⟨(R u126 Z3199 126),Z6532,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z573,(R (R Z4838 u12 12) u102 102),(R Z7837 u108 108),Z573⟩,⟨(R u126 Z1530 126),(R Z5464 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2428,Z5864,Z2428,Z2428⟩,⟨Z3447,(R Z6760 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4956 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z5563,Z1734,Z1734⟩,⟨Z2671,Z6122,Z2671,Z2671⟩,⟨Z3706,(R Z6967 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4197,(R Z7268 u108 108),(R u1 Z40 1)⟩,⟨Z1123,Z5231,Z1123,Z1123⟩,⟨Z2031,(R Z5692 u127 127),Z2031,Z2031⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4681,(R Z7555 u116 116),(R u71 Z365 71)⟩,⟨Z1358,(R Z5378 u106 106),Z1358,Z1358⟩,⟨Z2250,(R Z5777 u106 106),Z2250,Z2250⟩,⟨(R u126 Z3305 126),(R Z6614 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z620,(R (R Z4866 u12 12) u106 106),Z620,Z620⟩,⟨Z1572,Z5489,Z1572,Z1572⟩,⟨Z2490,Z5972,Z2490,Z2490⟩,⟨Z3522,Z6823,Z3522,Z3522⟩⟩,⟨⟨Z897,(R (R Z4981 u78 78) u106 106),Z897,Z897⟩,⟨(R u99 Z1803 99),(R Z5588 u106 106),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6190,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3789,Z7042,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4355,Z7327,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1177,(R (R Z5276 u106 106) u127 127),Z1177,Z1177⟩,⟨Z2064,(R (R Z5712 u102 102) u106 106),Z2064,Z2064⟩,⟨(R u121 Z2964 121),Z6446,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4742 u12 12) u78 78),(R Z7656 u108 108),(R u65 Z424 65)⟩,⟨Z1385,(R Z5411 u127 127),Z1385,Z1385⟩,⟨Z2334,Z5805,Z2334,Z2334⟩,⟨Z3339,Z6688,Z3339,Z3339⟩⟩,⟨⟨(R u46 Z670 46),(R Z4890 u12 12),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u92 Z1637 92),(R Z5510 u102 102),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2542 121),(R Z6016 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6887,Z3572,Z3572⟩⟩,⟨⟨Z958,(R (R Z5004 u78 78) u102 102),Z958,Z958⟩,⟨Z1836,(R Z5615 u106 106),Z1836,Z1836⟩,⟨(R u126 Z2813 126),Z6248,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,(R Z7091 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4440,Z7383,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,Z5334,Z1224,Z1224⟩,⟨(R u57 Z2099 57),(R Z5736 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R Z6488 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4789 u12 12) u106 106),(R Z7721 u116 116),(R Z490 u106 106)⟩,⟨Z1447,(R Z5432 u102 102),Z1447,Z1447⟩,⟨(R u46 Z2370 46),(R Z5842 u127 127),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3388,(R Z6727 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4931 u78 78),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u65 Z1694 65),(R Z5535 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6054,Z2613,Z2613⟩,⟨Z3619,(R Z6913 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5020 u78 78) u106 106) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1897,(R Z5646 u127 127),Z1897,Z1897⟩,⟨(R Z2851 u23 23),Z6298,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3881,Z7166,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4084 u78 78) u106 106),Z7227,(R u65 Z28 65)⟩,⟨Z1103,(R Z5052 u78 78),Z1103,Z1103⟩,⟨(R Z1998 u35 35),(R Z5669 u106 106),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6356,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4572 u106 106),(R Z7475 u108 108),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1288,(R Z5365 u102 102),Z1288,Z1288⟩,⟨(R u99 Z2226 99),(R Z5762 u106 106),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3204 126),Z6584,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4843 u12 12),(R Z7850 u108 108),(R u92 Z578 92)⟩,⟨(R u126 Z1544 126),(R Z5468 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5868 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3472,Z6767,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),(R Z4963 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5572,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2678,Z6150,Z2678,Z2678⟩,⟨Z3727,(R Z6988 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R Z7281 u116 116),(R u1 Z44 1)⟩,⟨Z1127,Z5243,Z1127,Z1127⟩,⟨Z2038,(R Z5697 u127 127),Z2038,Z2038⟩,⟨(R u121 Z2951 121),Z6408,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4716,Z7582,(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),Z5384,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R Z5781 u106 106),Z2259,Z2259⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4870 u12 12),Z644,Z644⟩,⟨Z1590,Z5496,Z1590,Z1590⟩,⟨(R (R Z2503 u108 108) u110 110),Z5980,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3530,Z6850,Z3530,Z3530⟩⟩,⟨⟨(R u84 Z905 84),(R Z4986 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5592,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2758,Z6202,Z2758,Z2758⟩,⟨Z3801,(R Z7049 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4376,Z7335,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5301,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2076,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2076,Z2076⟩,⟨Z3018,Z6458,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4746 u12 12) u78 78),(R Z7674 u108 108),(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5415,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2345 u110 110),Z5819,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3353,(R Z6698 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4895 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,Z5515,Z1642,Z1642⟩,⟨Z2560,Z6026,Z2560,Z2560⟩,⟨Z3589,Z6892,Z3589,Z3589⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5008 u78 78) u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u99 Z1848 99),Z5628,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2827,Z6262,Z2827,Z2827⟩,⟨Z3841,(R Z7114 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4476 u106 106),Z7391,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1228,Z5340,Z1228,Z1228⟩,⟨(R u121 Z2123 121),(R Z5741 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6500,Z3071,Z3071⟩⟩,⟨⟨(R Z514 u12 12),(R Z4796 u12 12),(R Z7772 u108 108),(R Z514 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5438,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z5848,Z2407,Z2407⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4938 u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5541 u102 102) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2631,Z6068,Z2631,Z2631⟩,⟨Z3635,Z6921,Z3635,Z3635⟩⟩,⟨⟨Z1053,(R Z5027 u78 78),Z1053,Z1053⟩,⟨(R Z1921 u102 102),Z5650,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2857,Z6306,Z2857,Z2857⟩,⟨(R (R Z3976 u12 12) u78 78),Z7177,(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37371 ok37371)
