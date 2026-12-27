import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37385 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 999917874464931860) (lf 90117)) (node (lf 53330676293649) (lf 9371900838335818137628) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026937276696404100) (lf 9150611991234194735176) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500738601) (lf 134702925938750) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731907717) (lf 10470121500) (lf 7305703374689027883040) (lf 9731907717)) (node (lf 57727112241161) (lf 981901273039798312) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 9372062998708729348180) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 5903651732698609958920) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252833928) (lf 105562176667712) (lf 7674737338654227218470) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 9371900847131911159852) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 134704671031304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 882780300735184904) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1144034160575987723) (lf 972891881875308612) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 8412616123096857378880) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961569) (lf 118757591572506) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195179) (lf 972870987395973132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3441003) (lf 972870988067061782) (lf 1204359)) (node (lf 15101075617) (lf 9150620974244193681436) (lf 15101075617) (lf 15101075617)) (node (lf 1035937878814244998) (lf 15301640278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411962059) (lf 1103512764146368586) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9887652990688889487364) (lf 9060122664) (lf 891800694129475616) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 1035951066443415592) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 1144040757645852758) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 704523) (lf 891806191687614506) (lf 46732801187861)) (node (lf 12953460881) (lf 9371954890327439704108) (lf 12953460881) (lf 12953460881)) (node (lf 6510321755) (lf 891789700288266252) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 774704900767809564) (lf 936859780147445834) (lf 15944730714125)) (node (lf 175926223028272) (lf 8486457142587358347328) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1103473179177041956) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 909804097522712588) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 909809595080851478) (lf 2483134469)) (node (lf 1351717) (lf 119852807651368) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023240) (lf 126459138850916) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826438291535) (lf 6493884492663606050824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 123151745089547) (lf 8191147092427720228900) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 981879282806980652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 9371999951612480929882) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 747672311913824264) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671546515) (lf 16644137080) (lf 936845486496284720) (lf 10671546515)) (node (lf 16577257623) (lf 1144024264971190324) (lf 16577257623) (lf 16577257623)) (node (lf 53332690001999) (lf 1103490770289606676) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 7231799293808627335180) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 8412490002516081475612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 9150639008433912496192) (lf 1597507) (lf 1597507)) (node (lf 134155788370116) (lf 1103489671985922086) (lf 134155788370116) (lf 134155788370116)) (node (lf 3260743) (lf 6051252713483388846100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3506559) (lf 101165405372442) (lf 73735)) (node (lf 1026915284114751620) (lf 109956934729768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211803272) (lf 8265123246295321624660) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1949872) (lf 972858892499451912) (lf 1949872) (lf 1949872))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 828755801064947750) (lf 2214731785)) (node (lf 4228259887) (lf 9371846803936382615596) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 134701181263908) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089087) (lf 855785093397463048) (lf 2089087) (lf 2089087))) (node (node (lf 14563942549) (lf 123154362794070) (lf 999907981276201030) (lf 14563942549)) (node (lf 104466222497946) (lf 136347495612468) (lf 104466222497946) (lf 104466222497946)) (node (lf 139653010940062) (lf 1103490770423824406) (lf 139653010940062) (lf 139653010940062)) (node (lf 3490077) (lf 7231844329804901122060) (lf 3490077) (lf 3490077))) (node (node (lf 10805829787) (lf 9150449837458353291292) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 981894675970048072) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 134704671359024) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 972874286467776532) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 6125039690877872898070) (lf 155659)) (node (lf 10805829789) (lf 1053928081825906716) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 9150639012831959007304) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 134704671522884) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 981870490002604060) (lf 891813892027105312) (lf 1138699)) (node (lf 57727649128457) (lf 1053958868151468072) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 1117012562409111638) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 6051252706886319079432) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 109960223178824) (lf 972891879862042662) (lf 1812127763)) (node (lf 35737416622125) (lf 1053936877918928940) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733439179) (lf 1103512759717183496) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 891787499989942280) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 1144037459715145824) (lf 1071975471724216388) (lf 120407194837147)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 1103475377931894816) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440941) (lf 792710507210866700) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3285391) (lf 972874286601994262) (lf 1335435)) (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 17046683734) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 134705074339934) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 95118293049477) (lf 327687) (lf 118757994070048) (lf 95118293049477)) (node (lf 1417261) (lf 1035953265466703912) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8412724223781565628506) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 7674584199774221926408) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 15033171979) (lf 999892582744703018) (lf 14295408787)) (node (lf 1387172460461703204) (lf 9371999926323713490988) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321693) (lf 1103503963892465676) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 85767678656540) (lf 999913473465630800) (lf 10478164982626875817996)) (node (lf 106115691421881) (lf 981890277923536960) (lf 106115691421881) (lf 106115691421881)) (node (lf 8634112179769926238370) (lf 1103486373316771876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 999917873928060940) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 118757322981398) (lf 9463472261)) (node (lf 55528357437477) (lf 139646432870440) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013063) (lf 128658296356966) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943847) (lf 7674476113383164837896) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433745) (lf 128652189450280) (lf 891813892295540772) (lf 1433745)) (node (lf 103915460059301) (lf 1116987273641361452) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307415701) (lf 9371972933313251541088) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905573990584) (lf 7674611221371986198536) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10805764245) (lf 116557292945492) (lf 1071953475720249392) (lf 10805764245)) (node (lf 135252279607446) (lf 15033172020) (lf 135252279607446) (lf 135252279607446)) (node (lf 52232909938767) (lf 118757188919316) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 6051225687487578062860) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615890572) (lf 900805692213329948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 119860189937736) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 134701315325990) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 7231844334202947633172) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 105562176487435) (lf 118757591416858) (lf 1122439)) (node (lf 10847144904496058220550) (lf 1117002666804314152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 6051207670890045292552) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 116557292929076) (lf 7010555472807673069606) (lf 5436088337)) (node (lf 7449468971) (lf 123156845821996) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 1103464381204840456) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529086) (lf 118759604944904) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458889) (lf 136348502523990) (lf 118761215950928) (lf 12416458889)) (node (lf 1548461) (lf 1053962166686400564) (lf 1548461) (lf 1548461)) (node (lf 53332689952801) (lf 134700241584150) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 720652913172807692) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 9150485866255372320796) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 1053952271081717832) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 134703329247300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 101165002719252) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 8191075027137100775446) (lf 548883)) (node (lf 123708011454623) (lf 8412724189696705167388) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 123159530176596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 1103512763743715396) (lf 1925227) (lf 1925227))) (node (node (lf 614411) (lf 1053928083772227612) (lf 101165808025632) (lf 614411)) (node (lf 10994466657705893576714) (lf 126450683002920) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1513254010252492816) (lf 1053965465221333078) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958565) (lf 828750301493461000) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1117002667811340360) (lf 999890383721447462) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 8412697176895033917484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 1103469879031496716) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 8191291192222633558024) (lf 3416479) (lf 3416479))) (node (node (lf 10671579283) (lf 1053967666459263076) (lf 972891882009526342) (lf 10671579283)) (node (lf 1564831) (lf 125357211287616) (lf 1564831) (lf 1564831)) (node (lf 6913040483) (lf 1103489671583268896) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 101164465848332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3359091) (lf 101165136936982) (lf 1597603)) (node (lf 6644097059) (lf 1008900880973791272) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 128657491050586) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 134705073422430) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 774704907479523466) (lf 116557292929064) (lf 7674593222366639472676) (lf 774704907479523466)) (node (lf 59926403964941) (lf 1117019159478976552) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 9371954915616207143002) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 6494001586253917896712) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 15301959780) (lf 101166881767472) (lf 14295408773)) (node (lf 12819308711) (lf 1116998268757737524) (lf 12819308711) (lf 12819308711)) (node (lf 14832853149) (lf 1103469879568367636) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682651) (lf 1035913683047612444) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557171377) (lf 8412697187890150195264) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 1103496268921569316) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 675621314945531924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 6272613645666841002010) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 105558888153128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455598217) (lf 139653681234026) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911023) (lf 5682263782215928414216) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 139646432772107) (lf 7674737337554715590692) (lf 1433735)) (node (lf 103915728511117) (lf 8633941012189639344172) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 9371999954911015813216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 7010555456314998652936) (lf 1007725) (lf 1007725))) (node (node (lf 10805764233) (lf 1035944471856726100) (lf 104465953521726) (lf 10805764233)) (node (lf 2039993) (lf 16643981364) (lf 2039993) (lf 2039993)) (node (lf 105785658228184424395685918) (lf 1103469879702585366) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 7231817308207136849932) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 1026906483658752028) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 128656283091016) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 1103489672254357546) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 720657311219318804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 136348502523915) (lf 6494001599448057430048) (lf 1122313)) (node (lf 15503515811) (lf 14630469672) (lf 15503515811) (lf 15503515811)) (node (lf 128657491845258) (lf 8486529211176512684116) (lf 128657491845258) (lf 128657491845258)) (node (lf 1007715) (lf 828744803935240200) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 125353654517812) (lf 855785095410728998) (lf 11879456909)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 1103473177297993736) (lf 15101272265) (lf 15101272265)) (node (lf 140204310388927) (lf 7305766411889671651336) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828750302433935496) (lf 1008926172627337306) (lf 122058139566174) (lf 828750302433935496)) (node (lf 12684992669) (lf 1053967664244621364) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323032608) (lf 1103473178505953306) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162407) (lf 6494001588452941152268) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 9150566955237920948296) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 134705074077790) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 882786897804951572) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 7674593214670058078230) (lf 1138821)) (node (lf 123705863938193) (lf 8634103132980131954716) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133265261609034) (lf 134703462809670) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1663115) (lf 1144000076319801372) (lf 7305793446681575456800) (lf 1663115)) (node (lf 129204361732267) (lf 1008926169741606952) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399313) (lf 1053967664244621398) (lf 14027399313) (lf 14027399313)) (node (lf 2007269) (lf 7674566185375712411656) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 14228185172) (lf 891813892698193962) (lf 14161240211)) (node (lf 12953460911) (lf 9371927868729675431980) (lf 12953460911) (lf 12953460911)) (node (lf 999920078253801626) (lf 134702523580428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 1071975467697684488) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 1117019160754192486) (lf 118760544206918) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 139650862661696) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 134704671227936) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 882782499758440460) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 7674737329858134196246) (lf 1409359877)) (node (lf 11476983971) (lf 105557411659816) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 126458870415456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 119855827861544) (lf 765702103586127908) (lf 647185)) (node (lf 59926403915789) (lf 1144050653250650152) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 8634112174264247173210) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 7305658325498614562824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1252017190627065862) (lf 15704612970) (lf 972886382974910512) (lf 1252017190627065862)) (node (lf 16577405095) (lf 1008916274136809524) (lf 16577405095) (lf 16577405095)) (node (lf 1008927827197329564) (lf 1103478675661520916) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326223) (lf 972858892767887372) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 774704901304713244) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118384) (lf 9371954901322555981888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678058756990325784612) (lf 134701181108260) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227973) (lf 828747003763834900) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7453205266386399789082) (lf 13221666949)) (node (lf 94569074278532) (lf 1116998268757737512) (lf 94569074278532) (lf 94569074278532)) (node (lf 7969930299079227113608) (lf 1026937269984608340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452463) (lf 828743704423596040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957193) (lf 94567060389932) (lf 999917875538673700) (lf 1140957193)) (node (lf 846773498580074636) (lf 8265042159511796252716) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 9371999957110039068772) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 972874285662470152) (lf 2007261) (lf 2007261))) (node (node (lf 14563860617) (lf 1144030862645379156) (lf 999906881764573252) (lf 14563860617)) (node (lf 12684976283) (lf 1144030862041055284) (lf 12684976283) (lf 12684976283)) (node (lf 140202699612319) (lf 1103478675795738646) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293467) (lf 6051252709085342334988) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8412670170690432434248) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 1103512761998884906) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260753) (lf 972868788909555732) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205138888510980100) (lf 85770967089180) (lf 747685506053357600) (lf 9740205138888510980100)) (node (lf 22542605918217) (lf 15704342568) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 972859992011096072) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 139646432870411) (lf 999900283486847014) (lf 14026940553)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 1103489669972656136) (lf 1794139) (lf 1794139)) (node (lf 140204243271870) (lf 7305793433487435923464) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 972878685320429704) (lf 1053962168632688730) (lf 118760007335998) (lf 972878685320429704)) (node (lf 1432179870104141854) (lf 1117021358502264884) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123710025179345) (lf 1103489671180615706) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 972868788372684812) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749213) (lf 136349911810076) (lf 35736342749213) (lf 35736342749213)) (node (lf 954873085387358340) (lf 8634085142770878251080) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755017) (lf 1103490773108179006) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 891794097059708948) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 118757188763668) (lf 155653)) (node (lf 10625612834976808796176) (lf 981870486714236956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 9371972920119112007752) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 1103490773510832196) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13490004101) (lf 954848891969896476) (lf 792721502327144480) (lf 13490004101)) (node (lf 26940786647049) (lf 1008922871206674472) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1026940568519524438) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7231817306008113594376) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 1116998269764829248) (lf 972886382303821862) (lf 1204243)) (node (lf 16040583343) (lf 981879282807259180) (lf 16040583343) (lf 16040583343)) (node (lf 104576584816600607743361050) (lf 118756383612936) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 1035951068658057312) (lf 936856481612562500) (lf 10404368998033136959498)) (node (lf 12953575583) (lf 8486403099391829803072) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 134700510019610) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244331) (lf 765688909446594572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3457387) (lf 8191120063133374562326) (lf 1335431)) (node (lf 123708011454609) (lf 9150638988642703196188) (lf 123708011454609) (lf 123708011454609)) (node (lf 126457260597382) (lf 15435874390) (lf 126457260597382) (lf 126457260597382)) (node (lf 131407411962027) (lf 134704671621200) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652997286160605194) (lf 3489988619) (lf 909815092638990368) (lf 9887652997286160605194)) (node (lf 15772016811) (lf 1053965465221333032) (lf 15772016811) (lf 15772016811)) (node (lf 6107603027) (lf 1117021358502264918) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 6493992579054663139336) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 14630469643) (lf 909820590197129258) (lf 46732801122309)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869909) (lf 1103492968776024076) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 5903624713299868942348) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 85765396955164) (lf 999917878088810570) (lf 18143888187405)) (node (lf 175926223028256) (lf 8634031095177303195712) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8191291194421656813580) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 972891878788300822) (lf 4630618117)) (node (lf 29139809902627) (lf 123151745187880) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912455614661) (lf 128658162139236) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 828739306377019400) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 125353654517800) (lf 792723701350400036) (lf 1187979)) (node (lf 11068532859376786243596) (lf 1008900880973856812) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112149942421) (lf 9372063002007264231514) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437720) (lf 6494019600652427411464) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237139) (lf 17046683655) (lf 999917876343980080) (lf 1237139)) (node (lf 104465954029718) (lf 14227767348) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701911) (lf 1103492969312894996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293461) (lf 7305586270103599759372) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939732) (lf 8486276978811053899804) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 9372062987713613070400) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 1103490771497566246) (lf 134155788370084) (lf 134155788370084)) (node (lf 3293511) (lf 6125039689778361270292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3539327) (lf 7674737332057157451802) (lf 188423)) (node (lf 125355869642884) (lf 1026930672914726952) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 8634058127770183745620) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 8191020976244990836744) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473609) (lf 109960223064116) (lf 8191120071929467584550) (lf 3288473609)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038389123694614) (lf 16443441275) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975227999) (lf 882806691161735176) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416360585) (lf 125353654517846) (lf 108864000032838) (lf 12416360585)) (node (lf 12617859226) (lf 139646433148980) (lf 12617859226) (lf 12617859226)) (node (lf 139652943790238) (lf 1103496267982045206) (lf 139652943790238) (lf 139652943790238)) (node (lf 3522845) (lf 7305631306099873546252) (lf 3522845) (lf 3522845))) (node (node (lf 10805829783) (lf 109961632350236) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1008916274136924232) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1103503966308384816) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 8191147083631627206676) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 6272613643467817746454) (lf 286731)) (node (lf 123705863954589) (lf 1116978477548617756) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 9372062992111659581512) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751456828358694338600) (lf 118760410144836) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 106507) (lf 1026906486276390940) (lf 936849888300892192) (lf 106507)) (node (lf 10920940892388331929636) (lf 1117009263874179112) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 53331750412361) (lf 1144034160575987798) (lf 53331750412361) (lf 53331750412361)) (node (lf 135256306630866) (lf 6125039683181291503624) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 5570224147) (lf 1026930672914726923) (lf 936839988938145830) (lf 5570224147)) (node (lf 35737416622121) (lf 1116987273641639980) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 8781541966586139164680) (lf 3260675) (lf 3260675))) (node (node (lf 10537361555) (lf 1144037459110920203) (lf 999906876395864132) (lf 10537361555)) (node (lf 17114341567) (lf 12885606464) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 1103478676466827296) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 891813890684928012) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3309935) (lf 792716004769005590) (lf 1597579)) (node (lf 2885984291) (lf 954857684640038952) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 123159932829786) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 16443441256) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 6346382602072256233604) (lf 1105960) (lf 6494001601647080685604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1053967664244621352) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 8486511200076538052698) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 8191093033839028895752) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670547) (lf 15033524320) (lf 855785096081817648) (lf 117108525670547)) (node (lf 1387172460461703188) (lf 9372062976718496792620) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 134699570495500) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 6493920523659648335884) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 981870486713860124) (lf 122060287049822) (lf 10478164980977407000588)) (node (lf 106115691421857) (lf 1026926274868330560) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1103489671851704356) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 118756651892748) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 999881587628425238) (lf 10000343173)) (node (lf 55528894308389) (lf 900825483422728232) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 136354877866086) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 972854494452875272) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302667) (lf 136348502523944) (lf 118759605174308) (lf 1302667)) (node (lf 95119232770189) (lf 1144008871808237612) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 9150621011627589025888) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 972870987127537672) (lf 1040507) (lf 1040507))) (node (node (lf 10134659209) (lf 116557561380948) (lf 891817192172601406) (lf 10134659209)) (node (lf 135252682260630) (lf 15301640244) (lf 135252682260630) (lf 135252682260630)) (node (lf 69825364451415) (lf 1103503964429336596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 6125012663782550487052) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 10469408796) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 123158724870216) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1103512761730449446) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 7305631310497920057364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 1105931) (lf 6125057710773940551712) (lf 1237127)) (node (lf 10847144907794660253702) (lf 1144024264971190312) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314768067) (lf 8634085149367948017748) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 6124994647185017716744) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 9060401204) (lf 7305703377987562766374) (lf 5436219409)) (node (lf 4228243495) (lf 125355869110316) (lf 4228243495) (lf 4228243495)) (node (lf 14564368585) (lf 1103466580228128776) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 999900281473581064) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942537) (lf 136348770959446) (lf 114361558171728) (lf 14563942537)) (node (lf 1548445) (lf 1117012562409111604) (lf 1548445) (lf 1548445)) (node (lf 1585320401457348688) (lf 1103512760656707606) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277089) (lf 7674584201973245181964) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 8265123239698251857992) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 134703463465030) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408215) (lf 7305766418486741418004) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 720658410730946582) (lf 548899)) (node (lf 10805813393) (lf 8634085118581622439964) (lf 10805813393) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 1103496271203270726) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155211) (lf 1053928081825431563) (lf 1071957877122252832) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 128649974693928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 1117015860944044118) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 7010483398720960593928) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 1117002668079775816) (lf 7305703380186586021930) (lf 14161191059)) (node (lf 11215908654132681310224) (lf 8486484153190006341676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410684874907) (lf 1103472078054785036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 936823496263729160) (lf 3449251) (lf 3449251))) (node (node (lf 120407194820755) (lf 1144039658134208523) (lf 8191291226307494019142) (lf 120407194820755)) (node (lf 2089151) (lf 126456722931776) (lf 2089151) (lf 2089151)) (node (lf 7181475939) (lf 1103490771094913056) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 7305766414088694906892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 8191210135125922136086) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1053936877918584872) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 136354072559706) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 134706147213416) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907278172292) (lf 116557561364520) (lf 8191102056431446442020) (lf 774704907278172292)) (node (lf 26941055082509) (lf 1144040757645852712) (lf 26941055082509) (lf 26941055082509)) (node (lf 981901281160872082) (lf 8634103167064992415834) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089207) (lf 828753600028393480) (lf 2089207) (lf 2089207))) (node (node (lf 117108525670533) (lf 15436144742) (lf 7305766433879904206896) (lf 117108525670533)) (node (lf 12819308695) (lf 13422362676) (lf 12819308695) (lf 12819308695)) (node (lf 15101305045) (lf 1103472078591655956) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7305577262904345001996) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1053928081825529884) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 8634058116775067467840) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162274341) (lf 134704671260708) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 6051225691885624573972) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 828750302701420570) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1026926274868150312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 139654620758136) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718383) (lf 5903624711100845686792) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 11543830572) (lf 972886382169604132) (lf 1433759)) (node (lf 846773498580123812) (lf 9150449846254446313516) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002017000365523092) (lf 9372063005305799114848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007709) (lf 7231916385199915925512) (lf 1007709) (lf 1007709))) (node (node (lf 12416458903) (lf 1053958868151468043) (lf 891820490707484740) (lf 12416458903)) (node (lf 16711688377) (lf 17046683700) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 1103472078725873686) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 7305604284502109274124) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 1035913683047710748) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 136352864600136) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1103490771766001706) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 738671709728833556) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134925950981) (lf 85770966990876) (lf 828753601639006240) (lf 40134925950981)) (node (lf 15503581351) (lf 15033172008) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173196812426) (lf 8634103163766457532500) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007699) (lf 7231799291609604079624) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 128652189450292) (lf 891813892429758502) (lf 14026940557)) (node (lf 11879702695) (lf 139649520484396) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 1103475376321282056) (lf 16711950553) (lf 16711950553)) (node (lf 140204310257855) (lf 7674701293364533772296) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972865490509791368) (lf 1026940571136852058) (lf 972885284402790462) (lf 972865490509791368)) (node (lf 1564735) (lf 1117018059967332404) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 1103475377529241626) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211559) (lf 828753600296828940) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 9371927884122838220872) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 16443179112) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 7674737328758622568468) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 972868789043773462) (lf 1204357)) (node (lf 123708011454621) (lf 9150611967044938924060) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 139652204838996) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609002) (lf 1103512763877933126) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155085) (lf 1144000076588236828) (lf 882793494874718240) (lf 1155085)) (node (lf 11611234467) (lf 1117012562409111592) (lf 11611234467) (lf 11611234467)) (node (lf 15101206673) (lf 1117018059967332438) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 972865489569316872) (lf 2007253) (lf 2007253))) (node (node (lf 945840594210685075) (lf 14227767307) (lf 101166479114282) (lf 945840594210685075)) (node (lf 106114751766673) (lf 8412724198492798189612) (lf 106114751766673) (lf 106114751766673)) (node (lf 990912328639266970) (lf 1103486371706159116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 999873891047030792) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1144042956669141003) (lf 1071975471858434118) (lf 1286173)) (node (lf 17114325151) (lf 8043735284817523802176) (lf 17114325151) (lf 17114325151)) (node (lf 15369789635) (lf 1103503965234642976) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7674737324360576057356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 972886381230080022) (lf 2483101701)) (node (lf 15235080355) (lf 109955995041832) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 128657893703776) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324327) (lf 5903588682303826657288) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 119852807553035) (lf 828759099465662500) (lf 385055)) (node (lf 11068262641749675245580) (lf 11543150636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308438262509879316) (lf 9150621008329054142554) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 7674593206973476683784) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777031044682629126) (lf 16643981319) (lf 8191246178216592326704) (lf 10256777031044682629126)) (node (lf 16577405079) (lf 1026930672914726964) (lf 16577405079) (lf 16577405079)) (node (lf 1826911) (lf 134702523645972) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8191020978444014092300) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 7379472334386467536924) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 8634103152771341254720) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076771388835266596) (lf 1103512761596231716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 7231817312605183361044) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 720660609754202138) (lf 13221798021)) (node (lf 125355869642914) (lf 1144019866924613672) (lf 125355869642914) (lf 125355869642914)) (node (lf 936859236700815496) (lf 1035944469373567060) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 7231790284410349322248) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2214731789) (lf 981879285827190828) (lf 118758262505508) (lf 2214731789)) (node (lf 1433647) (lf 8412616112101741101100) (lf 1433647) (lf 1433647)) (node (lf 65427317907479) (lf 9372063007504822370404) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007229) (lf 8191147077034557440008) (lf 2007229) (lf 2007229))) (node (node (lf 14564139159) (lf 1144030862913814612) (lf 107764488405060) (lf 14564139159)) (node (lf 12819194011) (lf 119852807929908) (lf 12819194011) (lf 12819194011)) (node (lf 139653010940122) (lf 134702523662358) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326235) (lf 6125039685380314759180) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 7822284264148849655836) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8486457146985404858440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 134702523875376) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 8191102047635353419796) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605864921497911300) (lf 10469212167) (lf 828755800662294560) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 16643981352) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 9371981933915436531796) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 8191029983444245594120) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 12886007872) (lf 101166210678822) (lf 11879587985)) (node (lf 12819226795) (lf 8412670155297269645356) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 1103490769484300296) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243140798) (lf 7674728314962298044424) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 972878685320413320) (lf 1053962166686400523) (lf 7674737355146901635140) (lf 972878685320413320)) (node (lf 11732696719620923834398) (lf 1144042956669141044) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025179297) (lf 1103490770692259866) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 8191102043237306908684) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293663) (lf 139648446742556) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026930679425286276) (lf 9150593976835685220424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 134704671473726) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 909808495569223700) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 999880488116797460) (lf 286725)) (node (lf 10625756950164884652048) (lf 1008892084881113116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 9150620998433449492552) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500509225) (lf 1103492972534120516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13490069641) (lf 85770967367708) (lf 855785095008075808) (lf 13490069641)) (node (lf 57727649128485) (lf 1026937269984591912) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 1035947767908483158) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7674539163777948139528) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1144019867529101376) (lf 8191246172719034187814) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1008900880974135340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610379350219) (lf 1103503963624030216) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 972886380290555912) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 1053965465221333003) (lf 999917877686157380) (lf 87421711769747)) (node (lf 17114341567) (lf 8633977051981774651456) (lf 17114341567) (lf 17114341567)) (node (lf 123709622460577) (lf 1103472079396962336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 7305703363693911605260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3162479) (lf 765694407004733462) (lf 1597575)) (node (lf 8265006124671624773776) (lf 9372062967922403770396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457193447558) (lf 15704342614) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411765419) (lf 118761215451216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652997285959254020) (lf 9328558120) (lf 936836690403262496) (lf 9887652997285959254020)) (node (lf 15771984035) (lf 1117015860944044072) (lf 15771984035) (lf 15771984035)) (node (lf 6107619411) (lf 1144042956669141078) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 828752500516749320) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046450943836164) (lf 14630871130) (lf 936842187961401386) (lf 10182981046450943836164)) (node (lf 3557187619) (lf 9371972904725949218860) (lf 3557187619) (lf 3557187619)) (node (lf 6241869853) (lf 1103496267310956556) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 6051198665889813790732) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521677) (lf 900805692213231644) (lf 118760812642378) (lf 51129505521677)) (node (lf 1441187619047604256) (lf 9150539929242110165056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 134702523777060) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 936825695286984716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 936831192845123606) (lf 4630683653)) (node (lf 55528088969251) (lf 125351036878888) (lf 55528088969251) (lf 55528088969251)) (node (lf 119310502125765) (lf 136354743648356) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538449985582) (lf 7231754255613330292744) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187975) (lf 126452897726504) (lf 8781442902787499622436) (lf 1187975)) (node (lf 97318390292645) (lf 1026915279751774252) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 8634103170363527299168) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437688) (lf 7231889363602151653384) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302679) (lf 17046683659) (lf 118759067811888) (lf 1302679)) (node (lf 135252682408102) (lf 704564) (lf 135252682408102) (lf 135252682408102)) (node (lf 53332690001951) (lf 1103496267847827476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 972859992279531532) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939724) (lf 9150359765465805717532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 1103492970520854566) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 6272613642368306118676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 85770966892555) (lf 891797395594592282) (lf 319495)) (node (lf 10846892702916925472774) (lf 1035937872303685672) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973613744) (lf 666607518621007880) (lf 15973613744) (lf 15973613744))) (node (node (lf 5435957257) (lf 425995) (lf 765703203097755686) (lf 5435957257)) (node (lf 3154468903) (lf 11543429164) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493385) (lf 1103458883646619656) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563844233) (lf 126452897726550) (lf 118760813297738) (lf 14563844233)) (node (lf 12752076954) (lf 1008926169741606964) (lf 12752076954) (lf 12752076954)) (node (lf 1843297) (lf 134704671146006) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7453205258689818394636) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 8412616103305648078876) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 1026930672914841672) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 134701986414640) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 792714905257377812) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 828750302432985110) (lf 548875)) (node (lf 12953329823) (lf 8412697168098940895260) (lf 12953329823) (lf 12953329823)) (node (lf 56630687883331) (lf 14227783764) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196222757367775272) (lf 1103503967650562116) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 221195) (lf 1035913685262712860) (lf 118759605141536) (lf 221195)) (node (lf 10920940892388331913224) (lf 1144030862041055272) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 53331750363153) (lf 1026943867054456918) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 6272613635771236352008) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 1026930675532202056) (lf 999917875672891430) (lf 3422773267)) (node (lf 35737416605737) (lf 1144008871808516140) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 1103464381473275916) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 7674755336560062316552) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 1035953267949748324) (lf 972888583474593862) (lf 120407060603027)) (node (lf 140200686117039) (lf 119859653066816) (lf 140200686117039) (lf 140200686117039)) (node (lf 1013431976446263456) (lf 134702523744288) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522861) (lf 118759604977676) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3342703) (lf 882806692101259286) (lf 1335443)) (node (lf 2886000675) (lf 94563771711528) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 125358956118106) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 14496522344) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 702640716170477700) (lf 327691) (lf 828753601907441700) (lf 702640716170477700)) (node (lf 26941055131661) (lf 1117018059967332392) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 8634085152666482901082) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 738665112659066888) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 15301927012) (lf 891813893100847152) (lf 10537312389)) (node (lf 11363716796102272647188) (lf 12885426228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305051) (lf 1103512759985618956) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 828743704692031500) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875768844) (lf 1008892084880736284) (lf 130856380121192) (lf 10478164982626875768844)) (node (lf 106115691389105) (lf 1116998268757917760) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971973) (lf 1103490771363348516) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 999876090070286348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 6051252716781923729434) (lf 11074084997)) (node (lf 55528894341157) (lf 12885426216) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125705) (lf 139653412798566) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 630578721601978376) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433739) (lf 136348770959400) (lf 101166076461092) (lf 1433739)) (node (lf 103915728511141) (lf 7379562415175108132908) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 9371981940512506298464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007723) (lf 8191120055436793167880) (lf 1007723) (lf 1007723))) (node (node (lf 12416376981) (lf 981901276328181844) (lf 936853188446388286) (lf 12416376981)) (node (lf 1581241) (lf 15435874356) (lf 1581241) (lf 1581241)) (node (lf 69825364451407) (lf 134700107366420) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 981870486713958428) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 125357748158536) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 134702523826218) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 7453205263087864905748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 9060401163) (lf 7305649331493499338784) (lf 1368199)) (node (lf 10847144907794593103878) (lf 14227767336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860392116362) (lf 9150593983432754987092) (lf 119860392116362) (lf 119860392116362)) (node (lf 974931) (lf 6272568599774962565128) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 119855827861556) (lf 8191147093527231856678) (lf 9731940489)) (node (lf 7449468967) (lf 126455380754476) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 1103469878763061256) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544365527102) (lf 101164197412872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14564139169) (lf 139647037456470) (lf 122060287705182) (lf 14564139169)) (node (lf 12953559213) (lf 1144034160575987764) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348640) (lf 1103469879971020826) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195173) (lf 972867688861040652) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 10469687324) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 8412697192288196706376) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 134704134553680) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424599) (lf 7305793440084505690132) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 6125057705276382412822) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 9150593952646429409308) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 126458065109076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930564976683) (lf 134704671539270) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1269899) (lf 1053928084040663068) (lf 7305766425083811184672) (lf 1269899)) (node (lf 10994736874783047434250) (lf 136347495612456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206729) (lf 1144037459110920278) (lf 15101206729) (lf 15101206729)) (node (lf 958517) (lf 7231844327605877866504) (lf 958517) (lf 958517))) (node (node (lf 10403111059) (lf 1144024265575612488) (lf 972874287944171562) (lf 10403111059)) (node (lf 106114751783085) (lf 8634058105779951190060) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867210) (lf 1103473177566429196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 999917873659625480) (lf 3514795) (lf 3514795))) (node (node (lf 14698143899) (lf 1053968765702455398) (lf 936857581124190278) (lf 14698143899)) (node (lf 17114325167) (lf 128655746220096) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 1103492970118201376) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7674701295563557027852) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3252619) (lf 855766399552307222) (lf 1089541)) (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 139652607492186) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 5460866824533992112136) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 9060401192) (lf 747687705076613156) (lf 253969)) (node (lf 59926672416805) (lf 1117021358502264872) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 9150612001129799385178) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 7010510420318724866056) (lf 2023655) (lf 2023655))) (node (node (lf 954848892909928580) (lf 15435874315) (lf 855780693203468336) (lf 954848892909928580)) (node (lf 16577454265) (lf 109956934729780) (lf 16577454265) (lf 16577454265)) (node (lf 15101304989) (lf 1103473178103300116) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 1116978477548240924) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557105825) (lf 9150566950839874437184) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678076773038304280644) (lf 118758262661156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 6125012668180596998164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 7231844337501482516506) (lf 13221601413)) (node (lf 125905692565667) (lf 1035933474257109032) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013001) (lf 981901273039814740) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485287) (lf 6124985639985762959368) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 783713206245867654) (lf 11543085067) (lf 8191246171619522560036) (lf 783713206245867654)) (node (lf 846773498580123788) (lf 109962706092076) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002018649834291348) (lf 9150621013826612281444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 7305703361494888349704) (lf 893021) (lf 893021))) (node (node (lf 14563942551) (lf 1053958870366240852) (lf 936856486981271620) (lf 14563942551)) (node (lf 12819341483) (lf 981901273039798324) (lf 12819341483) (lf 12819341483)) (node (lf 123710025195679) (lf 1103473178237517846) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 1116978477548339228) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 139651399532616) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 134704671309866) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 6494001592850987663380) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926016521) (lf 85771235426332) (lf 7305658338692754096160) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 15301640232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 7305586267904576503816) (lf 1007667) (lf 1007667))) (node (node (lf 10805715081) (lf 136348502523956) (lf 936849888703545382) (lf 10805715081)) (node (lf 12819243183) (lf 954857684774584364) (lf 12819243183) (lf 12819243183)) (node (lf 16711885001) (lf 134702523547656) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 8191210127429340741640) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972878685320429716) (lf 1035947770123173978) (lf 891817186803892286) (lf 972878685320429716)) (node (lf 69823350956079) (lf 1144039658134208564) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025212113) (lf 134702523695130) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 7305658327697637818380) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627843104918) (lf 126454307012636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 8412724213885960978504) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 12349038696) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 972886381095862292) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 8191102048734865047574) (lf 1335429)) (node (lf 12953329809) (lf 9371972895929856196636) (lf 12953329809) (lf 12953329809)) (node (lf 109964519030918) (lf 14630469718) (lf 109964519030918) (lf 109964519030918)) (node (lf 109412288167125515646877738) (lf 134704671572042) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 80999653353768227677749252) (lf 94560953106443) (lf 972886381901168672) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1144034160575987752) (lf 129204227498147) (lf 129204227498147)) (node (lf 123159329702032) (lf 1144039658134208598) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023543) (lf 8191075019440519381000) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 14228217940) (lf 855777394668585002) (lf 1220629)) (node (lf 12953460909) (lf 8634085127377715462188) (lf 12953460909) (lf 12953460909)) (node (lf 999919527894007962) (lf 1103489670241091596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 1071931485487693832) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 1144042957541720170) (lf 999907975907491910) (lf 18143888236565)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 134700912672800) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 8191246158425383026700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8191246163922941165590) (lf 4630585349)) (node (lf 15235113123) (lf 426024) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 136354475212896) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324303) (lf 6124949611188743929864) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 119856096297000) (lf 7305703376888051138596) (lf 647199)) (node (lf 11068532859376786292772) (lf 954857684640104492) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726246480931749908) (lf 9371981937213971415130) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 972868788104249352) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1252047977422446598) (lf 16644104312) (lf 891809490222497840) (lf 1252047977422446598)) (node (lf 12819161239) (lf 1035937872303685684) (lf 12819161239) (lf 12819161239)) (node (lf 53332690034775) (lf 1103486372243030036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 666609717644263436) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682645) (lf 94568469331996) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305052832) (lf 9371972915721065496640) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076773038304034852) (lf 1103475378334548006) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 7305604288900155785236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 765696606027989018) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 13422362664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 1053958868151484500) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040730801) (lf 7305577260705321746440) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288473613) (lf 1026915282369413164) (lf 999889284209819684) (lf 3288473613)) (node (lf 3288719403) (lf 8486403088396713525292) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 9372063008604333998182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1810621) (lf 792708308187611144) (lf 1810621) (lf 1810621))) (node (node (lf 10805747849) (lf 119855827861590) (lf 936857586492899398) (lf 10805747849)) (node (lf 12752224426) (lf 123151745466420) (lf 12752224426) (lf 12752224426)) (node (lf 123160269373598) (lf 1103486372377247766) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391773) (lf 6272613637970259607564) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8634031099575349706824) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 1103489672657010736) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 747678908983590932) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205152082650513412) (lf 10470088732) (lf 7305676353091263610912) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 17046683688) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 9150639019429028773972) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 675614717875765256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 12885426187) (lf 8191210143922015158310) (lf 14027071633)) (node (lf 16040452267) (lf 8634031084182186917932) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 1103492968507588616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203706269886) (lf 972885280778911752) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1269787) (lf 1053962168901124186) (lf 972886384317087812) (lf 1269787)) (node (lf 1432213954964602910) (lf 1144050653250650164) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025113761) (lf 1103496268250480666) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 747674510937079820) (lf 3457321) (lf 3457321))) (node (node (lf 35736342732817) (lf 8634031075386093895708) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 8486529204579442917448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 118760007491646) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375457) (lf 972891878654083092) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 693636812966674454) (lf 548869)) (node (lf 10625756967207516225552) (lf 1026906483659030556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 9371981927318366765128) (lf 56629748359235) (lf 56629748359235)) (node (lf 13282196222757368004680) (lf 1103496271069052996) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900799099506311300) (lf 85771235803164) (lf 882806692772347936) (lf 900799099506311300)) (node (lf 57727112224777) (lf 1035944469373550632) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 1053962166686400598) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 972862191034384392) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 13422878792) (lf 891803992664358950) (lf 1812111379)) (node (lf 1450033) (lf 1026915279752052780) (lf 1450033) (lf 1450033)) (node (lf 122610379350171) (lf 134699302060040) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 8191246156226359771144) (lf 3227907) (lf 3227907))) (node (node (lf 10671595675) (lf 1117015861950873696) (lf 118760409989188) (lf 10671595675)) (node (lf 12953575599) (lf 9150485886046581620800) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 1103473178908606496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391789) (lf 972874285930905612) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3244399) (lf 7231916392896497319958) (lf 1204363)) (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 16643981398) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 134704133898320) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293082253) (lf 105562176487464) (lf 999917875270238240) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 1144037459110920232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 1144050653250650198) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 7305649318299359805448) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 15033491552) (lf 118758665158698) (lf 10537312403)) (node (lf 3557187603) (lf 9150638997438796218412) (lf 3557187603) (lf 3557187603)) (node (lf 6510321749) (lf 134704671064076) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 6124985642184786214924) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875818004) (lf 10469310492) (lf 118761215295568) (lf 10478164982626875818004)) (node (lf 175926222913568) (lf 9371900858127027437632) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 101166076616740) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 8781587004781436207116) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 999917874599149590) (lf 4630814725)) (node (lf 29140078370853) (lf 136347495333928) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 139653278580836) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538181550126) (lf 7305541231908302716936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 126453166161960) (lf 882806693040783396) (lf 1302673)) (node (lf 97318390292621) (lf 1053936877918650412) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 9150612004428334268512) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 7305676339897124077576) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671546515) (lf 17046790270) (lf 999895881279586352) (lf 10671546515)) (node (lf 135252682408086) (lf 14630469684) (lf 135252682408086) (lf 135252682408086)) (node (lf 69825498701903) (lf 134704671129620) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 675616916899020812) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 9371720694350722990108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 13422477384) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 134704671277094) (lf 134155788124324) (lf 134155788124324)) (node (lf 3457353) (lf 828750302298767380) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 9060122635) (lf 936833391868379162) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1053952271081603112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 9371927890719907987540) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1704112) (lf 5903633718300100444168) (lf 1704112) (lf 1704112))) (node (node (lf 3288604689) (lf 1138740) (lf 828759099599880230) (lf 3288604689)) (node (lf 4228243499) (lf 119858310889516) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 1103463281693196296) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544902529118) (lf 936849886690279432) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139157) (lf 136347495612423) (lf 111063023288394) (lf 14564139157)) (node (lf 1581245) (lf 1026940568519524404) (lf 1581245) (lf 1581245)) (node (lf 53332690051105) (lf 1103503964563554326) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 972865489837752332) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 8633977032190565351452) (lf 14966595743) (lf 14966595743)) (node (lf 11953940559313576148996) (lf 1035937872303800392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846534) (lf 134702926594110) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539285) (lf 936849887495585812) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 7305631311597431685142) (lf 286739)) (node (lf 15100813471) (lf 8634058096983858167836) (lf 15100813471) (lf 15100813471)) (node (lf 56630687948871) (lf 119860995244116) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757233557544) (lf 134703328591940) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 352267) (lf 1035913685531148316) (lf 999900283084193824) (lf 352267)) (node (lf 1400875) (lf 125351037157416) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 1035951066443415638) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 6493974564656153624584) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 1035937874786959432) (lf 118758396723238) (lf 10134659219)) (node (lf 35737416605713) (lf 8265123224305089069100) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066907) (lf 1103466580496564236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 972891877848776712) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 1053967664244621323) (lf 909835983359918150) (lf 14698127515)) (node (lf 1564847) (lf 123158187999296) (lf 1564847) (lf 1564847)) (node (lf 1013430876934635680) (lf 1103486373048336416) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178801) (lf 999900281742016524) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3482023) (lf 118759605059606) (lf 1597587)) (node (lf 3422871587) (lf 981879282806915112) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874311) (lf 126458467762266) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207784521898) (lf 130856380227694) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 774698310208405636) (lf 1138728) (lf 7305658340891777351716) (lf 774698310208405636)) (node (lf 24741897609229) (lf 1144039658134208552) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 9150593986731289870426) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 8781388844198808289288) (lf 2040055) (lf 2040055))) (node (node (lf 14295474325) (lf 15301640203) (lf 118759605272624) (lf 14295474325)) (node (lf 1387172460461588500) (lf 1026926274868150324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853205) (lf 1103466581033435156) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 7010429357724455305228) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 1026906483658653724) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 8265123235300205346880) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971941) (lf 1103492970386636836) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 972859992816402452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 6125039693076896153626) (lf 13221568645)) (node (lf 55528894275589) (lf 954868679756480552) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013061) (lf 136355146301546) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718439) (lf 5534689829625983565832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 139647037456424) (lf 882795693897973796) (lf 1302663)) (node (lf 97318390243469) (lf 105564659515436) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 9150639026026098540640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 828759097586614280) (lf 1007707) (lf 1007707))) (node (node (lf 14563860629) (lf 1026937272601968724) (lf 999903583229689918) (lf 14563860629)) (node (lf 16711688377) (lf 15704342580) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1103512760522489876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 828747003226963980) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1008892084880834588) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 126457259802696) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 101166479269930) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293515) (lf 8191075026037589147668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 126452897726475) (lf 738678306798600224) (lf 1630343)) (node (lf 11745419427) (lf 704552) (lf 11745419427) (lf 11745419427)) (node (lf 128656485138570) (lf 9371954912317672259668) (lf 128656485138570) (lf 128656485138570)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 119856096297012) (lf 792724800862027814) (lf 10805715085)) (node (lf 7449600047) (lf 128654404042796) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930377) (lf 1103472077786349576) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310388959) (lf 7231979435594699227144) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139145) (lf 139646433148939) (lf 14497022056) (lf 14564139145)) (node (lf 12953559197) (lf 1026943867054456884) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457250336) (lf 1103472078994309146) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309861) (lf 738667311682322444) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 119857237147676) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 8634058121173113978952) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 16443441336) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490135) (lf 972885281584218132) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 828752501456273430) (lf 1106053)) (node (lf 15100813469) (lf 8486529180390187106332) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848774) (lf 128657088397396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 118760544362566) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 1116978478555529244) (lf 8191210140623480274976) (lf 1400971)) (node (lf 11745468587) (lf 139646433148968) (lf 11745468587) (lf 11745468587)) (node (lf 123709085524113) (lf 1035953265466703958) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 7305631303900850290696) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 1144024264971190283) (lf 792726999885283370) (lf 14161207443)) (node (lf 11879702701) (lf 9150566939844758159404) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253867162) (lf 1103475376589717516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 118756383457288) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 999917877820375110) (lf 14698111123)) (node (lf 17114325151) (lf 136352327729216) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 1103496268653133856) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 855760901994168332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7674728322658879438870) (lf 872488965)) (node (lf 15235063971) (lf 1144008871808172072) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 125359358771296) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 5534653800828964536328) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 5771689995) (lf 972870989006585892) (lf 385041)) (node (lf 59926672416781) (lf 1144042956669141032) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995510293) (lf 9371972930014716657754) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 15704342539) (lf 7674737344151785357360) (lf 1237015)) (node (lf 12416508055) (lf 981894675969933364) (lf 12416508055) (lf 12416508055)) (node (lf 14832803997) (lf 1103475377126588436) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 7674512144379207122956) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 1144000075715117084) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 9150593972437638709312) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 1103503965503078436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 6272586620770541846548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 7305631313796454940698) (lf 11074183301)) (node (lf 125905692565637) (lf 1053947873035026472) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819716) (lf 1008922871206690900) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773485231) (lf 6493920521460625080328) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 11543863340) (lf 936838889426518052) (lf 1187857)) (node (lf 846771849111306380) (lf 900814489246040108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834326425623) (lf 9150639028225121796196) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711434936395595868) (lf 7674638242969750470664) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12416376969) (lf 1117009264881107028) (lf 118760410644548) (lf 12416376969)) (node (lf 12819341467) (lf 1117009263874179124) (lf 12819341467) (lf 12819341467)) (node (lf 140202833862815) (lf 1103475377260806166) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 693631315408535564) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 1144000075715215388) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8265096218100487585864) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 134701583761450) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244369) (lf 7305658332095684329492) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061023700435124228) (lf 774704906874748956) (lf 8191102054232423186464) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 9371972926716181774420) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7674521149379438624776) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 139647037456436) (lf 118759605190694) (lf 11879456905)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454554312) (lf 1103486371437723656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243271902) (lf 855758702970912776) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 972878684649324680) (lf 1035947770391609434) (lf 999917877283504190) (lf 972878684649324680)) (node (lf 69823350956063) (lf 1144040757645852724) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212065) (lf 1103486372645683226) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260711) (lf 7674593209172499939340) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 128653330300956) (lf 1318945) (lf 1318945)) (node (lf 1026937276696404162) (lf 8486511190180933402696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273498665) (lf 1103489673596534846) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 8191246162823429537812) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 7674611229068567592982) (lf 1597573)) (node (lf 15100813457) (lf 8634112140179386712092) (lf 15100813457) (lf 15100813457)) (node (lf 1035937878814244998) (lf 15033172054) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176132714901618730) (lf 134703731245130) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9887580933094851559428) (lf 94567328481320) (lf 8191246169420499304480) (lf 9887580933094851559428)) (node (lf 15772000427) (lf 1026943867054456872) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 1117019159478976598) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 720650714149552136) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 1106006) (lf 7674737340853250474026) (lf 46732801122323)) (node (lf 11879686289) (lf 9150593961442522431532) (lf 11879686289) (lf 11879686289)) (node (lf 1810525) (lf 1103490769752735756) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 1144050653854679160) (lf 8781650087062056714310) (lf 18143888236557)) (node (lf 35738356162593) (lf 8412670166292385923136) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 1103512761327796256) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 891789699013197836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 891795196571336726) (lf 1409392645)) (node (lf 1017906985415508131) (lf 5771788328) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 12101532526851584983048) (lf 139653010145376) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69826438324271) (lf 6272523563778688778248) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647215) (lf 123154362794024) (lf 972874287541518372) (lf 647215)) (node (lf 11068532859376786292748) (lf 94563771777068) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308438262509764628) (lf 9150639022727563657306) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307144808) (lf 8191102041038283653128) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10256777031044682629126) (lf 16643981323) (lf 972891880533131312) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 1117002666804314164) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701915) (lf 1103489670777962516) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 8781316788803793485836) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 774704903586414620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869298094524989600) (lf 9150620994035402981440) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 134702523793446) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 7453178241490100633620) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3473791) (lf 118759605092378) (lf 1105927)) (node (lf 125355399856260) (lf 954873077803057192) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819656) (lf 1117009263874195540) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1949904) (lf 7674512142180183867400) (lf 1949904) (lf 1949904))) (node (node (lf 5435957261) (lf 1035922481624170540) (lf 1071946878650482724) (lf 5435957261)) (node (lf 3288719399) (lf 8633977040986658373676) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 9372063010803357253738) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16376365244) (lf 8781442887394336833544) (lf 16376365244) (lf 16376365244))) (node (node (lf 12416458901) (lf 119856096297046) (lf 118760544862278) (lf 12416458901)) (node (lf 12752224410) (lf 128649974693940) (lf 12752224410) (lf 12752224410)) (node (lf 1144037465621479582) (lf 1103489670912180246) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440925) (lf 828750301761896460) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 8412580074508629049372) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692867) (lf 9150539933640156676168) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 1103490772168654896) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 8191120062033862934548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205152083120300038) (lf 10469212171) (lf 828759099197227040) (lf 9740205152083120300038)) (node (lf 57727649128487) (lf 116554004594728) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 9371999948313946046548) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 8781325793804024987656) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 12886040640) (lf 855775195645329446) (lf 14027202705)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961242) (lf 1103496267042521096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148553160883421374) (lf 8191237149027105013768) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404098780955983101962) (lf 1144034161180262490) (lf 891820485338775620) (lf 10404098780955983101962)) (node (lf 1581247) (lf 109964048269376) (lf 1581247) (lf 1581247)) (node (lf 123709890961617) (lf 134704671178778) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162411) (lf 7305676342096147333132) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 9150539909450900865052) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 8634103157169387765832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 1103503967247908926) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 936830093333495828) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc1ff5315805e006c22883fca627044401953118496471a987c1e301a94c3601883fea61708cc12f53098286046a983c0c70ac54c1617e865a8e6b01a4026808681831cd4060530382ae0d2a980c569171d4bfe07f80d493a7274c050474190521d0297ec215077d1c3603080c100c21c3297dc2a906214be606a80f101f6072297bc7bb0e314bd63a987bca5e70f1c96852f1998232b42a18c86a4930b9492452ef81fe4bb23e6c8470f994bb604b82f101a91cbe03080c10e5e211438c807b000a098a3dfc31f01a91cce060872f0e66211441a87190f7e01e40038410a5d703c49744473813211ca974c06d05e60352973c437091d4b960eb808d25c94b5603092d4a5cb04243c852e3806e0282970c71d0f051c26071847d0e114b7623a8061078e4b7296fc06125bb10c42095231818248c439752db81c6120c2e78708a5b30304399871d00f54b5e2c2849ca5ab001c03c47398e720302969c06102754b4630b8468a3af15a48eb52cf8e3a1f5a384c2890866018438452cd8e5e0302131c26304cd1e963d280c090672134419867ca597018413c803b00ed4b2618e83bca58f1c743c952c58aca1272961c0e104fa0b7c3bc52c180c200f421c8078a57f0e7c18952bd8ad2124a929c6e50c8d1de6030926f0ff21de4132800f000a494a937c0610e421d3493747a58e6a20a43d252bb85520c8a92cc0150182496438247858ff21e1295cc2f70cb51ee641a87b8a56f08d416a47c58f521f124e9c9d301814ad602982cb256708d412c47318e62030292dc0c124b605fa8ebc0c10926475c39752b185ee197a957d29b074d4a0e9418202a55b018406c809d00f24aae38e8728a553042409c52a78a42129429e84fea54b14f46644291811e0a4294ac68f25294a8e18683a6a5430c7412c472d8fb61ea4396441d80de0f2420e529f8f0a1fe4395529d81e20b3c191527d812603c4167927ca53720ec3d746bb8d764a6636b8839109a212a3bec82f0ef91c5638a87e4a52f481c2b652958d3e1aea3f9c84d0fe54a4e18386390cc120ee41e883a8e6f1cdc0605291869a0eea947c4950b1d4a363f7880510c11f7e42687de8dd71a9c2a186ea8e231c4436b485790b2215c91b528b84660962944c2930f03030492c87808eff21143bf5287845a174c1364775906a1dd2941c7690e3b20d438e526580ca09f4941479180c60304932813e88e3026423840af812602ba393c7910e4d4a163c087918f220c42941c03900ed4a064238726a48f491c18847178e2e1baa93fc68f0e2e48da93ec053015549d64238780a4c7019493a49d38e5e211439249c381ba0acc18847719386274c1268a168e1f012402581c68e071dc43bc87030e1e1c643e19262a4f71ccc060470981821cbc39987030e121c643df9263a4c601ea93cc8350f7d49de3bc87f90f8549d61168266a4e70f1c26c8418a4e30424933526f80ee000c09c526d8e4e1e464238790a4d7026406a5269a4ca0302933c70d01811d2641a8748a4cb1d2441a87328e1b1c3439a47958e1e1e52931c00708251d164228744a4c3018c01d80e1248b01dc3abc0c1248a1c623a5c8290ead1c36386874b027102b604980aca49f493c3b8525f83aa04e292ec8450ee11d4e42387528f7721143dd525b8ea649664238730a4af031c19152558e9620a43bb5253827201dc928c745249f211438c473d908e1cf2926c70f0ef1492e42d881f909a207a131c77901821c3c39b425b84b600741315249845a0992923c0c10f1e4916422872ea4871a7c3749241a37a1ae291fc01f247b00c412c51cf809e473a91dc6a50dd21c5e42b87171093212436b52398c9e1be211dc23b0d151c5638a8840a46f1a7c90f523590721e6642687988e2720ec38987af074148ce18383a0a4631c0c3e98490a45f1aa420584dca45b1abc361522ba3ca00ca914c23500a60972913c4f50d8548963ef884d0ffd488e0ff83a2a44307dc09781c2a43f1b2c375479b8f360e8c38987aea3cf0cac36b91e70f354876244865e8d7b1a3c35e521b8816466a3f0c83d0fc1486635586f88fe321643f8521781f60c8a361c6970d851f7626e87dd0fd321643f445a98b521a2a90ac83d0f35484e1de921186420c6406a45a9805a00bc2d4520f847a0bf4153520d86de1b7a905c2f9054d48262b59207907620f440045c18d321702902c693094212e2901c01b005e0fe2900c23506c547fe1af8363012e08d417d82a6a3fb0e141af51fb87a211b28fcc09907a211ca8fbca6d1832180460951f59e1e10bc78251f386d20d8a8f8c0c70ab947be1b686dea3db1f048f5c8290e9547a636b880d23cf20f442751e5846e1a2a8f1c06f0839478632f866723bf0bdc06a51dd83ce1572364c6970d91476e0698224a3b301a407b8086a3af21143e9446d813211b28eac5830dbd474e2ba86dea3a302641e5846c883f01bc22183c9083d473e03480f908a2021a8e6c44b083946ce36b83a1109621343d64711909e1c4c3cd884b0e2220e48d951cb89fa472636b87f110b221228e3c68f0d7616dc8e2c8391017213440551c3857a1b5c3c5882f10a1470629084fea37f125c06a51bd906e46ee42c8856a37304640cc51b78d1e181435f44ad895612b401951b58d1e46ce35e866f065146c629086cf0a7a129427e46b98d1e1ae28d7c40b0879) (ReplayFast.packedGroup 6 0x4f5e93d800b04cd4f56048848110094f4e04980ef01a94f4600d8258a79f0f2422291e2a79b0154056537b81fa4dea9e5c41325ee01ea9e4c1e12752143c10c855ca78f079c9e2c0fd01a94f0e03184d910a64f068f6813aa77f00fc03180db2776212c9dec7450e494eee0d1809ca7730b841cf8378a76f1a6412f53b5807a038c144843900f54ece2cf8628a7630b841cf87370f4e0de29d7c53503914eb601e842d08264eae97b8078a753143c8dc53a789e216329b3c09d26ce08129d2c39f03a24a0a9d1c1db02710a4e071827d05ca08b4149529f85ca08b494f53a181be010c050539f80aa02ba7e6c5a71f994e7627c855c8bbf17642ef868a85a30b4436f539b8a6e1b7a1eac3d507a61a2a92dc08f05ce496a9ccc4330b9e01f49cbd24f04cd15262a4925504c94e5697183f8876b0ed436f43af85ea03ec1d78322a72714f4102539184524b2c9278264a71f01ac0f780d4a71b0ec436f538b8342027a9c4c5990b814e1e325862ca70b0dac1b153838a421c2a9c0c2f706454c3e035930ea6ff16442dd537d81f6475424e472b8f0a1cac417537b8afa08929bcc0170159003e17387510efe4de40078294a6e703c40299372a6f3075c0bf537786e20b5a1c1c38301a94dd617a81f325fd4dce16780aea6e307cc994536f878610429b6c05b07f14dae0f7806b26514da6102809f26cf4a043b35365867e1a2a9b1c2df0b9a190a9b0c5990c5d4d7e39f8728a6bb1cf4092535ba4aa09b29acd1eb00294d5e1e483f8a6ab00c41fd53538d2e1b7a9a8c4d902754d3e9008258a69b0f24212534b80460962149c2ad006e0a4a9a4c79506254d1e37a8562a68b014c0565343a3ca09829a0c71d00f54cfe1e48420a67b0124056533b892a199a942c2ad250908de12c82370c5d4ce68f485baa66f03bc057528585ba4a1299ac109039a1c94999c75102fd4c6604e87290e3a01da979c0f3015d4b9e1e483fc85270a4c9708076a53f027494f8292a5cb1b5c3d983a2a5c70f3c1e6868aa5bf01dc96dd25124bd4b4e0cd80aca5a30b74155822b250b4a1414952cd909e200c2b552c381fa127295fc72701394af6924877723d6497a93bc26b24ee104a09fc1df027d494e243925293a7022c4e9426380ca098a38bc6cb0e2d1c260488708a55b0b7c96d470380ce1c0a930c1cf24c14a1e07292e6a4ff11e495e527385c24afa921c09125a1470604892f290b30bac972485580ce4a1a429c47f24e52146365927e909b022c956484b839e4c62423c06f25fd21160e792d2907b073c961483588ee4b7a417c08b25c520b602b825890571b2c921407b80c201ea03bc06100ed01f6030807c80f3018403c407f80c201fa30fc6cd0c3d1876366861c8c371b3430d46198d9a1862280c6cf0a0113f636784fc8b731a442dc45bb8d2216ea0bfc08d02fd099603282648143022c05040a581160292149c08f052506060468180830702340c1441580ce1052209c06708250276045809c88cf0244233441180ce104220cc0670831105e033841684d30194134426d80ca09b2133c06504cd09ae032826a8277018c09d413d80c604f209cc063027111960488464813f022c04f40a38116028a196c69506590cae34a832a865f1a5419744bf8d2612fa25ec693097912ee34984ba86531a541944295811e0a52234c09108d11b9e36586e68a071b3c28144ff8d9e13fa414c6cf23811afe34786be89731a4c25c46e98d961ba2376c6cb0dd916f634885bc8b6b1a442da45b78d2216da3f6c83d0fd9203641e880c904b21344254787909a1e1a3aec84d0eb91c1e41a8706902f20d440b473f906a1cfa402c84525991c0642287008f97211441247b5908a1f2a3d9c7b50f651e863da87a08f1b1ed43c647638f6a1d8a401c80510051fde40287f68fdf20143f747e5900a1f923e4c8050f911d864028760904720bc4114813905e204a3e3c82f0f8d203e417880e8cfb216433e481d90b220723d4c7a91059206e3d4881a8ff71ea43fd47db8f521f6a3fcc7f9105520663fc88188edf1fe43b7476b90521daa382c8470e091ede42387b68edb211c3b646d790aa1b5a427c8530dad212e42586d69063214436b470b909e1b5a33ec8310cf9005638580148e0f1c1c00a47058e0a0052380c70100294a0e070806125054cc60eb82e706f149260329248a4bf0424031925ea4cb073493252a78d9e4a9a375c6cb0dd5483e04b920ea417025c90551cd80de4732059c0930165170e34c85c288df0264237427580da09d2153c097054d133e34d84ce8157024c05540b1812602c22e3c6990b8d171634c85c489ab1a6c26a44d18d361342266c69b0999134e34d84d2810f01a404346c58d2e1b12363c6970d8d46e604a91b8833302540cc442180de1082211c06f08454cbe35686c2a65b0f448f1532b809a4762994c30301a94a0e9418076a5530aa412c5265811a041c0ce817e9f9b16940194f6585821e743c5c82f0f151e96071926483830db416941bf83821b740df454d8a9a067c0ce8f348a9b3d940d08fcc8a93075c03292a8827f15243c8813f0a9a1d343d3837c8a93152c2a487a506f910960378424a64f1d243d153258af6079c2b053238c961bf2990d26f0f4f1fe43d3531f8dba0ee298ec54316051f463d487d0a6371c943a8c8450ea14c660828138a62f)) (q (ReplayFast.packedGroup 6 0x55fe0fb8170aabb0dacaae557d807a01e4abdc3e70f6e1c6a2dec6370b790efe1b6831d077d55e62908716aaef10c421b9152869f1abc1a786c4aaeb01bc0349573233a10ec7835573886210bc78d53ad87864eb2ab8c06f00da01a475c90afa15e0a0c875556fa9c20ca2ab6c87303fe427278cc06f00d23c642e98f04a58f4b1c188556b86e60d2aab4c0691e29559e35586c2aacb09b492a813aaac70d44a28556187421ecc431555f84ee3b72aaec531031e070aaadc6df0a6e0fe2aacc06f00da10cc1409100aaaf09fc75155559d1609fc747507185020a248385553858a0c8aaa8c3852a9f0d9c1de554d8aba1bea7f2c5310dbd395e7f28e5705023f52aa5c06d00d60e4c1a5554980da01a4aa4954b216342c41408ea8aa9701b4034827b050e3aeaaa4c06d00d23c4c885827921ad42ee13e82792175551e037806d0c9e17baaa2c2791e25550e2cb85ecaa83031424e553f8a1611b2828c6db20a14b5638f87c108624b54208553d8c4a189c2f353b983a24ee2a9dc2df04c51c0e3818266aa730a9ca99c36906bd4c6e06f81d9034213ec04f931b2a6554de11482ed04cd4d069a087d6aa6b420c13e9078aa67041c0d08180aa631acc37c47cf88ce190c3fc87ceaa5f13ec0c1552d811e0234764835b1d0954ae0ea8109027554a61ec868aaa4f0b94136552581da021aa91c77b0f52190a10cc2190d7d5486345951f8c4254761ec846eaa37118c28c55199062208c30c545f86ce517aa8bc06b00d208840b955159072202c2da551386ce1b7aa88c64f0d621bdaa87c6a10d715436212845caa17164c2da54d78cda19bca6b55098d66541e1c586faa8af149ca2b55058b2e1702a21c5c30b82016ca2142998b320a6431555038a4214fc27e550187d60fcc019531780364c5aa7fc63704920c3416154fd89d250e2059c05501654e5e9cb807aa237446c7c882ad226153ee1b992398d6248e22dec2490b7953e61728804a9ef1aac36254f58d5a1b12a79c3c724b1520ea41856c8d8f13cc36354f1a6b2212aa77c55d0df953b631c86e89f733f1c7dc819f1e593d762968f5ca9d70cac3d088430d7953a62928924a9cf024c00c80970052539612f82d6a9c7024c04b82d4a9c3203c3ce54df86da024c04b831d05a9537609781c6931b04740e348c79f82067c79248c3931a230c2f988c6931b17ec300898ca893512436b4fc58b2616da7aec099012a154c28c4f4d812e3d347ae819f03423f127aecf4d0126025c794819d1eb924e604c80970c6a18dc49c54db894612eaa6cc099012a14bca6954d789760caca6ac7a10fcd534e254851aa9a300640148258a0a34edc16b4fb79062203c2da4f4d8126025c04a8f4d20a2068c7db54cf9046186aa66c2d729970064014825ea803500430d493992724d8449854c98132025c9c354bb8f4252eaa63c53f09fd4aae01b8079255620baa62c2150775530e04980950a6a085c0e254c18e2a12eaa0ad4150e1552fea1e84b8a97b192c33154bb90861ae2a5cc2f9047209d2a5bd2c1296b494409c54b385e652aaa58c6950f32209415c832ea4771b2c31a863b247552be11e868aa95b1a2c11e8362a95708cc13a54a9a5e60dc4056470180ca08a438054a781f60edc19154a5812211fc40254a385d6077c93d54a181ba039c71d549f8d4a1ba2a4ec0fb2937079406a549981f6079c06a54979f2200fc7f454958746524e3d687af0f3220ec8da485790ae20daa48d1c50d71523e2c985baa91b51f406a809506c524b648383e312594eae9d58410a91711b4318548981fa03bc79b548783aa04240bf548585ea0c8aa41c803109d52062be849ca8ff185c322547d812e0bec06a547ba3a23cd2a3cc531038d51de08281091e4151d6382871aa8e71eb41d152e1a5c20a42a38c2ad28df08b4148546d80b600caa35c5a128d31ad43455467890a172c2095269839e49a409e54658c360dcc147835ca8c719ac373546181e202baa2fc37f06b94f8e1b993e2a8bb16442db545b894212eaa2bc4a128ad51664018860a8af1bac25d87e110b9515629986dea8a714cc26654518d5e1b12a27c5c107ba12e2a26c4a90999512e1e88420a8931d8c0d55447901a2082a22c69708030dc436f43f787ee007c200544387960fe2a20c6c3287f1a142e1543d8fca213aa1dc53f0a4215b2a1cc52f0952133a9f7c63327dd50de33c85b4a86b12a426954338a8615b2a18c3ef09a950be07d858703ce478230ec83110461872a16c6890b86170402d83cd07f150ae29d9236a8530a7c8f95427a83212eaa12c36b0dbd508e2cc8628a8430dcc1af541d8a625072a0fc7df0a861ffc2b5541d831e145aa0dc3ef0b81140629f8500a8331f94a0bc8410d7950563f084baa8271a7c35e54118b3a166c01953e98a524fa2a07c4a90a291efe18b87bea81b0da436f53db8a464f6aa05c65301aa082ca04c49b0b15501e32980d484334a6c1d1420b8432082c06a5405825e133aa01c121035550064118830a7ff0dcc1d153fd853e18aa9fdc6d70cd21af29fcc5990b854fde14f835ca7eb0e149f9c64b0df14fc611a82a6a7df024404793dca7db4a6435e53eb8de60d7a9f4c08d011606a60ff81a8a7cf4a9c9f2d3e10fe94f8e0fb83baa7c320ec35e53df893603529eec5930c394f6e2518502a7b301943e19279249a) (q (ReplayFast.packedGroup 6 0x3a6c26545efa2b217ba8bed17d0872466284ece151db310b421991869d3714ec213806f02be1624aa095b322b2394e03580691d363c3c73c8569125b13644b048d980de01a478245ef80de01a48fa8f168997109c72985ef125a236484e8431085a132caa58ed9084e10c421684cb232210cc36f919b00da008cabb90db2152443c01d827901c201dc38c925d0cba46b42e995368997132c8c285752301552e46c909d0862394c2f7892d2a963b6676c9168ab3b08b4131554b9ca617bc49688d9213a466c219806d00d642a48879049107a45128cdc57d02be45b28c8cfe71c1145662198431234d427672985ef125a236484e806f084e457c8c8843722b245f284ece530bde24b446c954b00de01b403585750afa40ec881909d1c2a03848cc86df233620f489c519b80de008cabb90d3007601bc0369103050201dc38c925d0cba466c2e69536a4c70b949315577859a20b29c8c279272155a6183827d2ae1552e037919691b324b42f78e5300de01a446c8f051d9601a42138f0f0852456477e553b90ae4a528acc4cb1db3057c2c74ecb80d23ba246cc5ef125a55a403580690afa05e42f7892d2ad201a42ba8d0129b6392c78b85752a760da403485752a7615f474d8d0101a2031446c915906463b6246cc06d00d23af40378f050b9e036c045806b1cf2073c0688023060e0b7c13f866111b20ab476582a706b20dac3248e87033e223246cc05f11b2491aa9dc0691a021b7aa6dc0c5002e52a436f51d384ee54ea76cc0691db1456603491d307623b627f3c025002e1a6c34c83fc8997009400b84cb07f13b8e0af8588925b17bc72980691fce24b42bc81671dd524b672985ef1fce4564496816709d210a40348ee3084e21ba496ce531fce01a4ad048d98812236248cc92d123145667f395b91ca54556359954aa0af148ca6d4fe78bde394c7f3842d086e0f7403790570af2456282bc06f02ce415a7f3c5ef1ca6109c0378fe70af2059c274886f2aee45528acc16722c13f9e21384e910de059c8ac486f804a005c1fc45ef9ca656742f78fe72ac601a443781672b6b3bb42158ee290df109c4374fe7aac6109c037816710de44122f7d59d0bde56ec21995b51fce260aaddc5ef2ac6261c03495bb130617e478b55bb819e4354ab455b588162582aced5bb1ca65674ada806f02ce4412addce532b3a56e6037806902ce3b92acec06f00d23c14ada8427018a01bc8be84372b3956d6ada8e52ab6f19bc19555b5884e031424e8025002e0fe4264806f2b6701a4ad68f04ab6301bc0369102ab5b464421d91989ca701bc0348e531cba56b47f995af88763fe2ad6c5ef1ca601bc7fb80cf1ff23fd42bc9563130e17e486a89829ca7109c0628e53086210cc8018fff200a568e2bc849c8cfb009400b823189d20fe2117c231045e19f2729c0691cb2568c729816d1cc1568e0348e6300d607dc0b995ad0af2568aad6c069084e5504ad1d58d1cbd17be21380c500d2159424585ef2b46127472f55ab8f8249e48f5927b001204eaad1c5652b4556a62158efaab4f1b842b055a58b2618cc2db555f8b2e170a760d55f1d81568e21380c50bde1274ad147c98f922102ad1c48b00d23c3c034848b2b43059c773559fa7aa1c62acdc7cd0ee544ee17587789fcf44ec8d545ef8bde3f9c2458427018a01bcacd81672b3b12748c8559b886617bc7f3848b084e03140b3849d234d17be2458427018a17bc219849d1ffd4de63cc832ea277033c86a45efaac6033c037806d1fae3fdc7fc82810bde231486ad5470ac117be2fc88ca8bd717bc34285ea9fcf122c21380c521aa12747f350d5a1aa05842458427018a44ea9afd15f086645ba86ac06b00d243540bc513b893a45a286ac4272ac613dc26490d4a20b441421c842d22c544168a9843322b5435603784270916550482bd15d085a45527cec06f00da43cc140916290df132427b448b891601bc4378069091b3b9421d806f22c5122e437806f00d6122c21d903f10de122cacd843b00de12347fc4741818a4de2246c4272ac61234437848b2b3a13dc25a816d018a01bc00b8039020a415c84f81cf26be3e74969806d00de441401c80d1024a1cfc3a087690e3e080c96587a5073a435494e913aa6bf068c9af50578916109cab1886f2b36567427b843b019e1574254852f09a6415c01280172b2e0fea82bc52f0d3624f435f884110060dac43e85290ada07fca8988fa9ea73d4c82b81a11ec53d4e0d1819d1ea5567621d806f2331566e245843b10de01bc0b39198915709e445555998e8a04e2acbc6990dbd3c2e34f86e6891721bc034806f1e0e21ac0358e7509161234067805f1e0a059c0b68e5d1d2e04140e7856124ce01b403780691d720bb41758f0b0dea3bc2499d56309ed21be218842f0916123403495751dda01a4217806d08623b04ac28f17019e15840b3816d1cca560c08281cf2a8e21bc77b86f51e3a174c499486f80be0bac9339591081621baaa3c6b12a8d56561e38464ab2720e4740c7990651394671d8e531c6a067c7284e3bab2638ec0d08e80ab27068c0ce8e38a6bf027c9af8124ab2321b43c8558f80de01a4772842f1dd9563603780691cca10bc72e558b8fbe56263ff95878a4e15b29e5c013000a4f2aac2c06f00d601a473e842f1ce9560e03780691d3e10bc74b5581823a) (ReplayFast.packedGroup 6 0x45fa763c06f00d640fa21ec741087a136c0b0806b00de40e408280e10072109c0128017232a10e4aac917b00ee0fe438d84b526b91d0621e84db02c20384062806f00da01ac00b819b034606743a0910120723e6c83181cf01560aa4763927d058e434488f92cb04520b949704ec780d601bc81c806d220244dc763827d0ef11d060b0819b09b610ec0d1806f0e823e7a763c06f05be0bac172913306b6444a723c6a309ba1fbca0b4d2182c20474035806902e122fe940809c836f031400b81b706d202aa21ec43d039e01ac03781d3207a0584034811d1e3215e40b9443d884e031421e849c910709e485e443d89b6058445f8769087a1c74037806d1a42370c44191029a430384034811d00d64b2c3b38173110715fca6d476780de005c01193b71b5910f626d816101c200e43b4871d00ee1d9c9408489023a01bc036806b00d2017c76393af1c8e21940b984e909e6220c44288970d26128435186050d7220fc41b87c70fd210f427083df020a3fc43828f751a4208ba763c4db02c2038401c87690e3a01dc3b3928100de1b6c36e8ec727760aa47ce8f851fde55a4ab892cb21793fbe00b934a9f0b0344062938d06453b1e037806d1eea0a047cf48bf8aca136c0b080e101a203140378205040e068c1ce88bf1ea6391c1b483571f260e7c1918f849c8f033c0cd802100de058445f8f53033214b40d1806f1a3e1b7a45fc19b0e81136e037806902c201ac67d8ee51cea041426d8f051fde3a5c0e7813b0e921da476388bf1e0615fc82180db1c8d410e2bf856500d201bc0358e75039e33ec10281a31c8f536c72348bf8aca01a4037806b1cea073c082813b0e921da4062801701d222fa763c06900de01ac73a81611dca136c7f78e97039e041409d87490ed2109caa08f0301d23ff4102819b03463b1c7234ffd8ad2122a763c06900de01ac73a81cf020a04ec3a68795018a005c05582a920863ff4763504380d201bc0358e75039e041409d874724ea01b475c82e528dd3ff6062801701560aa4036806f00d23ae47fa82c71d4e3b5413b82df01ce0c427f8c1a31fe13fd60628017059602aa7f9c08f045a1c127f8c0db013d3fbe037806902da3c1226dc06900de136c7824feda8720fe27ecc025002e14cc1fc4987808a4c6a26dc4db130e13a47ec4fe183464da27ecc427004a005c1fc8e5a930f136c2b2806900de01ac73a8cfb02c204742138025002e261c74b81cf1fb215fc27483f929b63be472380450346036c9b44fd9930e01a40358172930f01a403785851e0922fe102819b034602b472344db884e031424e806900de3b941a8806900de3c0c772806b1cea3c140b68e971fb215a426d8987117e0f7472d48bf887e181445f4fd980de01a47828161023a109c0678f072ac6122c2b0855d09ee261c254852f0d46134c1ee843f0bf2551c4c1443f8d721f2421f4ee380de01a474a8e9908523a5a72dc06f00d2396c77c8f03086a3c2272dce9b1e0210a47894e4588523aea453ce4908523912265ced308523b5a0b0c4cb02c201bc03488a72b6a3b92453c4cb114e01bc0348e5b02ce3972739c06b00d239cc2148e769d3710bcad44919884e246272dc1610996229c74d80690856396a74dc06902ce399272dc1671cb5132e771843909963f6474d806f1ff13f660b0806f22093ebe15980a09dc7132c0b088a700de454c0b38fec916b20fc35f44cb886610b40b088a700de44140b38ff082c3229c2658427018a009400b816107f2132445a843108663ffc72fc4e9093922d60348427004a005c1fc84c9018a01ac727958d1cca136472f849d09ce25a430288b49d9701ac03481d303ba399a75ec7b307410b4606880c5271a0b441914e7185da274a0b0c06f1ce205847f9806f00d256bc72e416182c23a6e0b388a69ce3229c730c4270cfa3c6272cc36b033105862138025002e05841fc448d8f420cba0b0c161084e229c264848d1f8e24b62c29540891b01ac034957e82c301a424681611dce10cc8b54161899612347308069114e14ec2188e5902c23a442b4858b00d201ac4968e70891b01bc8ae806900de1232730c427114e25960128017098a0fe2453c8a7084e0094010801711b214d429983f9026a2592729c6a30d79236678c88d892cb01bc0348e611fea10b47f748d980de17bcad948a7899614ec45389651d963a6c75e88d90b0e057c7294ebd9d7a01bcad64ebd80da01ac21891092086434c89f4965899614ec03591691e3225947718fae92cb132c8cd84d9114e25948b48f191fb23af47fe8fe09fb314ec0368ee31fb1466e26591691e3214ec8cd52358d7248d4195519b80de3b8c7fa519181c609f416f88050f221c640018076a2d3259403788a7099601b4035915f205e43dc89790d389b23ff613e88b492cb01a477489651e33109caa049658996259475ec53b1dc50ece36f83b30b11229e03488a71cc2229c75e843320053af60378ff49d3701bc4b28ff508623ff24b2c0691cc1229e265853b00463a6c4b28ecb0b0e55dc0af88a71ca62362453d15907620344062806f2b62434c13c8323114e22fc1b8956c92cb01bc4b2935f0a76109c062815f0b1212724b2c06f00d21974782806d00de17ac03580691cf23af478c84d912c93a6e0348e9b22d233d436f516980de4d7a765c06f1d96457c21891689d37)))) (q (q (ReplayFast.packedGroup 6 0x21be082806d00d2017c022886f1d163a3c74982df03b64e8c933874729421c147f982291d1a4ad4744486f808a0414036806900be073c4378ed11d624e8c175874724ce1c147f980db04523b0c72092b51d4521be0e78105084e0314036806900be039c4378eb5073e0b84450c74310fb4b14103486f81ce073c082805f05be499a434c1cf01ce1e423b7c3570edd1e9612c85c48edf04740348e3b037e21f239fc69b0d2e13da398c08d0116023c03484cb1c720d6471f44cb818a005ca544409880e02ac03487310812022c04688a7036e3a142148e8288131cc405584070e7e01a42a884cb05be04fc26d816d1dc6039c0e78161020a017c204876f1df61e941e180451fe51e96034805f1df63b241e180450e0a08a475482c91fdd1cc605584070e7e01a42a884cb05be04fc26d816d1dc6039c0e78161020a017c3b78efb0786011439887a50e8610241018ff30e0a066c0d18ec90452229c7fa8ea88f4b01a4047808d10d23b24742835b07791cc639f82df01ce01a41cf8ef32a5a01a477d80450786073c39f810500be10249408ff30e0a3b241148ea91fe24ad445344098e8e1024398476f8156101c39f80690aa2132c16f813f09b605b477180e7039e058408280c5002e10a47cd87a5073e3bbc3b782050336068c05688a68f4b0b7c07381cf00d2017c10387690e861d24047808d27463b14741835b1ddd1dbe0e7810500d2017c3a1808f011a3b141ad8e828e871da43b28749100a1026204813a8aa302ac20384db027e154472d473f80da01a47228eb68aa3109c062855100d21cfc36f80690e7e0da47c2473f9a0e10ac67c454f80d23a542158e9e880f101c09f8e610a9d1c060628025002e22aa2a7c54f015610cc216813f09b605b484d45518afe12722a7c407015610cc2168161027e109c062849d01c2041401280170aca15e4274854f07f2073c08287010e921da410281a31f31153e2b281cf01c2031400b85510a9e1c061ef918a8aa33f9c3a1454f8e921da49698204880f02ac219843102c204fc26d816d00da153c3b7873f080e442c2a88433086210b401c8105084e460caa4870121ad154602f87a5084e10b42188551086645041678f848f4b073c07081050f4a09f416f87190e3a1d1492e8845081610249eb4407886210cc2038fa50346038401c805f002e008c425874725024aa404e440781c210cc2188039020a01b402f886f2216101c86b486f81c210c4067806d1eee3dac13c92cb0e321d1492e83df108a4e8c7d1840b1f2a1584a9b86f51f4d21b63a2884a880f022c203473f886210cc85244078452101c965840528e91c06114873e880f08a413c808b01b24b2c38c874524ba1c0409d84070176099a3b7c13f084e25943b747fb8fbe12e23b7c0ab085a10c421991828bdf22c44398121114115467f38e068a9f13a42198431085a109c4379182827f02ac2f78161023a01ac034817302c2047446c95170afa07dc2b280ab0ede10cc08284db00be3b1c0ee848309b20f7c743886d12021d3c3fd86bf0a9e154442187b307460e9c1ba80e3027d3b1e055843323553a1e26c835112d11dbe0b0811d00d601a40b980ab0bde02ac0b08427018a1dbc24e4d21874e15c440187b08edf041406780c500d2008400b85650afa3c540ee848309b20f7c3a782170ff622142a784f903323a1c0d080ad1c951cae343834a89b71cac03484db2b1e3b9a3a1c0c5002e1274a548fd90dbd1cfe0628025002e0fec057873f0b560aa43a1876f04a522ae118849c8e5702ac2198431084e0314037935f22d64b5c69044db9a42109c06292d700d2058408e806b02ed0f7e0ee935081571cac26d806f07be02ac21380c522c610ec96b915c8e57058403583df00d204740bb43df8156136c0b0806f07be22ac89c88ab0e5602ac0b08ec709b51cfe0628025002e02b41fc819b0e7d3b1e763811d084e01bcad68f7501c60314037806d00be440c8c682df0f4a1c64a408f63232d3dd601280171fda47427b1c1dd29493b1e037806b207524b6159809c915705b4055474183ba04e2395c0ab09b601bc213917d125a1cf21efc3df0e551cf639e84370872465239ed17b087645fa395c06f023a109c0628025002e05b4ad6917d093a4df41fc83fb0b06133c34485c3059a3fba21ec1db22750f7e213806f1fce38641bcc4391c0502ae26d816100de01b421e908920ea02ac840837907be0b3c455906c87bf031400b80ae86f301bc01c8f6301b20de41ef8729013d0f7e0378f6301b201b483a80390e3a01dc14090a086f301bc7b180d900d6403c082806d20ea03440628f530e5642540ed82eb27461de43a682790f4e41b41bc839d06460aa416283df20f91cae06880c500de0eb41ad907d25760f7e036806f20ea08b417280d90e560a42055c16100de01ac21e900f020a01b483a84db0f4a0b7c38c877f0e8a4e8c84a83df01563d8c7a9835b28e241f2055c16109b610f403783df033601b483a87a50e421e5416f827d01c6031400b92fb01550f7e037806b201e041403690750f4a1c6438d873d2502038c01c842700be049425a886f21320f7c04f8ff31ec641f495a906d10d61c0239fc4b5024910f621e8f9b09b610ec21b874102c2038401c842700de009400b8ec7020a073c10287690e7e049425a8f749f3715947fe4f7587f2) (ReplayFast.packedGroup 6 0x54ea905c24b1569481e02d825ea3fb0e5c8c651f58c024c428e9c3a725361ae28e0c2ef13a544de2509136a337007c12f518d8df6462e33f86dea2ff128488f517da40e1afa8bdc15f0691215e42b86bca2d3102c2ea51598b2a18ec30f5153846a17128a0c6eb28b2561a89fc7e510824a52245c12103fe122c77751378242447a899c5170d06503288fc6a3284d444e3d0832a880f101c375510996f61bac5af51059046217c374510184ae171286ad2150655434e6a58d3d0dca353a868c68f0d262d5a85ec1e101a942be0319268a12b173c4365081869a0d0a83ec6cb104a20e494a48e38156238a83ac17508a605c2838c121097e5354197506d8d221872831c1ff034d410e17e8660a07711242f550378d561bea813c1e10449405631d921a8c3b1b34319861c9ffb12ec7fac67b065518762c9861c9fe71a4c09094489fe31b2c7f7c69f27d93fb694c86be9fcf36642b48e289fc31b2c3668b7a9fb31b349f647cf89021f3a7d7c0db26cd3e9e14093989f47075c92d41258be604920dbc0e7036d08c606d82309f3b039496a4f9ba0e254d27ccc06529453e560ee93c28a930bac2a443b781f60eda4c1c489130501060208fae9d3710cc74d4ed99db245f27c2c1d92a5d3dde06f809e9eeb0bd4a4e4f6b807e4eea280c5210a013d8e17382909e8303a493f4f1981ce49ca786c48124853bfe23e91c090ab0ba442a485380ce214a426c03710993aa62988ea89cff14bc73f473183da1cc22a7c1ed0a9d3bee01f8ff09de718cca474eef8a4e516a771c1e726f5212e031884a905f03644174edd86ce47f276bc0492a493b2e0f693a88c47188c9074e939d263b1c0574ec988e211bc25483cb09a53b1e00f846e9d8b174c3814ec3a68249fa754c18f0a313a8e0c783629d270324153803108dd3a3e17e80d49d1b09341604e87823a0cba742c4e50b0d3a0e41d86b89cff063c4504e7d871654c2739c5f7049218dca2e4e6f805a006c12f47338e66000400693aa876f0edc1124e69a79609a2730d25100f1396e01c93a49c8b01349454e3f81e602c2381d3cb0e0538ee0f986f50abd38e611695269c6f015c09a49c18a4614ac4f749b98a66133a4d1c6a90d461a9c66e49a181fe03ec2c6498388621cf24b2c6b50b2e179a46cc8d923e925861b182c523fd24b646c8f1692332cec5ec812113c923668ac95ac91630f8c52e4869806e21a2455c0ed2679229e11a825c914312a428b48838d164b8c43ec5a3006521b634f92410dcd21ae11c920a90d3036498c4743a15e09f4441473b808e10d42d883e68e6314442af47018e021cc44dc824b13811cc6123824913a11c064d089af049a268a200c5350801136e01c80e300ed132e14f82d282c30bcc13a41258d421644a8a86b88157058409280ab00d6132c2199048899701ac0348e7882c305840358069024a02ac21380c50996136c24e8e7689b70494ac244cb80d610c42198f19208906de0d1892c82c3049426d80ab02c2109c38081b7085a132c437806b1fce357a265c4330af2161403584cb0e62074c825473180d6404a265c4330b0a01ac26590128e4f09f416f92448cfb1c6403b44cb885a109c26580c500d6005ca54867d1e81132e07086db007215fc2b2806b00da068c10293670ed20aa438e80771f0a3fbc265827d05064052265c42d084e01ac33e9026836f1c040358069024a33a443784cb0e6238dc0358069024a1c042c285791cf63b2c733856502c200fc06d81a31cfa06dc1549366836f01a4092806b00da39ac05585cf09063fbc734827b045206dc1318e6f05da197473f4701884e02ac092867d00d639cc2168431206d154629184a30971122e3ef87ff0ae110263738407a37a1af2118c03f1fc106de11491d2827f1c9c7d74125827e10242138025002e08c40db813f0812136c0b6840702c202ac2459583024906de0b080ab09b604fc2038409091604940678f9b12c2102c26c898321aa55d2092c16d020a109c034805f004a005c0db803f1cc23a640d183f9096a0494436873a836f109c38081b685a315e49ce41b7884e05b40348e991c9206dc76b89651fce0b420dbc42700d23c3423e809100da3aec08282df10d21364788867d12ca3f9c067855d2ac613dc260851b036e1b7a245c409080e04fc26d816d02c20414055811d084e03140368069004a005c38083f908da12d426284e909163aec74c81cf0aa23b5c3a182df01ce392405780ad06e2070c2888f1109061364ac84551802e109c2048025027e0fe4274848b098a1c047f3840709b601a42a882d11c91122e0558927123e13642454551802e109c2048025027e0fe425a846d0e02101c26d816d0156058403485510e851dbe32485ea8e8700fc27c81051d32073c0d181250e761d143a883df03023c442888e848aa3058401f8407027e136c0b680df2b06073c7cd8fe08a9f14440cc4409880e04fc26d81610156109c0628551081212740b6886b0a9e1d0c082857909d221f448c876f0d3221ba3b7c0c5002e52a43b7487d839e01b40348eb71da63bfc16f80e709b2120c3c8486f8afe1b7a3a1c105084e01a402f88a1078610ac43780bf017a02e43a188a7115621f474f48ab80d23b72453c0691ded21f6062839f10f922860828427018a01b4034805f1d6e3a547698eef05be073c073839f1141)) (q (ReplayFast.packedGroup 6 0x1b34347882510722bec34f86b90c0228aaab6c3070cc93ff682195931ffa27dc2848ec72086564c7fe89cb2ada1a4c36695691062208ca54846313f227cc4fd943d2b1e11bc31c89f507b21ab2ab6d5930d9a55a4ab6559386d63a8a7fec5091d8e14247fe9593169d54a61eb9528ab2704843498aef2a82310c628824d0d96546624686d69ffb142476395190a12048434986cd231a213c3f286d70f423ff2ac8c24d065d4636319918caa33142476395188f4b00c400f87a4ab1f165431d8618ab1b18d455d558b8cbe1984179954981fe0c8aa8cd0432a921b74a8c5589892a197aaa4cb4b08c652a4349809916a65524a1e86390cbe17ac33080ff08de4ba41eb81950a2d0526749886b029145ee1b5818f0a2e1a0c36f414986d6063c0e28517038e1a1c0a4917aab0f20ec90a852b137a09348da557786ce0dfc1af5541988618dc57751fd844216228c6c63515d5410e284846f00623fce15382f120853b1e763846f00621e961ec83cb0f491426284851f06d244cc7f9918d23fa50341ca86830a2e0d6caa09521a7c227ac2948c10a7c3149c29589f09fe744cc1b485090a3e4d4c2318ff32aee562460b8c19171227ac1b4851f26a61b542948c111836548434c835d18260dcc2c9958727c156261b4851f26a61b54293852b13e227dc4fd89f913b2548434f869906ba27cc1b985930d7a561e41c8843103e1ecc30c83a10c720c1c33182d305aa126c9a24ff3a2661424231828f06d2147c9a98ff3182e30644f583690a3e4d4c2948c111836548434c8c132696208441d93e1a3ee4a527f9c3690a3e4d4c293852b13e227dc4fd89f92a421a7c34c89f326964f84410450986d214247f9951926a556162e0825e9fe753947f9557f83fe4b927f9cff3182e44cc7f989eb22663fcc1b485092aee2d0c5c4869506d2118cabf95210d320d741b986cd182618cca1e92932365560e1838660aaff0da41ae8373183630441d288630dd630327f9d4e51fe5550604c852d08de009406a87bf09360b549e9858aa8bb17cca874ff3a2663fcc4fb8b4f02424b4c627541782424b4a7f9d41722663fcc36689f12a421a64ab489cb2ada27e27f9c6cd06d2142404c95412a420d8c34c817d032a55fc09092d32a6a3fcc04d82d528ba1efa969d4d725a555fe366869316a22d4c7f7863316955506a0b8b49187a0484aa08c3eaa33142c1b1541786d214248999577282e5462abbc31d05a60b5402980ad01e6199aa8cc9f913f61a7c35e883723760da41ae83730dd627b2a0bc509282e54645cb55758482171aa8ccb2d024255045cc5417a82e2d4409091f3074a05f43f3906309761d7c33d90d4a82f0da4a8c9416874b1d8c3d981ff06d247cc1ae817d06e606a41d2809b060e0b52a0bcb530d3e505c0ff88030ada150c5a255598c6630daa9ac63318895466a8c83072ab254d2ab8c639243955b634986d7109e20949f687a10fca20e4336869f0d7e46d425c85b1143955a631989f2aab30904169554b8be641f2aa4cb4b169a18eca1e4509a9ca1422a96c3a30c720dcc37e45098a1254b450382c52a3a170aaa0c69f25a5546609094d72a3154d609094d727b954be1208328aa5b165c2e09527879611baa90c52d281954660ff92aeaa0712c40cb8516a93b0c74a81450986d2142418e949caa070da4a4ec37f20db0d341dc4a07a60a1982284c28f22660da42318a070a125274a81906d2a32305aa8bc79f0f421f9436b86730979540ea4e95031825142634b86ab26a61bdc2849520a9cb0e4ca51c6b30df53fd67fa84bc940f0a3c2318a07182641b460b54a18d2a4fb2503d4e505360a5c899836908c6545c9a9852d0a160a3c503906d13ee2e548368c25187652846284a07851e281c5dd8c9919b2331450c94a1894207fc2a194a32b11281e5c8828f2a4e2844a508a07143a150c42d86a7243e0dcca9c5527824230dc6108c4703fe54962a1958b1ddd545ea72828f2266118ca8b9519a0da27dc0908c4f29ae1af441c87991fea528aa8bd4e5051e44cc2319503aa0604844f95503988a535c35e883918421284a5154e588c60a3ca4e54db8a86520aa4ed49d169d52a61e8846ea9471f7c25d812113ee528640f934b13e552768368b4aa91f115c027845ea26714c40c79132a90306641b154758c662092a38c39106b951be34c940ca8bb005c01194e4a8931b342c9863323d347a42db543d8d9a164c3199518a84f18142fc8aa8a7bb496c35e53d78d3650329e5c6a70a961c5a9e1d4590ad54eee0949308a75f19b490f53138132133426783cb26254ea62a18c82a73b0f2c9ce53a58d3e4f829cec4ed09994e66347869116e54dee0558910a6d31a3c34a88f4a6cf1a8c9f6535f81f2021a957d2af0d794d763518c9ca69718cc9ee533d8cf60ca298dc20901a917c635885f0a6330f64988c3cb0b814bee11e82350b85490e34f93e524854b5e1a392d583d204540cc52d38d7a4b2e41c87990fbe3ff2962d5930d7d4aee1b99222a56b20e435f52a9904a1c2c41c92152b6e1ae2648c54b19214a2e0ff81aca4ff04841975273a87a12f28cfc54b233d49a61c883468d5b1ab42f3519f8816467a62ac53f0a86315292dd3791071490e2519502925b12e426e84290ad5236646c892ca4830484507521b97be31e480a8c5e991f152c647520f8a7e) (q (ReplayFast.packedGroup 6 0x165431d9465293d5976627863515e1570e14795c2acb714dcb2cc36b2b2d4f0e2a193c31e15595e29b812f09d61352b2ac17d06bd5586ab086e8aca70dfcaed5651848e0ca2a97d52f0b89593e8ff85c6ac9b152c785564ba3c617b2b24c1f306bd591e8f28258ac3b1abc1b5961c857f0dac3c487af07420e9c1b981f706ba0724147809b057d591636586cf19813a4e2988e93038d263634a870b106248543c5832d0582026c4c65643823a07dc0e1564187260d7ab1fc39306b9572636795c8ac7b1eb41d3563b83fe588c0d6563982424352b0ec35d10d65872b1bc5270a42318ab1ad45f06fe561ab19c2b3065d58c61e58472ac5f1a8ca5050d5a1aa19a433a94eaac5b4a54b15d1c7107219e4740556f8cde55ba764cec908e158a608e925b0d7d57d62908c309d930f642978ec9095257d428b562786a61b22b12cb290c6e3362764c3d92bda3b22a96ce872871418e36595f69d931c045a783d91cfe1c04297869b2a5a503461d89f72a8214bc254851702fa3b24294962320c62e52b11c6950ebe1d8c90a86d70cea0caa831c52920c5588631b81248e031c04238561f894a13f29d4c53f27514e762908c2c8e030f64254852f0e024e74237561d86a20d12b0dc24d049628c2b0cc2f30cc1585e29b9424ac2b30cc2908c3cac271ad42d1868aac2303c4331560f849a092c51a560d8a9614fc649560b90d60d725b2c36306be0bec15349cfac16273c2928b64ac17148429489cca1ab1a3c86a5609987e148461a56078d1e4fb2a40c369290158165c796038a422e32525c5ff1495580634f95fcabff093451755fd8d46322aaf8c67b2be126ae29089aa8d771a3c35d47018e0211c28e9c1ff23a557ee7379480abe74a5c35e55f1a42a203419695f30b751c06af88700abf314bca8955f78d1e3fbaaf8c3d92bdb14bc34d95128ee314bc25484cd28720f2c02c83fa8e030f6429787710e0154b6a068ec6a1ab5284385866f21a950f634f89c78d4231323b8d3d71d8d1c061ec84a90a5e145c73f87010ee257d4af7477187b239fc38089f90e022e5c1ec84a90a5e145cafa87710e022d442318c3d0c661a5436695ed03fe2094a1e87ad2a591dc66228701abe20f6473f87710e02271a8dac5952b652b161238a9e8e0312a429785172bea46d4af4852f09522b14266943907ba047438095af1de52b16af485930daa13ac4de89e3049a2b128dad5e90b261b542948ae9049a46d4a1c95fd023a56ba8dac4eb17962b162ff91c70cde4b124e3c3d9095214bc28b8e7f2bea57923b8c3d91cfe57c456295f70d1e4634366870b10764854afc945d2b5a46d412687712a22271aafcd18d0d9a56b4a5091b5143a1a84a888770abef57c4562846307b21b34254852f0a2e4634afa95f717221a3ca1e86390d1e57e437b869d27d957e63478fef173157de8c6868f07b212a4297851702fa1b34385884f242a20ec3b095f92bee5394afd55fda31a14bc25484cd07ba542c7798601049a28c2afdd5ad236a093459055f9986e12a4297851702fa57da562cac507b239fc4e54ac5abe20f64254852f0a2e2b14347817d0d9a57d4427876116922cb4afbd0631d93047476455f588de00c4012801f09d24c4aaf9c3dd023a134aaf8c3d90a5e4f5aaf7c9f90a5230f2af6d5350d9a1a5441287ad109e200c0ff856d18a6150c64d943d0dca0e8aaf5c4eb099d57a661b852913e5579e5c7852913b1220e35a8882abcb2d2429489caabc714bc254805b00ae134a3fac53f0fea217428095e1a46e50860be9420abbf0c348d955d7abae303aaeec63318253ff634b8ffca2a7454c15355db869a0d1257ccaf70a422be2389c7130d71524631994912a1557662528c5eabaf148460855d58c6e2092ae9c4a11911289e126824b144d57460dc82d6aae3148c61651538b3a454a656c6e72ae215aa388ccad0d2633045bd8b2919be1b3c31b824d0e2132b629185271959573e2918b46ab9b18d442755cb8c761a9437355c9894652fa646c54b1919571e12491c6ab8b148c2938c2a9963148c2938cb0ab8705f41b055c1849a5122adfc67f0d02179a1ecc3d908e156f624a93a6ab77092c51b55b98a861b9aadbc247151156ce20585f92b6556d60ca83970a2e1a1c37d55b38d7a20fc40985d4a7ff07dc9ff4ac58c6618d456251698b2a18ec8b455b186e648caad7d4e1065d56b6365869f294156a63008a8ca5634ac433352b9a572199a496c8030fde1f94353892cab43150c38b492d8942150c49655938d6a0d22ac7c7b3254545062a19140a97f1a4ca5f44b78d7a20e440587991de612dc197558790d60d129f0c17d06c9410e197832b0cf619bc25e85b10d711ab635586f687b353941ec46198c72197a284c1210a564b4a1ecc5091d8e1ab428490430c32306c5a18ae3182e4f841ec8c18a7c3304c12685930daa1adc34f91f7238d1866ac9852b13963b1cac9852b13f627dc231861913f20f6634b846f07ae0f647fec6af0d15186629589f30d3e14ac4de824d0b264f8436a9587104218648e386390bfe197c24a89e28d5b3ff460b85091d8e3ff428486ac98e318e433146adab422d0c60d869508c6463436688311046563c638943d0c7252a460a8c192a3a1ab2638cc7518e21a5c23783d728d556865a18c1b2b421adc3478c13049a47dca2455a1a31a) (ReplayFast.packedGroup 6 0x57fe12595fe98cf149c2908c66ab7756ec56556b98a4221243f8882510b61baca1092a6ab8714fc290835d06c60dcc0be87170cda20a2a31c54318391bb629f8693104a1bb442d94628ddb14fc29088251092216c3f8881d0dda405430d83732b855ade1ee85ba931b09344c6531d8a7e4c725edc24d17b5441688296b58b26186aa56d4ad16c90f661ec8518829314c40c781490a315ace0c7836b283a59242b055a198ee316435395a0ad632b2ca2b8abe96ab149c2908b54ad5f1b3c3668cb2a99f20c42c994ceaa5354a423956ad80de0352a69c537031e534ab55c4ed2acd5aa61238a62ad4f0f8c599518da31a5502b52c3d5084951263489448ad47016c12c56a1a5e64f1c0e255cd8d9a57328dec6bd237a1ba2b4fc5312a254f9e35193e6ad3b2094656c7ff10b632b2ac7d58f0dad5a6e3f884fea83f507c9024cad8d4e150c65656998d9e1b34618569789ea589ab4ad3372d2701540e3568baa021702b44c05b247b48f41fc56838976590ca41561d87265872150d5630541593e2a58c1e98d7149c5a142a198d60a82a97c82510b61b9aa32c6cb0d9a337a635c5312cb10a86b2d95c505424344ac68c6b16d62da49b38b5aa4773fc45b64c6b85422d44aeb82a12cb64344635965b05424344ac68b4316d2571442787f72d1131aeb2d95c52b1a2da49b38b5c85430a84b2d95c52cba31acaeb965b18ca330c58b8cbf2cd61a541b58849103a48ec65d9645093e5a2ca5f53e5964e0d7c1b9921f0cde4f941944c6babae31aa9f2c247156931ae635965b2b8a1a54b35965d109e57241ee87f7187a5a0c0be964e98d7596c60c42a1854231acb2d95c506d62bf4a63869518da4f9433693eca7cb531c34a8c6d0e164854a5f83dd27ca519433786a1197a165ca97546598da52829f2c695298e3fc263dc2352cd131aeb2d95c5298e56b4aeb8c6685430a8463d94652cb65714aeb836b27ca5a4cb2f853f2486184c6358f0b02fa216c3f99014ad271b3c34a884f2b921fdc1ee964f02fa5a4ab27c36b2c9d5a4e80a9691a54e30a29f2cc510d3e31ac0be93e4a8cb575ca32568f8a761beaaebc36b15f95196b2d95c517ae56b461f523ba47618ec2ca946498f7575cb2d86952b8a31ec60d965b15021b3c34a95c5109e1fdc1b5964102fa4a9c6064c7b8d9e2a0442491bb182e0dac34f853f0e2e572c1b98c152a0a0fcc63d955eabaf596c60855c5ab8a575ab46c3dd0b8d5a2e1ee9504ad0f482435e4a81982e18d457142a18542596c868836b150259040be94e50a762d0c5a48b472b9e56345b491c92d0d2a06b2d82a115022d2486895cf2b1a2da442787f7168e5a26ac6836b2d1257240be83dd2c9d5636ac68b4ead1340545a94a81acb62d0a150ca812cb63064b3596152cba1a541b582a12c8205f442787f7187a539429d8c332d0f128c41442a1acb63064b0a965d0d2a0dac61e96892d0e2d9400e803105420fe48a9533783864cdc0e35687acd6213c3fb9686ad13597434a966b109e1fdc1b1968782fa30ccb41d01518a52a06b418a80ad0b007401883f8ad0755dca2f837f06d61a64a8992fb036259a41de5605a8be21ac359965295030dac5408afdac82061c2ae94e495032bf41ee8a812b8a31b434a836b18d605f4b02965f27da19b4a5f4c6b98d647fc2e156458d322be2540d65b06d62a0460d869518223fc4607853f0d3e1af441b883b0fea46ec3738613182d2a0657e965b0d322a04a168bc50bf2305457cc59728d12a06b2d836b15f20fe402a805915012be6b2d869925c61ad457c4c6d8d9a591257ecc6d15fa57141b5801d16ca05f434a85c704825814b2f9675a7f61e8419486750cde4fb2b02d5c50d3e56b45eb94c727cb4f9480a55b78a76572aa63cc310c6a2b9a80ac4a3298d2f5e61d863515d12bf6b2d836b003a2d940be950518362a1c57c8afc950f2f5c5434afd8d3e1a5494a907d107220dc41d8c0f0f321fcc8dd8c110a7e1fd427f86e70cf6184c19495b715f92be660a8af917af17e42fd8a5e95f3306c94a88390f321e1c57c86d506d640545eb832f06e604741ae8a81051e026c1604a818a3e306c57c960503924a540fb88430f664a8c5404f658cea0ca2636c36b2cfa17042ce859b2cea241e055890697af2f5c63186950d7e31b441c8837104a46ec60d8567246d2f6e7b28328950f2f6c3028a8698c71b3c3668c6298f74acc1ae4c6b8b3a2d925ebcbd718de31a431d8c6a98db1a5463686bf18f6210c3d983a317462e8431d8ba6a02b2be41238a81950214845414c6d98da31946408c7d15fe405463c4c7bad061a7c3508c7aad071af441b884323761ecc3748ba7151a2c04b40c30d07412f5e6378c6917ae17e441550158a4248ea649cbfb19a6333c64990151995486e27b8c81243631f2b3fc527097d59f604a802916c92da636786cd16d159eeb3d8b6d0a7a2d8ab3dc5430a7e2d6a7f6c68f1fd959e62908b46acef025404b8360aceb0dac019818b16c9561e1c986b32cca0d740a99586ace72c5c9538b0aace3025404981c6acdf167411f51e78d2a479ab36c385077559ae36786cd197d4fee42193faacd30bc4153566783da5922b32c3930d66582c1a5566386ba188c34556618d321674345565f98a218d457952218d9e21243f885370a7a4a9ca41817d244149c60319270a93f))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc11e8abf057e28bc34f91f5150618cc366869127da148c5844a2f87b208f4b628abf057e28ba1ecc3d915ef063cabb4a2f964232c4b6943d9857e2afc11e96c50c660f6457b8a2e961331845878b03849a12da57bc6330b261a7c8fa961b150612dcad64a2f8d222c8465896d087b35b1411e8abf057e0dac0c7835f06c60dcc1478531145e1a7c1ec4a2f96422ee464a824d0d4628ba57ac54b16092b462a58856957f0afc5a44a9b8c022a9a30ed28d09bd101e34884068c37129456342bf9536187415f861b05422afa379c6370de52afe29086cf2da62c24aa0962e9537187415f861b157e2a6a563c8570d792afe31985212b592a6e30e82bf0c3618cc29086cf06d62afc54d85210d2259040be93e7145a092cb3a4abf8c66293a54dd62f1619293e34896d0931b128c42bc839106e1fcc8dd95e109fd1bb62c986330dd9187615f85210d9e186c348836b0c3a2b1c31b884f0fee14843678b5f254e3fbc0be964116f51bfe34f88568c3b0afc290861b06d618744c696410dfe05f49f38abe931b18cc348836b131a18cc290869124422d8a37fc5370b2618cc367869106d659041c9963f2cca1acc0be960b025e0a3c0ad84cf093e1bfa30ec633057e186c348861d131b14847f848b582fa4f9a428c8b50b6d101e31b8ff0857f0afc20387898d3614dca894407857e186c348861d080e2d1ca2f886b2ca61ad43c49637162a32e431b954a8f131a7c428931d0f122c4a428c633049a47142f98c2e8f1318ec2f9886c8b5f1bac9d2885c880f14c4b6296b30d06544a1ecc6bd107220dc40f91bb269648dc231853b0a310afe30d88510f121a7c1ec8bb5057e2c54319859313190afe2038851049a18dc3c483d9176a14dc30d869f2c061af4b1693dd107220dc420883b0bfe04743cc881f23761fa440182bf06520c24187867b2bea4fbc60e869f0a861bac26e8f0b06ee0e7c033863d246215ba203c8510c6e1e24ad6861a87b3186c3c4869f0d9621441ec8407162a2bdc31985272941101eae286372d7d0f6630d869f06d6063c298835f06e60f6420385272b5a18cc5848ad10a8628bc2d7953a880f1a7c2038af487b314c40c7869f06d618dc12683d90a4e28bc5d1859323ea293a517d4952c864f721ecc6370a62063c34f86910e2e14ec1ec478990a2186c30e8bb5298e1e2458a8b030b261a8c4c6d1f5145d1e2630e8bb5298e214430d85bb18da322c3519609294116ee126853706d60e4cb1f96650d6604bcac3828f2c1607240ad809b09aa3a345ed83dd0f1219e42dd48518c361a444c686e110a22ed456086372cf248ea428c98d0dc2186c348885115822d5431b923a90a31b8430d836b031e14c41af837310a22afc55e91412c865ac2428c36b031e0d8c147835f06e614c431b8c6b0dc21b2c34888251062214442d88230a764424a8d934a931b18745da95d716d91bce348824d0de61c2a3c6c53b29051bce4069215065e0ca408e86792d6e134a30dc61b0a421b3c27c823d0a6e558c593869106d61bcc38588490fe21e3429f95c3051e26340be96731052093424f86772be1263634886cf104a216c1b5835f06e64f2c90f8b0b0cde26323c6d5630c360dac37985210d9e08f4593878d02fa558c29086cf09f22c9c34888490fe24a9caeb8ca68f1b14dc348836b2c820d8c595828f0dae1e34746809b29b91bce29086cf164e1a445bc8ac916c257343fb92a72d7205f4b208b7c8c371bcc11e9563164e2ed465f8c890b262a6c2a1945f051e21acb2986b5197618ec30d95ca9537558c11e8bb52c0a330a379d563047a1bcc0c78b6b162e09340978a9a8de72fc411e9563164e1a441b5835f0de60dcc64485430d4e585438b4bf1aac62fc40c795d719852fc611e956306d659043798cc2976b063c379c36b06be1a6c2548e7f2d661bcca5645bb901a16ea54dd563197e2c5c5da8b270a6e2a6c18682bf101a3f14779860307ba595c5f847118c665892376c6012b8d187611e96c52ac618746368c670dda1c443198cb5256a2d4a65acb192da62db2376cc670d1e2c0463f8b592b52570230ec23d0d1e5b141508c1b0a4e187459496252da22dea30ec23d2d8a306c293836b031e0d8c14785310d1e1b34319870b0c3a1f84231851b1d52127c29d9682847b08f4ab182a12d8a519466d8cc718ea1a4c66b8b230c6a149c1b5882510b61bb465a96b919351bb61b5818f06be0dcc3758c9a847b558c61e9563164e1a44b6294652dae149c42487f10dae1e84412885b2db20dac11e8cdf16f232fc29f901502fa4f9211ec6912ac65b14a328b272dae149c424881d0fe2209442d96d906d6314ca4f8c3318961bb480a95c30d6a18e40be886b0bd208f45b256d9831e0dac5b2801d06be0dccab196c52dae14c46299337023a515c613524b8f0e1eb2593c6370c662c9a30dd24b0c355b5eab18c18adab0a8461b56d38d2218dcb6855c982fa0a3c37fd5cd10921fdc40e84ff0dfe186a95ac5270d2259d441295c90b624ad2b68c24d2ce95b3e32795110cc24dd432f56cd88ce1ed439248b5901e22d237fc53b0c721bfab65c0eb05c6491a550c5f30c022a82b64c39324715b1e24c8664ad8b575cb61c36b2d83063cb2051c58d7247147e256bf8d224fb2b5ec7e9106d582eb058344996332c463756bb8aba40daaddc24d2b75) (ReplayFast.packedGroup 6 0x4a3611e85990a624a347799311a5664ad602d85c0a5230f2c019507d8d1e41f2946c0a906de32ec9fc823ca47700244025221820a04ea779c5990c5e1e942364cbb863a0b62657d1770cc132261eb846c837358346448543195d02a665d80a903711e6e3cd832881532dec05480a70d320dac1c19505012617042e3859b0b3a0b2c16791f303163bca8fac17306660d7a8e2cb2102e601ac019512f9dd244bc13e90f683731a641b58383047a16642e2805304b248040dc86dea1a31a5486851bd868a46a60ad834aa33b0bfc13a51778606196a72dc27d1cb506160c281c303c6046a853d0a722ee0e7c8a14ef3806612740688ef2a32310ac782517b8a6212c40c6911f88de146a884c61b2ba506260c48516a20b59ec5a44c95992a04ac1b5818b023605540e150ff89ee4b8c19d81728413061c1c88209028a07d285dc6170f9d301e60385fb14d531e663c8ea5217642b2876c5430a7e30727eccb190cc532ee02a8cbb28c23f627f8d19d2ae646a27f7c42f08763b927ecccbb198e199a7e2c5990c5e4acc2e14edb89d2163a663c05525e52c860a181729633032432d4b0d96422c6429e8b0c98f3331c63c4cbb99760b3c05383710d323b6a779c65b0cc93b6e1c18aa7893a199a530caa71db62982548d1351dee09f487f4a61952a29842fc8a909db7152c2a18a989d5340ac26c913c954f2a745534ea39d4643b41448ebe953b2a5c55c93e715393a8e13f82811db53a4e18082749cff1a7c8de44098d3e1022630c0652321315662a8c609ce70fe42cd85c29977015465d4cdb8a4e306a663c28304ee3aca65fc1890412070a65dc3710d32170c2cd955a931326244bf853d12d932e6776913104fa43ea65ac185024e08240df4cb1894a152c9174c958a6e12b4019812b099d322e0a2817298ff3ba44348f8c98c3315c2a58c6098f3439c85d8ece8e67019c3994c6782261a2a109c213010d3196109931a976b2ed487382811d9d2fc6298851496db0dc45b64bdb8962145a4e3c6b9252a271a5dcc6a119412ed613f82891d652dee1b8829f16db3a8c582c599053e18bc988846c870714d436f438187020e0a581c017004a01a403783ff08b92afe251852316392af63008a3a90a30934b164711831e146a0a4c1490d360afa25bc49b29190f6624a845e857f08f4150c535284905261ec8b050542305c0a482bf096e1bb62918c30896f4634ad68b4e857f1c4455f8b7a85432c141ec8633057e052415084b70a462aecad68af2896f18cc58c8ac10d3e56b4aff84b685430f6458282bf0c661b34348836b0dda148cb698b5305422d12376c3d9160a0afc0a486330d9a1a44428869f0dda3fbc5818a4090a318cc3488b6d049a59d4afe84b6857f164c3198b0507b2214458082bf157921462c9863307b21adc5a1824d23ee2142582cb09047a0dacb3e85352cca1acc1c99155072a582c10b8b0497530e4ca984b7b8d222decb688b2896f31b2c5b8c6cd18fd2d5625184a117512c4e278928e962310ec677421b84360dac1bf929087b30f648c68b5506d62c440a48c3328ca1a446298b13184d05261b5823d0a6a063c5b2801d266e0d7c1b182fb10d600c4011967d0292085cb50858f08de053c0b3851b0d0e0d22588d4650d220dac62f8c8116e22c441508c6496e331f46408c5f0d4e255c1b5967d047a14d40c7835f16ca0d8c1b9801d051e21ac17d9337220a18ec63c8149042e5a842c7814f02ce564a5afc7a126792d5611e836b0a6a4d4a58ed69b10912c5e27884608c3b1a9c30e86e69627148c1504abf9982148c63f43d987b22afcb0e8b119866148c60c4b0986d60e5c0c3835e960b4f7c5824b0787c62f4a1cac3950ca61be2582c15b0b1d2afe8c68abf0d562bc41ec86ab2cd61ac43488c4b1062203c7398a7a957f58745788abf2c3a186c367918d0d220dac62785932c8258fc1c995c8957f0f6455f8c32958f13ccab34abf8d8613cc11e478d8a6a502c37b461b894657621ecc23d0a6a154c8bd42a18a960f6211ec23d2daa08f4150861b0f1a14842938cb3176a31ca3c6c2a1047a186c64c82a12ac608f430d8cd70d462dc43c68bb52d5e5504a50478d8542558c11e861b19ae5b1466c869f18e60dac64c84a10a861e345638cb28f1b186c11e82a118e6326425096c519b2558c66b836b031e14c41af83732282590c88f461b8c3608f4150878d176a4e72515c68f1fb11e3611e82a10f1a149c609461bad8a28ac11e82a106d61e345da8abf0c6a2c945838b11263a1a7c30d478dad8a28ac366823d05420dac3c68b050c6a2bec5928b071622128434f931d158d2c1658294a12b5a4d723c6c2a1047a5b141b5818f0a620d7c1b9878d0c6a2bec5928b0728ae590c8a0478d86d6063c1af83732d8a5acc24f83630a620a8411e8a2b0d1e1b3442795a10fca12ec08e81c31d2607dc3c68ea8960b1a3c7f78b74957f28ac150823d0d9a3084517c68f26cd28ae150823d2ac6311215fc69f23ea28aa11ec2bf047a30ea2ddd56f0b6d08f6517823d0d3e2afc319859323ea0afc539423d945e2afc15f86330b2608f458286a323ea28c211ec2bf187e2afc31985bb047921f62d0887c945f0afcab18c3c87b3129442793cb0fee0dccb2a84fe847b2afc15f83d9163a093431b823d2d8a334434f962d0c022a8a1ecc3d90b26)) (q (ReplayFast.packedGroup 6 0x158447d80d10d661a7435e88411006417c44c88370fd2236c4bf84a527ce137c92f91090e8d034634e86bd0d6621e42b788411006417c35a883723761a1406880c5002e008c37f840906ee0dd431c88b51172236c44688732b9622449fe88ed10ed236e343941c917303440628017004625d445c95cb12f2236c9fe88ed861a091c1918259218122d635e8841100620dc3f488390fe6148425293e7236215ac26f808d08ea49c243cc69d0d7a2104401905f0d0e23dc43c86ff06e60daca0e835f116a23b22b7c8430f66210440182010ade572607583a6894f041425384deab8f063cae1c36b06bd57062318628a80b14dca0255ab8c4a11baad4c3730dfd5686a06823cab2714dc09795ea90cb5074432410b8216041425d558780da01ac1bf9080a12b048408e894909d650e249ec5d3212924b6ab1893c92231284293806f00da01a488691972306216c43087df100624b425c856b1222542e1ee848908b1460e34e86e70ba61ad44cb4989885a460a4aec9271312150c29f895ca983267c2a18968a917149caf948db804a25e446d829f291552c629584bea1e701bc03690f309b243e2a56d4c10d71521e18e8660a8b320e43ef9204a89b1ad41a553f786d24fdaa0fc3ef2a094f962f18e92836f00fc0db47118a621c429d8c6332d694eae319950a89970da4265404181ba01027b5c0db1ed52f6e2988bdaa73314bca2646c78d2a4e621a8c6af06a21b1a929c2ef24a5499e0319266a70b07449d852b980c656aa7cec437007a01e2422cf9d086247ac422801100064eaa946c64908dd486e026922aa3eb47d48fec6d1056e52c4b1e51f5904a1c2c3d692152c660e9a8e2c6912ba946462b59459243d0c5618d831501a9432e29690caa2cb16848f146598d62196437c5143ad9e48e2897c05907f144263a99486a1ff13a44dc50f7877243b617b9498a1b713a48fe50cb8aa6162a853c3672cd9417e0ff85290ad93f6695c865e9f5f025404c851a9f1b3b6477e91911e2d3ba68d5919708663c52739c3350d1532b66528cd10a7a330264ac687023503b604a8097270902be07680ae9927166c1f685c098ff148c4924bb99ce6171a5c1cb830c762e125d1c685068d2e863a9871a96db17843454b55894612f2392cbc50a4e2f2a232c6b50bd9084e35a84ad0d1506d629b84ad192a00ca096c59d04aa170a021d65b008654149ae955f04ae0fe4a16869928d502a62e78a6480871c949ae80a906e2119416c825705aa52e402182a9251a066c34c82a109ee06d40c7835b18a6156c5cb81b9228644347d490a7025a084c78a47258a6a4d742328b7b27c911969ae8725058a2db412a825708ca010c9bd83710b82166c9488b548e4b171c232c04326ba0dc434c84652656095c1c1918507f20f241628b6d07ba314c27b8c3d17a62364244865d2436507c6134465a6ba1a64a0685350a62147c9ae80a906e20b5ca5c83dd00861a645bd8c531832170c342859b272a013c88484f708422f4c25c88d90fbe19746498a7b195a2e6c2fe8c9e836b066c0e381c5295a05748978c7e8087010cb2c412d84fa21a2052c59d0b85010e09685350a624d7415480a903362dec0da847109ee156c7c6916522ae45b402180a5078a11fca1e87250d7a1ed441c84650fe613ec82f81b1211a074c7d790ed2d212d56019818b12c12a76019818b06bd06d69ae8b7b025a14d415480a9033606d42cd83c909ee3e348af85c327ca45bc9958ee9086621320dad35d01520dc41fc825705ae52e4027812d0a6a0aa40cd84f71dd2432c63f827921ed04b60968a9d26ba2dec096853506e2171c12b825509ee4f949488961265606d40d891c4953b166c2e04a618316049c984412d96aa0f7429a85310a3e4d741b880a90d322dec53083f9025a095c02782d705b252e418384f717421af454e8c3e9743268c5dc4a9d9072210c3ef87b307420dcc1af817d153a2e6c54385fb097215442508c849737436c78b8279221d298629a8371003e4b8c19a835f036a06c487f91cf010e0c7c7ec412da6ba2d541ee85350a62147c1b882a90152066c1fc803504ae04b402782d705b252e418384f72826210c3d98b9b0ab60e9c1d081f703a247d47d7817d1f563ea47bc8e4b050229825cdd41310861ecc41c87df074e0e84100837517362a1c25c8551094230725cdd0db1e2e4e448874b55a51a2e64a09883723764a3429a853117320f7428f935d06e22dec5cd8b5517423154ae58ba2973720e43ef84b9173a2e6c29f8856aadf150c966555bab9e2d0aaa5c4e90b114a4e94983a0aa831a64150551b87da12ac26954dd8c9218aaa63c63517294a4604a809706c5461660c8527187945ce8c29172a22b2eb42a18bb699b7336c61f50bf81324a4285bc55f0e6259227c0cf81222a3e1c15790be9f0342dc15582b31f0142de7b682ad216d52b60e2815f038d52562938570a91b149c5c45189818603341915185a30a1b948c44ab38c0a17e45594bdb831a2f6aa30c5610a314d769ae9658a84b0bc417b862aa8175414b44955ea7db031c24e53e5954e4f4658c86609f8b16642e192b51f89495e0699256a74b2c649c0535d8a6214d411e93f91de73bcc9a5d2b3267b166495a528d8d320dbc1c1928c9eef010c7bb528d8d32544c10a928ca63700b49e8528d86de4a3418e837f0779) (q (ReplayFast.packedGroup 6 0x4eca82dc09705fa4f1282ac6db0db2070a829c1a31db53d2e0d1819d1e95411e175826aa07b1a1c1a2501d8b9e2412808c08f011a4172762c4851d89400601e83c52af63f3e06c807a9f871a4c29588249f7b139c3614f619ec235b40d18d0e9ec306840ce8d109ea33d440d0819d1ec13d467a881a320a93d3e7a78f329df73bec7934fb5a3c6007c0434f4f9f96067c7de4efb9f6a067c7e14edb9ebe06747a74e858342414a730c1a30342416a5b9caad148e093451a4b17848e09245b9499f809a591a4cbc27d1ef9255e01d895692ff0a2403f4979807601e24bac275067208ea4b6c599284a4bfa4b4c4f9033125761e783fa92b30d9c1dd4957850601da4a4c2810b9e1c0a49ec03700f124b62998eda923f006c48f49278f2a3c6247bc05b00660fb447b491f805e0fea48ac04d2b0924461e88424921303fc22580868c131734a9b877b10361822482d3d90826240e006801304c5240629685530a2d16ee480866b0b752406b1586b891a71c5472948cb95ca558c57888d311ae28a42fd86010c0a2bb45758ad50d32165ca82955f07e60f741f7914325662b8c57988cb111a14ac15f89bc91f711d424848f780b6098247ac05b2c9623b6138825891d714a4a4148e98a66125474248e3894244fc25d48db892a2c5a467c6892a3a146a465d4dd15d922e62cf85e890bf204c42f48b588d6145244cc36d2591225e02d90be91231a44a67488da8b2504a442c06b06be0454019487985460a5c11e4877878a011c00a487180c24b62433c039020e0674070886583022e8403c4863812e0be406a48618886107242ec107039a06021d5c3ab0dbd20ce77d93bd10951ff622a80f92b4518762cc862a8adf192c33044d78c9618aa22cc52f11411036a6a8eee86170dccb47422f81c601ea068ce9d109639ea02fc927045e017c48f80d111ee394c41b91bb0dd6150c20482ef11c6219c42088030fd220e43ef86a309d623a429384a11dde522c2b584df09ba129c0e780e90dcd0346068822f00be247c20689271ca6210c3d980ab0d4601b4035816702da116448a88cf069a13ac48289590a4e505c44c955d069625744bf83730ade522c1d081fb061622d222cce53106e46ec03684d70dd5103e070884b00723982206c06d00d60d22085c59f27f9017e448822f01a201b4035805f02ce0d2202fc22f019e15840688927081a558c0b6806f00da01ac034805f26d2267ca60887111ea4dec27589570a4e103c22c834d039e240c100890326f613ac4ab84a10a4e1a9c43888cb0c3a1bac8c8885b10ba218c3ef87ed0f660e84185810b09ba1b9e23b92668c3b01b426bc3732351116625086a700de01b4035806909be187473d901d207a1fac24285d301c21f7c9d69204881f3a747e79077213e404401c811f10651036117892700d601a40b881f72ac65304207840d12ad103e4cf806d00d6149c2b687fd23761bac1b98342845f103c0678561124e01bc036806b0dce1b2c496868f0d3e504c41b91bb08b2150c3759197221a411c80082eb09ae24f408281db027208bc9ad4459925a1b9c493840f019e1584475886112ba50e44a4852701562424a098841100620e43ef806f00d601a40b981f70ae24b4c244909508b20f7425c849f10ed2186055806f00da01ac8cb910d208e400420486ff127a121420b810503b64f02419c4d70d4e150c36585270ada1ffc3fe87df237608bc90286eb07864d649d146e7881e0344035806902e607dc43280ab122a25b4493806f00d21a8c729883910821f7c40186e712ba50e444289588dcf15b4a45852112b250e44bf440f81a2103c373886110652196361899e90c325b4493806d00d604bc44c86c3133e394c42187b3069a0d2c95d89049067103c4b680cf0ac221e48b646e7881e25b408e892712b23bbc3f2884112da394cab1899e8ba3149c969440f881e0344496806d00d656a41a5440f924e150c48f40d18d660342091c687031e50741b593ea81a322e4ac380d110ca2234ab18871124e1a7402f899f112e048c46d895709ee149c250842709ba1fbc3f688611002487c373856d0ad60dd41bb847b040248c2206c4eb26f5048eac380d1111a22e444b956326f613ac45c888d2ac60344ac38865019e158409186b5132e103c036806b203a225c4cf88f510e2249c0348957081a0dcc1ba8377068605b40b390771fb6080408f9266881b4504a2b90fd03ee047419a8170824722e4446956301a2267c47a9369124e236c4ab84a10a4e1b2c438869d00be1ad44cb840d0ba61744373861d10b621843ef883310063bbc08583250ada048ca7848dbab0e0344446956311724dec2758897819e1584ab1899f124e2194343806f00da24448cb910d12ae460c430880320be501444b48b981a22246ab18968911b1abc06889270d66530243cc06f00d6457c26c902e90cb558c48140d1ab0e219406889271202150c359890490cb219443c80d0910b149c902950b0ae121e6359895c90cb249c068886503fe249c29d888d0a8621e2432c0d10a76249c4328529110a22363438876910b249c06885430a7621e635988db113121dea0e888490cb1a7449386bd10861ecc1d38841100615c4075805f07460b840ef84790d0e14ec41c875d10ca02ac9184865a7d22192439c6870a2e1b741af40d1924e561c067891f0d66) (ReplayFast.packedGroup 6 0x3ed271ece3d086a10dc72bce2b1a0e05bc6f94e4180aa4b9a71ec4270d321a6c1fb8e0f087633e4704816f1bd1348634c869b07ed32e6174947e976b14a469048b98c9222e24cec7912572265e00884109323264486690fb04f23bb24c8c991050209ec7524991a15a0a1c759497da3e607ac1ae4977841e16324b8c20f0b11258e4b189711c8209fc71e497185020a247b849639f12265c726495f976a32e24adcf9b2aaa3a7a4a8caaf0bea29aa4a7c94b129b41ac1408e8892970a1c13d8e8a9257157ca3080d4924b395c4928e6504fa3f72492cfd504fe395248ecead123a3ab4142828704f63ac248ed0ab1d4123c625284dc91df509432686609187599c2b048bd886210a478048b381ee22be0278086914b510c1fb45058a0a474244fcf110866464a44dc52b182906f606180cd115e533ca4081bd05520c8caec81bd115e0aa4444c019005257f20dec1bd09f222240658027012e4132444c0190052096444f48878b2e193c3588fcf0bcd21d62cb864f0d6257cc2f346158a6a085c589454d8242410a0dec54d037a21d430a8019004e04d4298809501260dac0e246158032009c2a68875026a06f408e95d711de1854120832f0f3e1f9444394cb2a0a25dc2fd88bc910f253408e802b07ba59fc4b88535162644ba30ad5d70c2a0064013854d10ea04d49bb8699299e0afa0dec54d023a575c4438217037a04bc44496c528c1222647789710ba22532443c54d004e006409a8875a9b224922a6c54d124a575c0fb8889114a21d449580cb01860894afa88e729b23d5444396391296226c459853b0a8654244ad489ba9b21b2c447895a910f536444388c3116614ec2a195091135230e365888f113521d61b5887491671a3ca4185271239229606580c329be08941b88874911307dcaeb8099012a088410b8f5d0a5a146428d857d0d061a24ad188892bea199c36f8fd9059a557c4574889914a222447f48a58d961b344ce4889a9b23d5434788250f5a0e8c1b9899090eb024c04a94788a9b21d4aeb854d0c2b25cc30088bc8a9b21d4a67897d012602540df888929d2575c0498095037e22242a68f4d0c2a1b34517895e90eb229443a88e6911f0e144c848759186575c0498095037e53647aa8875282e575c45985fb12a121d6aeb88750bf6223a461c0190052557c7ad8258914b024c04a81bf2bae50c4a6c95d711862294090894e914b2294aeb48c3abae230c452c8a511e1230e461854d1e9a024c04a81bf29b23d54aeb861512c6253e4a786011165258e366868f1f86213c38588390fca4854a2d904312c5264604b88c9812a0d92461d5d7012e230c76d89910c022322452c60111492206a7488809eab2204295891c8a9b026404980950a9a3efc82c81a31ea9580e272928ea863222c30088749f7f026404980950a9a3efa46fc53309ca50c246ec92b0a42249244fd5d7113e18042fd88dd2abe237a457d5d71262180445753778126025c9bb49b989ca26e2461c8c32bad57f612c955eabeb24e44654c7f98fe2472af9d50510c2197aa30c0cb01320254a30557f85ce499a7eac28105123f52a40c3672521413607694809f9f00ac327865f092a478a7e0c0370c1e3f3c40d87229f6714a4abf473d88661cf2463c8c71f653d667ac904d03423f02af8c86f0ccd42ae1408289050e42aaa79c47d29e557ae25284feabc3036495555d9812e02541b295a9195d575eab189409eb7025c04a91f29ea706847ad4f4f9ea63d3aaeac74b0305574e1b482d4ab9f1584ae6c52d0a3556a604b80952aaf0e4c1b24ea1aaae3a82ad1c099012e18baac3c097012a4bd2ac2c097012a0da41b052f586ce0d82429c85325ea3e12877c6b10b3e43baabdc0cd2ace4cbc32d525b8c02092c92d9294a227127c33b96b721292e769d59491102219bc88949db973a14a44ed551d86d20b1c17a836303d60352a85c6d51d83180476054f186d253c414d835ca9e300cc0cb835ea9bb00bc14f936123e6065c23654cf812e02649b0510187ea4402a60c29f06d2132ca45c2d701e202b2a2cc5291049515e6838e2708623862a17c23327c9501636d92909d03202c74086790b714fae28891dca7831b6436d83b701f659c458dc67f1eea2b0e974834a84d308a413c82689487290c5b7824915852b16b0d8ac516354ef633c8328a7771a64026825f046a096c36d8ed726560b522ddc6370b754bde97b807ca767110c707537b81ca3e729b4c6970d362f7c59f812113d14d6e24d9218a5cf1a6434d92e6a6b31b6497c5355a1da197a97cc495267650bc9474a3b947604844d252d98932199a964c6d90db64be295dc6510cc149c636c9231892e486610f858ea3631b643418b5d9f5e1572502c69b140a2d740908c568d5b197c3568660a32f078476e50a7870a40dc90c8367214d43de7659662a14f43dc8535191814e0b628c1c69b22db0dc49cd43d787ae143423945bb849a16ea877c6550bcd42d600e93549d83092c2dd4eada16a3b0475650b5a16a09f413c90c2a16b42d414190eea09707540ec904a9ceb018403180671ce9450625481972775214634f863710a144fe34d852f0dbd1ab635693752431442629f8f0aa18313a426a509f8a5a14d40cc40af809202ba829c05909991f7690284a10fb93b6e2cf94dc9d0b414c7428edaa12b14dc269505d8c92)))) (q (q (ReplayFast.packedGroup 6 0xa047624d638d321a6c00e930c92170bb4140872e84871a6436d831f0f7e4bb404994cc82831a6418f801b1cde090c0a0810f0222242c0af81271ac6354c6b78d8524be03848f5871f105e24f40568d129ac7090c4858141024e057c00d831f1ac635ae07080d9015a34426b1c90b0282059c088810f048635fc4178d6525b625e2502cd6924be360a485c141021e356c0888d750d3239bc6d282430042009c0c28f751b1a038496d890a8ed707548f5874b0ed604ec9c98180830b19fc1a3414184861a6473781030d0628140e58141023607840c28d331aa6361401c813919fb0384554d1eb0e3e1f664178078830b0c5c0168a050d06050408d81eb0cfe090c0f0834b04ea17240f681030076061432e882f0fb21c644bc807d01c20a1c6ce47d983961d143e581391ad635749298d66830b2814341814102361a5c12181e103da072c3ec81030db21a6c43b858b09ee109c0c28079296a358a51dd3e50cbd061650286830282046c12181e103da1b6c36c8185063e109c51d4a058042009c3df490b905e25e243bc0e501c2365c0b68dec8fb3090c03886991cde040c6d9803b028605dc6b28705027247ac38f882f00fa0a1c7154705817602d40ed93911bf60cc46e343fd83c205ca121c31f04860084013831707fa1c1406a81410fb2006c043865f0282008401386d90cfe1b6c34185e310ee4d64485834702c605a475281851c2a388c6b28d471c523f9c26c8a0492170cc46f74877828219fc341816f02ca0d1c0f5811a8fb319fc341944d069207ac0b1811a8e0b0c5c0168275048619fc382814302de0d22382c317063e006c12183fd0e0a00bc2124705810e1a6434d931708ad0ff600d80870d320084013802d0d0219fc34d865d08964c5422a85e701aa09d40e581411c121a6473781031b661a0433f85e7008e0ff47198d691c3237240318139078608a42e991eb126a00521fec5b107fa1b8e37185cd0b9e386a371cdcb0b96370a1fec699155209ec6e34243863a0c7c34c8e6f020600b418b8cef028633a43828cff0cba20bc6838d090dc633b40e781390e9a493412183fd04ea33c42e6827b2a6d0ff6340867f0bce1124680424382060c7418f801b028633a418b870519fe20bc3718ced039e04e48f58d070cba018c34c8e6f19de00bc340867f0d2e1a6c1fe8cf90b622cec6008a631216090c2fd887717fa33f499685e68dc719746848d070d3239bc677801b005e0084013867f0d2e1a6c18381f7278e341437b87d907fa33e42d88c031702300437192ae8fb3050c01080270cfe3dd4632834702be3a22382c69b0d324c5c3ec8489028633a403186991cde33bc0818021004e00b41548cf9008e341c32f85b121da34140ee81390e8e4a043b693a119ca0b1c679808f04561c1412983c304f633ec9f28cf08fb338f43ec8d011d5b059c67a47d989120c7c7528ce719da03a46828f410ad21f5c3ec87490ed6074c081801b040a06747568d7519ea04540438d5b02ea0f7c2268dea9d5b050c4258ce902de359251dc6991cde3ab401d8a3a9d5b039434c8e6f00360aa475680790e361c8c94087db1d62366c7b580ad1a513ac623c84909d5b03946a68d331a62352c1438ec29d4b0084013868323c207c40f6811a9d13008401386831556078c0f0811a9abf1c7403c4d218e5a1242555c22509e24d6252fc67f028a0d2a51dc0391a6520ce51d8a5e905f0c7c2138e3d106620bc5558e271c0e384c21988af19fd2aae419882f084e1a0433f86db0cba179c5558e0f1c0610cc7048cf902de3b5c0ac895106912aae2138d2092a352e4a5982d6905f20bc4198e3d084e1a6434d83f71c0d20be7528e891066109c34c86810d2e197441782c7059e39043158dd11b5633e4708932d050e381430b8aab0bfe2ad2417ce891066109c417841d19f120be4198427083a4cb48f18d1d1c0a20bc4a88d9e905f3a9418b81bd108e20cc213831f271e07ac6af882f083a497c6bc4951858a3a9418b865d1066109c18f8951083a38424a8c67f0df203640458061037a211c0e586990d36120475687390f520fdc24e8e091b5637dc2bc82871c1a494c37289509d5b0bbc20e8df69d4b20cc21386990d3621a61fb8e0e906738f434082a9106601c4030842d087238ac70c8e270cba3a940ad816702da21a46a68d9d020a212c9df91eb1a560b1c167862b1bae36e4a54808f045621dc70f4ea590663a8621c8df2906738f421386810cfe1b6c4198e271a0e19749dd8ed71d12179c16b94b91c5605bc0ac8348906710ac71e84270d0219fc36d88331c2633ec70a865d02de4eec76b81590bce0d24a5c82d6906706f471e84270d321a0433f86970d360c5c154806f1d1233fc680865d108e072c7508145084613dc8f191430bd215e41078031005e007c12f8209106604d46734ea19a121a643408697058e0b3c679862b19de16c4a548cfd0c2e2aac3028cd69b3f00c400f90509abf1a6434d83f71abd20be8f5871f084e1a5c34d82a9105e367c1678e411b56382401d828700ee13dc070820f1b2120be3a39281105d367e34c869b07ee3472434cce9087235a2419c11d02e20cc44198d1319ca34b46868d111a52346c143848705de1b944689260906700fc6cf8833034633a46a9828710d1367e6cf8ced1b36363c03080d9090e4702744c427063e) (q (ReplayFast.packedGroup 6 0x3d8c0e6928307421eb43cc832b021a05fa0ecc07102e205ec035905503d2076434c869b07ee113c8f04291a79a07666f485b11be506be417807c830335cc6ab8d8901c24b7a011c017007620bc01180e500f21c643a281af1a3206046858d2702da056c688884b1a1906be01180e5105e0a42011c82f002e050434d82a9004606bc09a80592bc21a6434b869b1a3a34ac14385b1150a2ab45228509135d06be0cd884d1a3206060b38d26804720bc36d801704820b5c0308141063e0c5c18e82a900463514685865d01160364426893d1a9a353c0cd8719050e06046988ee31a96121c0d78d2f03b2201417782ed1a7a34d40f2806d096e08920d7c67f1dc61bdc1ad902721a6125453541818336022c0cf8d2f06b634f40e882ef100a4f542438d430a9e352a011c82f0db6005c12082d7012e01c436c831f063a0aa40118181035e0724174814519160f044198d9d1a564efc6b443c18db21b6c0e482e90cba20bc00b803b048201c4340867f063e113c224805d1ad6179c03c89510e32297c3a281eb1ec2281414386e313610ba632e86db002e090416b80970d0219fc34d831f062e211c2f3895125da17bc14382791b9106be32e80970d0219fc36d831702da054c0d788470bce25441748dbd1c550ba634c869b092a2c0c9e041af83c20794a9941818d3634646f9884d050e066c0d181a10bde20cc6c68d7503c22aaa011c0971a4a21340d181a11b2e35f41ad81e11bda19fc0a98ac2802f20bc0d780e50046060434c94cb002e0c5c17483c11a3a3e7439187db092211e423b8d290ece52621e0c0231ac60602174c1af0552039495541af905e06ba148c2a9255506be0118181058a367c00b8681035e349432e862b052211bc69142918cba34b416286810c5634ac68b8699299619fc18b86170522211c68f85e70b96265412142919a5a1b6433f868303c207940f38d0f0a2e1be468d8d290dca13ec66041af855257820c0c0230552344c06c882f2555008e167818105d2008c21384371c8236aa011c2e900460b3c00b83170522066c0d781bb1ade34cc01c810700de01e49e9871903964cca148c2e900de060401182cf058e368c0478093002e01840a0869b062e360c69980390782007402a8dab052243b49f293d31b6e368403c81cb08f20b943ab42919b461a043158dbb295211ec6d783c505210f0618f80ac85d306042448023059e005c03881410d360c7c6d68431078236e4174845b1a2a20cc6998d8380a204d2419c6990d364da448c86011065345600b8865858e119e0d791f285d310c416780930d321a6c02a82e91b5e0ffc9e68025033606bc0dd90ed1ade34cc6db8107007213ec0ec8864878348740c042e980aa1a6434d83c0852323ec30b87d50f9a119a0c0c023059e0b1c6d18317055236c432e8dc3105e36ec1748181058e024c36d829080470b3c1638da30126005c36d831f062e0aa405b80e51b6220bc0118181052325f442341819b5619746dd8db90d0219fc6d685e70786519c70d87bd04ea49d411382908047024c34c869b00aa02b41ff802518c9005e18b831d002e038406c8d85253a344200bc82f0046005c34c869b062e0c740c08db11c0e4a74162805b1b3e0ffa0c0c02302821a6c15481811a2a358c6c88d1d109a066c0d18e371a7d358e1628d9f0d321a6c6afc05b07fd345634d8d851b56344c426819b034634cc433c0590269060601186990d360b3c6d5805503020f061e583fe8303008c1678dab00aa0b1c6d1808f1b0a01840a086d90d321a6c34183171b5e11d41e08079000600e469981350366066c6b7851b1f460fdc6b183ff039a36a458983c910ce1d6c39c818105d213ec6dd8e3b1b6d219e6d687c50fb64b747a085c91b6e09d471d8d8287831c643dd8db3279e358c6d692dd1b7217242e782751b41008e00b8317063a0aa401e8d1500460b3c6d8843700f21c7439187d7078223ec6d743c1859e36c41638141062e1f143ed8f411b6e219c1e08db890cf13e428888671add0f0623691fb08e200c41e08dad1db609d423b84130b9e3682433c1cd0d3601e443387191a661d440288135033606046d98109029e354a011c2a9063a0c5c00b8d15007a050436c86db0d36008c6928d13086e0b146cf80790e461f6c7a08d2911f6348c23684f90a22343c0e281cd10ce38dc685402382820aa4417803d1abe008c6d84d5f807a1a6c03c884d0e36066c0d192811c6e4e846a24d15807a36146cb929d086e3444011d3a11abe1ca200bc82f0cba1a0433f80170bd2179c03682430196450c011844900e236cc11993b700ae322a011c6990db6478c018801f04be36ecb3383911b6e36a43728bd4802f19740308681062e005c03694b304ea52e401882271b4618ac32e8dbb05d2023c154846f048636bc0e5861709024a2200bc65d1c3634540118017276d36f634c86970dc63014532860117f9345632e8681105e370c70d82c50c560c7418b929d1b3e0184154846f0486072c68a8e0f1c6634ac70f8dc9007a12047384d158d2e34547088dcb1a5a3884140900114ee17cc53d4d159a2a29dc1408dc11b7a371417483c52175345603085cd1a2a36f46e2893d05d2567a70dcdb91b7636842e6828114ed370e417865d0d321a0433f869b062e0fdc22185e71ac609d49038d839b7236ec6d68da105da) (ReplayFast.packedGroup 6 0x10c4072897f00fe25e479582811e4a3c9c119833719ca3c7a129ce3501ca17242188835000e004403c87190e8a094c78f8ceb82723ce40e7816d1e45339607282f3085e06f4036847706620ce413a8f2f0b92076c9d68f3119ca3c944bc87190f761d1441a8011027133960ed8d0b1216016c12c8103058a07647944cbf83b626ba598c06d0d164b8c08b84ad09652c6e1e384129607109c21c842107923cc2561c1bd0b9a4ca479f400b8012002cab24aab84da4954a954aa1839e2a82554c2dd05560c42103c565040d2a8678f81d1067a3cba52fc47923ad29564bf8f3c948b07cc37a86252b9e158a51dc06901ee0352502c1d105c220124d7c08f05ce49ea4cac2df05ca3cac9778f2892fb0f548e6495585023cf24a8d24f00fd242e971946c921301b4685895700ee3c9401a8233007a00cc9718f3084a3094478f48fb8b9e3cf2479c1551e7122ae1b482d6912b039403d4877886221963978e3490670cdc796482f86623cb23ecd32d1e651e0e92f8f208f03023cace476d84fe3cf23b3ce350eaf3ce43a8c16f1e591cbe0b58f388e0b4dc4304c1bd1e7917be047808d1e520d6c79044678b9a119c485454f80de173413f82df28fa3ca4931877b0f52190c30894a88923077c0eb8f3b0a223c82233c00100164e5a1edc09108ea1cba1e0c0b503b63c7c0a883b780fe38d2174c7791e3d0a46a5c8f2884d33cb4129c15b1e7109460ab8f2c84870dc405381c8845718dc57942299d0a3ee20e6c36912f906be5d289e102422cc20c4c531031105fe072934111f5027644a8955024223ca011c0df08ea348404e4017802e008c0bf8ced035e05b468041af802e33d40bfc02302fe05a40b78d9882ff008c6c6816b1bdd02b61e19466804707dc00b82a9004605fc0e68ce9015a05c46738331277e212c67b8ce50e8e0b1c167927519e606bc67741b384e228ea056c67f02fe02b40b38347004601b40d941cd804602b40b7817f00da19fc0d9834683771b6434b869b0b1613da0d9c391048505fe056801702b205fa056cdef002e34040b18d4702c6008c1988337055235940568dfb10960b1c16787471baa36cc93a81af84563d8a0c0d1cd003e24220a0c699261501269f285e300621092011c017004633c46e3816f1b7d008e00b8023009205040bfc15b19e9050600b8d008093008c0ac81571bdd008e0118017055201240a08ce919ca4efc67381671a010506011804902c605bc15480ad9a4e35949df8d46804707dc33f8023069219fc1a58017059e02b403782c7048607ac0a08ce919e6341c675827b257905060b19055115502b66778ed7089a36ca011c82f0d020b3c16380170cfe17b4011865d009202b40a0827b19de05bc6d941418cba05046748cf319fe33ec0e782e501d211dc80e414182de38542e78a76815b341c6eb8d691c4e38640b1808f05ca073c0748477021a3532024c67f0691008e340882f059e0b1c11f8017063a18ac32f80231dae012422a8dee8047008c33f86810bda1a5c6778ce919e6342467d8d07045209ec0e7808f090a174c6de860914aa2ac4131849504022a82024c09302821b6434086db0d060c7c034804902c6473c01983db048602b465f8470821b0414933402385ca0bb46ec401782fe0384086818106660cc401182c7002e00ec0a082a9105e25e438c871b0e8a49743b681af04d209e42e482292492094c6eb85cf0b62374c9a68dd0835f1a6c6aa884b24be34d46b881b31b0505fe0868181066205fc01182c7002e00ec6c48d8704f2492492e8719035d06060bf810d002e00ec0c0815b02ce06ec6c78d311aa2076c082813923d61c7c4178d9d050e01f20ddc1bb021a06040ad81cd1aba038414841cd81c2005c0dd822b021a06040b382a9039a34f4173882f25c225e20e6c0e1002e00ec554884a837704340c0815b02ce05fc01182c7002e00ec6ab8d371b1233f4425418182fe043401182c7002e00ec03881410d36073412881731b0606cc0dd8181050e375a0ddc02300e204340bf8017058e073412881730d3605046c181b3055208ac0dd80e105d106ee6c78d51037635b2174c02300e204340bf8017058e073412881730d3605046c181b300760a446ae8d7725be0a1c70041bb8376497a148c017045600ec1548f630f061c743ec4251829a0cdc6988d371a7a34d407082e7272107360bf810d00460b1c00b8071023a05cc19b8d991baa371c07082e5272105fe0868023058e024c00b831f02be05b40a9817f041e085c0e68d4683b3023cabf41cd8db61a6c1ae8331163617bc13c8dc682ff04340b6815f02fe351a0ddc74724ea3d8a0bfc10d02a605b401182c7002e0aa46ea8d650456041438281390e8e49d443283b703ca3d8c6fd410d804604341638467021a05fc0c2c1551bdd05fe34d8141004604340dd82c71b9a024c00b8071063e0c740bb817f0b0a08940f2818482ff34ec6ad807102ee08ac0478061055237b443b817f044a072c0f381e51be2379c23c82e70f023d8a0bfc0610af637c423c81cd0e3205fa0e6cdf103ba023c3a2880524420b9c17290f31eea379a0ddc1bb1b05043600b810d050e37ca0bfc6990d3625e47ce842707ee37a2086cd8d01c2005c01182c71b9a08ac049803b063e0c1c15480770e321c6c3bf87510eda094c12882910336076408e81b31aea))) (q (ReplayFast.packedGroup 6 0xf442e485e31e6611a442993471e7511a6a99886b06c90f4632d83932a720d92003c2db0042009c01680651e4e0b7c1728f2b1e52001c3df82a6800f3c9c1728f2905d63cbc1ad82ed1e7e01940038f3b0dea29142588562800f3c9c1728f2905da3cfc3128f350c220bac797835b1e420b7c7958065004e0b6c51d8e3500423dd479180bf020600bc27d8f850eaa1d6c38e87d108d2001c1e38f3323c6109c1e8484580ca2652419ccbf05ca3c9a3fcc6f70d0a18a23a8c1d314bd1d1e35a82710bd11cce17684d90ba62aaa208c47b090a120479b8f331e6a0264423437b8dc23c8c0e780c31e56019403881011e5a0cc4797897906f63cf2008c1db0e3a018c07289af1e521c643dd8009002220141758f270eae38d4a5c85c90bc620d4799429183b6018c07284130e661c6438e87bb0e8a04e4004801108223cfc0248f3308ee20d44d785c905211cce072867d80f2152621d8f3c8827076c03180e50002001c001803b02723c943a7874929661f142e488351e66178c79f841188f60bbc93d422f84fa08ba1e8c0e100f109463bd925d0f8a1c64209800700f9033e95c841080cb1d9c06785491e6e019479984371a223ce2067c5491e6e033c0328f3308ea3cd41e8847b1e7e52a43248424819f3ce467682511e46152479b80e5019e3c9c79e828119fe3cec03f87230fb63d02128c5491e6e03940678f270396078c0f081e50e663c7a072c0e501d220ca0f7c44d1e7101962a48f37019e3c9c03281cb0cfa3c7c0f781e903e2078c7978f211e763c8c175808d01d2094471a843114bd0946128867d8a923cdc23b80cf1e4e072c33e8f2301d21d1c26c8f3b03e607b4399cf2f1e4251dc17587328e8f152479b867d1e4611dc07488450ecd19f62a48f3708ee033c793872f03c2079c0f28e351e423cec79780e509b221622a4c7671e7a033c79382810cfa038479181e303c2079478f8f211e5e1d1c2a4874d23d60014926871f0ea21724823467d99e2033c7938281039619f479985cf086624141758f2f0ff2494403f467d9a1a3cd404880cf1e4e0a0467f8f3b19e2072c33e8f3f1e72343c9608d11a79e3cc2687c0cf1e4e01940e587191a1e5292686c0cf1e4e0a0467881cb265a109c2218f31007a119c79f8d0d1a1f0b7c67b4d0d819e3c9c03281cb248a023479081e905d1119e14082ed08cd33f62cf86250bd133c60678f27050202e467e8f3f19fe3cec241847f1e663cd41e88cf1084e4a34a254cf1817233fc79d84831e6633c4684c71900fd33fe0678f27039607c40f98f1f22763cba67ec0b9017e033c79381cb090e3cec0f882e899e3497405f80cf1e4e33c42e4826a99e302e40678f27039633f47978cf11e7607c489d8f1e99fb07cc79d8cf188fe244479a486581ce038c419c8651e451fe60e581ef03d607cc78f947726a23cea3c1c2e306251d4603b807d01ca10e42198f371e62107c799474783c607843c18f1e8dcb197479b40cf90661d5c0674415905e3cba067cf1f0dca3c8c0f28f2f03ce3cec0f08f21019e034c3a38275082a172479f925f0e9a1fe492947479e4607940f0823906c91b961c886e4882f1d3c3e28416819f1d5c79e8e350396034c6858751050e0a2479d8f251e5a3caca55833706620ce478f80cf1e460784a538f2128ee0b1492f8edb0e8e1d4c7c281831e6a13e4a944415a7ca3ccc20a8f38827b47b409e475183e207cc0f38f1f019e3c8a20acf3d028a3c7c20a84d91e7607cc0f38f230ea2033a20ac0d3028a3c7c79e82750b92072c09e874f23d61f1438f87511c6a10cc03e800708292b0e242847b09023ccc79b8f350f6f1124996473b89b2105a399c08d24cd1c6e0068f2908321724a5c46e59e7a033e71a80e11e5e072c06780cb1a161b9479f8ac30e360a1c7928f2d046652cc67e83390b92176c799868b08661ccc79d81ed1e4251dc92f94b70e9e47ac79887c50e3e242c03c84b1000e104c23e947a8e371b9479f8e3501c2072c6788f2500764b7c03b8f210e321c6c0f687450f6e3cec09e813909b200447998f390bc6108c9e784491e621cec79b4cf18dca3cfc71a80e11e5e33f479984330e6601fc79d871903da1d143c14ac39c6a038479781cb1e560b841cf8289269249ba372ce3501c23cbc0e58ac319e23c840f68f3b0dca33fc1bd8f2a99ff38d40708cf11e4207b479d848715863cbc0e580cf019601846858cff050e3c9479682330e6652cc19c8f330bba1a2c08c890b1e624b04a5b923b0e3133fe7978f3b0dca121c31c80e1039649bc3fc92530b921bf4a5988d124c23c921bdc0e1073e0a24990837a99fb034c2f194aa8e6703840e5843309b2120c399884505de0b8479b8f3f19ef19747954cf1958638d467b8f33090a33c267bc109158638d4678847b09023cdc79a83d1039638d4a5b8f310886478a678c109011a072c3864ac385de0e44797467d80c20bb42e6826384c62014002867c8a9f01bc0de80d528fa0b6c17f82f51e523c9c795822d1586099c3bd87a926c6185c2a78f3499db1d4471a4ce58bc610924bcc2e112f132fe16e89799e56094e07f92e8815301c4033847701ca25e438c871d0f76497412980a91e3e3394793833129723cbc65f8f2899cb10cc14085cf1cd102a603889790e321eec12984890866100c19b815b1e4e117c14080a892f3) (q (ReplayFast.packedGroup 6 0x3ca439087950e321f2c03081bd01aa4ba418082ff1e563cfc7978865051212049ea878306ee32e2005cf231c6a00840058cf680431824032802101cb0bdc97f400b80da002a010cf231c6a3cac010806501aa20f4793837b27be01942b040218602002e41e8f26800f00bc0f78f3303063c84003848308fa0df479d4007840e3c9c0058f3b03de3ccc0328f39000e039443288331e6e3cac2bc82f705e2157479f8f290ba638e4acd871a800f07bc79982691e3e3ce41038f2700163cec0c18f21020600840138007039e076c7918f2f0e5e15ec32b8e3527d63cfc79a85d3078e06349e38f37106a1f048f58ceb1e5906362bd80c9264a47741c6818d204d001e1348f1f000e040c1e88f3f0832499a1e8c3d104d23c7c003810324ce07bc79982071e4e174c31c800b1e76060c790802f0042009c032808f012224d47948f350a2211cc06a93070c4e17c21e8c2071e4e002c79d81831e4207bc799802f00ca0f4404780911e523cd417e851108e63cfc2b186270ba617c449a43d184d20f4478f420780163cec32a82f91e520c0479f808f000e0bcc795886504d23c7c03182ff1e5e076c39c87d10e3620143b280650e1a3c8c1cf81db040e157238dc1831e4207bc79984f90a223bfc79a470d8caa0be4794808f000e0bcc795886504d23c7c03182ff1e5e076c39c87d106023cfc0058f3b03063c840f78f331e7215ec9f591dd1e6a13e477f46558ece09a478f8833000e040c32a870d03b6105232bc6f5264919560058f3b03063c84017809106fb3cd4288846c8017002c793837d05fe09a478f81dd03de3ccc26c81831e42001c08188330f22023c117437d9e5e07bc799810304d23c7c1ef874f0f8a1d240058f2703ba1364031800706fa1e444d7871a86fb219479582f31065002e1be8f2b03de3ccc32a8f3f0ba6195c1348f1f03ba136400381031066002c3c846e786b63cba32bc1ef1e6609a478f810305e23ca442c83de8cab0df479582691e3e07740f78f3309b2001c08182f710661e4420cc1831e4200bc20c437d84d23c7c0ee81ef1e661364003810310ca0df471a872f1e461e4404786551e510b462e9876d05a119560c18f2103de3ccc1348f1f02060d6c79783df264e4ee21bec86504d23c7c0ee81ef1e6613640c18f21000e00bc13e82d10ba63cfc1be8419811e02447948f350c4a065c239437d84d23c7c00381dd03de3ccc26c81030f210b469ec89030831060e0c182d11e7e09a478f81d5011a07bc799800702060084013806505ee20cc06a80ff0dce3cda0c1cf2b030621941be8f270e6e07bc79982691e3e0084013806508ee035479b80f9291238d441e8f22830721941688f3f06fa3c9c1348f1f03aa07bc7998007020600bc032830305fa3cbc79487550e6e060c241847d09f23cec79a84730cae158a168c2d11e5621943c242d18caa07bc799837d1e4e09a478f81d5020601941788f29045a1ccc42a87851e763ce43b980e50ea63cdc16881828cab008401380650caa1e160f787851e650df6016837d0f5221940b08f2a8f5305f43d48736948b15e42ae47a983de3ccc1348f1f0042009c0328485090611dc79f8f3b1e6e0c049e292ff01aa03e408d8e3509620dec983437d905e0df479e4785890a1cde1348f1f011a07541e8c103000e499a1becf2f02fa07bc79982691e3e008401380650f0a0c04419837d08ee035496d83d086fb09a40f7817d0f0a0c0441985db1e3e07540468f3300c6001c08180651a161cdc06087a723d60f7c79d837d0dc2158c25894688f0b32542f3874d8d12046a208c1190bc908be1ad8f2883df00bc8f184270f0a47ac38f81ef1c6a08bc79384111e56219452a467d88863cf49608f30882300b4032867d05e61042117c1ef1c6a1e148f5871f0e9a49342138007045e1ea479580b90cf91ea6213800712aa1ea403d422f84fa08bc3d4c00504c91e1621382691e3e00bc0328d0b16da3cbc65f80b5017a07740e781d50cfa3cec7918f211e561cbc08c8e350f0a3c9c13e84250f52177ca448a451e7d1ea6003802f00ca342c21285c90bbe09ac79f877b0fb61ea424986470aca569a3c2c2ff0f0932fe1348f1f020604e25b6c2691e3e040c9d1467d84d23c7c081867d05ee0bcc17a82f11e7e3c9c7978f291e7a173471c924d0e9a4e8a42cd2551c7119f61348f1f000e040c010802700ca03544238a3b01ae03ec79b8e351e46073c09c926723d6000438f867c8f0b009c010806501aa09a478f802d1a1607740e781d51e763c8c79093c90bca09d2208c4111e7e178c13a47799e7a21643bc4759a76a3cf23aac7590f4e1e143aa8775045a3d8c132830d26612aae1448f3c88cf119c79e4a5f80ca29162a78f3c932b3c9c482cf3d10b3019413f82811e5628ec71a48338042009c032865581ae03522f2c5dd0bca1a2a1e8cf3701fe03e47958e35086625fa003c8591e7e241479983d1000e02fc081802700ca342c4ca85c90caa1d6c79e811709623c7c2b18f3b07be3e543a78f350f8a189439d8f29085e20cc79b4995800e0b6c016827490b30bbc42c8f2e920b001c20a8007005e0bbc6728f3e90b320bc00343d1800e0f4479f82ef0829214e08a833d08d10f4616d8007005a342c1e882750eb7176c5b643d1805e001c16d8103005a019408b84b102323c7c2398f211e6a) (ReplayFast.packedGroup 6 0x3c7c0ed800301ae1d5c71a806b1e5603fc79b8437296a01e2035c025001209a478f81db04d23c7cacc87571c6a1c643ac402584d23c7c0ed800301ae1d5c71a8061100a1c640358021004a3cac3ac8f3080d7000c06b87571c6a018479b948901fe3c8c9c28f2a804b09a478f81db0eae38d400180d7018a030c0038d0b00423cac796833906f63c9401d82830a9221c2010c75703de38d2007c2691e3e3cbc0ed800301ae1d5c71a89552275000e0128f3700423ccc001800f1e4e0b7c3ab8e3504fa01ec38c925d04ca09ac00285c912224d3479a806b1e6101ee0128f3700423ccc3ab8e350006003c793827d10ca01ec03f8f31084e107203dc03d086e2252012c02500423ccc0378003001e3c9c16f87571c6a09f4432806100ca01ec79e81bd01aa0bf4794808f015649ec3c0871d0b924ed420f8f30815701ec0108f3300de019479e81bd01aa0c0c79782fd1e521d5c71a8003001e3c9c13e80b903a2109c7919249249e0f0203dc0ab00423ccc0c1807b1e6a3cfc0108f3300ca01bc055817f017251f47948617001e3c9c012800305be1d5c71a827d2a46498a0bfc07b1e6a02440bf80211e6602ac0c1c5c9084505fe0128003001e3c9c16f87571c6a09f4432806104c502e6797806503be074479d8f23084615f491c856081573cfc0108f33004a000c0078f2705be1d5c71a827d10ca0194213818d08ce3cf43c988270b9a153c3c1864706ee3cba03dc0211e662444007806500423ccc037926b00060c1c79f807b060a3cbc0128f270eae38d443280ab084e119c35a849119fa47e2055c0210fb101ee0108f33004a1d5c71a8003001e3c9c13e8a5e804b0084799806f0006003c79382df0eae38d413e886500ca09a405c8f2f28fa3ca40128f3700f602ac79f841f1e6200f403b87191e7a49742e69262804b009479d8003001e3c9c16f88650eae38d413e826901723cbc0108f3300de11ec23a8f3f1e6a02649b840ab80ca0084799806f00f63cfc2408f350006003c79382df10ca1d5c71a827d04d202e4797947d1e521724931932d24ba1c6433e407b804a3cec001800f1e4e0b7c43287571c6a09f413480b91e5e0084799806f0e090096001800f1e4e0b7c43287571c6a09f413480b91e5e0084799806f00ca121c23f8f3f1e6a0c0c9354021804a02f41348020804b003c79388fb0eae38d4001827d05be21941e88f3c8043008479b8003001e3c9c16f87571c6a09f44328f1f1e5a00942e4807b1e7e3cf41e884831e76002c0b68f3880f700942e487571c6a000c0078f271e3e008479b82df04fa21940328ec5090a0b44055878109b23ce47948f3b0af21584a3e9238804b000c0078f2705be1d5c71a827d10ca01840128f3f0ba6121449a8262804b3c7c0108f370006003c79382df0eae38d413e886500ca3cf42e78433126a1c249568f351e76002c0128f2912a2498a012d05b0c4a009423740218006003c79382df0eae38d413e8865086211dc47d8702801f05fc18080032ada05fc00187571c6a008455582db06023cfc17c8f2905fe3cbc03d842710ca1d5c71a800f1a12023c43287571c6a0184032877f0f6a1f2c4028a050c8a077c0eb8f230dc23cec790857d0abe0a5439884f900263c3479a400f85b60c0479f82f91e520bfc797807b0eae38d443284850902121c7998f351e76110c79e8f31276a1c6439087951e320c4c791839d0afa3b8c0cd800f27d63c8203dc7571c6a2194213808f00c2184430b8f352a4e3cc401e807b0e321c843ca8f191e5a3c8c0a98f1f03b6201424294a91e6500860bf82f91e520c0479f800310ca1d5c71a8f3d0512008479292d11552184430b87931e6a1c74a9393b51e610086001817f06023cfc79e87571c6a0a2417f8f2f05f20b6c0368865000e342c1198021112e3cc421c93b503061c843ca87831e320c441ce8f2305523b2415f8ee283073b6ca258a650b963cca010c23300061d5c71a828902fe0be479483011e7e0b6c066806d000e3cd430b8021276a3cc402d803307920f3c79986310866299a0bfc06d00ca3cf40de80d480073cac0018f3c81530bc4aa9406b886e05fa001c7571c6a06f41288003037a01942e685cf1e7e3ccc17b96ac80071d5c71a800300da3c9c14088c500061ad4037806d00d60d242f58f330eae38d405486e4800706f43ab8e3500ca000c14092e91e4d000e1be81bd0eae38d403283b70be23c9c2f592ed01aa3ca4001926324ba1c6403f8757030638d22f8c1bd00ca4ba21dbc1bd0eae38d41db825184a23c9a20cc23b04e90ede1be8f3f037a1d5c71a806505da4bb406a8f290006498c92e8719076e3ccc24283d0876f1d5c71a8b030eae0eda1e8c4330e050df60de806523bd0dee119890a8683013495942e99e724f3c2a48f31084a244401e802b1e6a3cf41288f2b051205fa128c06504a24ba2148cf2b105e3cbc4648aa110ca001c9dc87a30f4e1c74937890906823c7a128c0ff040f3cdc0f7cf2d066e0cc478f82911e5d063613e88650e3a01fa05ccf1f03b60ba203ec5990b89000e71a88651e5602e417b82f305e23cfc7938f290b9a0a0493180031e6610cc12840039c6a038479188f31e3e219479582f31e4e0a0417b8f3f0b9a0bc4794926324ba1c643bb91eb016a04e4001807d0307109c21c841d1e610086032806d10c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c0458f7e94a7294c09695009703311431b8af0964f2c9c591863519ad2dbeaaf82cd0ccd2db636e84f125f119661cc865896d7192c37b49c38d4a14fc90f404185c2010493689c296071a3c9544ad18df6200c561c53b20bd2afe07a873495571a842fd86b88353026c0d44709918a1c22550c3a325364a52529caa10b8104d6017801f0269292e52586010c0a2e02525ca4b14a52aa60a985889543504412b85c6953b04b4b454a9ba406219a393c52b0242588c3934a89823621f24eed031202e16c481649db93b614ac29389dc94d71efc3304a678c66314252fc9fb0a12306a52acb89165a14244ec49af96de27440ff8b2e932b0bac17390e092ff547c28a432da9aa0cb24bccfa92bc23c524aec4a50a9613724abc6a3094a14f435c96bd09b925560dc8cc292a304a409880329107050c44147558a5e1d524a6c0fd000d1cee241873a92971a9cadc48bd885e22f249ec0e312fd05262d58148906b20d491c49098a56500a0d4c52903511d5e23e9594892f13ac3ab43c18d020f02103c497040d241616592289207024c97540d981b224f20e0c31d038123ee06591b091e713c4938485d833a2172464c52f281d231607993cc916301a490d48ab8d264d9a44ac36b1539224634a967490ef11ecb6548658d1e4fea431c6932a2d216635195b2891714ac245485581ce4e12422c6371d1920d6aa396ce90670db465d482f8a4640523ecc5592b691c0630887008fa317fca1347cb97c22fcc2a18bea8f6b03bc9e647a98d1e1a545b541838a22060a3d3c05724551e8e13a82db24cd1e1606e92be8ba70bb42e940ad885602b21e0c68507811e0e544860118e51e0624f8689289d1de60ff8bb48eef14c4ad0477386424b623b6c64f1cf91d9e94b8e528203021405381008eb311849a6845e8a930dbc2a4475782620fc4268423f84e208fa3aad3992a4e503a3a9c37329451ce629990da8e6f1a6ca2a45d58b2217d42ea4733abc64d0a062c36d01891cbe09094b08e4f048429581a68e3b163c8e781728ba712142e992768e37074c0e8953a8e1b1a443498bd88e130da416c4705a6aa199a381d31b1c6d1b9e152823e8dcb0d1c1a482ff083119f63499414847708ec74946578496193634a88310dae203c3d0864c8cab18dc126880b0f3219369de85b68c8f050c1a54645801217a2318c1f10ac1189e12d92b704bd18267e6862e8be300c4b2545cd8b9a29d22f7c3d523c517364588a6c8b6b03bc058454f8a5641c22a4c34d298912463258e7c86830b141a041c3838a01440e141c780ae014c0e34467812253ca20fc0610e4d105606180cb0449104e38586710b690f46982917706b90f3e088819887830f5421043b794d61804601437d8372334a117c24b045e0cba1bdc55b03e648e217cc29f11550ba699e93f885cb18cc61842d18c662242155c695236509ee155827b129a0b442b490b085a342cc1408eaa84f7252c143827b1d7e15a475d42ab855641bc86e856921ad0aae15582d104f241e42b4911085a33a7c2b48f1a855755148854291a0ba3b6c8fd953c84d70514934410b8c92042a134c31d0ccd099e32680d484c719c48e341d5ac02075434e83930df109461b881c2845f53842dc41d583aa5802103c21f274d07be72c835c83ab1a8c350864f190900160028f891ede0aac7c1418d990a150c655418383da15720bfce930c55031618e83b8817b508c4ae862881774d6c06a40b980da0dea055c3ef09a21a242e0407b894a2b42035c2a52a024e22032ca9b199100960f9856080430a7c317401186d6003e34d939a80171b3c3498abe80131a141a240078606526a002c005222e0abc861400585660ab485c4003846652cc12d96a32a09000600080051e5500060048f27082a000c07f8f3700123c9c00382691e3e1d5c71a8001017e02ec06b82ef08263cfc03b871900225662004c00105d63cbc1728f29000603144228f37000e09a478f87571c6a035c1ad8f211e7a10ec96d807e800f000c06480c3132a000400180c30eae38d4032882f1e5e0b844bc82071e55001600082e11e5e0b7c0034001800202f41348f1f0006035c06480c30eae38d400287791e4d001605e82691e3e000c06b87571c6a002479280051e6e522407f8f231e560a0c035926f052251dc3ca8003000a3cdc07f8f2b29123c8c78c86e6800b001479987571c6a11ec79f85e305d1002600180c9000a3ccc11982690eae09d42f18f3f08f62b0ca448172800b09a478f80030eae11dc24284831e6e522479f800b1e7500060008005000f20bc7934005801e00041348f1f0bde00140ea8f21000e1c6492e9249045d001e00182691e3e073c791948901ae1d5c71a8f9d00fe3cc443b8006800b0024795800f04d23c7c00180d70eae38d4030880524f6491463087190eea001403f8267084e102c2e484231e65002600780010bde09a478f800301f63c8c0e780ff1e6e035c3ab8e3500c220149228719007a01fc0048f30801f000c06480c31209002621880079e724f3c799400184d23c7c79781db0006035c06287571c6a001c0078f27004a023c04880091e523cd411c80011e62225c79280211e6e03fc03d4021800e023c794823901223cd400180c5112e3c9400482691e3e076c06b87571c6a008403dcf2b00d704e4928895680030094004800104d2) (ReplayFast.packedGroup 6 0x1b3c56286cd27ea2fba562c05f070a561c5628353214d2b1602f899d0ab20e14ac386cd158a3024908856e958b017c4ce85590a760e14ac3836724220ef40fb856f15631b4c3668bf90ece2fa2544cb33178a290e09089e2933b0e144ce8edd032a017c1c286fd2b0e0d9ca038321043a0ef24cec6cd0d9e4c8c5f749898d9e472a072c05f19d60a7c31681cd01c9260e33486732959253e250867c922b436478a82792219241e36786ba91a714b436f48c78a5e50d245fc94f20de3a7c13c907887b3256c0d18962816b13e4236406f816a01e2034c8d30a56481202fc05f120e13c4034405fa2aa017a034c90700de01a41ec48bd89d2514a431c5330b0d214e29996028fab05443e6c2a506c5016602c96928f7b12a48dc47a38d3600b4a5784a903311d5e3ab87a319aa180c60247a38bfa17dc600475794d22ab42fa8ab08e771cec789898923291cee4c188bd1e111cb6431832b0cea19ec93945e18a6e1352055c4eb0155143634d8c6709861e9a258c59d0466170a247c39327e511f62848b9e836747340d94473958a290a109c213118d114e04a90bc84273d640d1819d1e9105068528fa5277e3ffa081c52d0a6612ca051cf9103464242011c04d0466008c04380c92956028c20e8102827b1cbc090832c814701a402682330282008c04380c3019252ac05185db0206084c35a93948147013401180870192028ca5540cf83ba136409e873a801b267400680ce882f1434644413b882e04ea0a5c105029510461b4835c804708cc01181619d26058433043d78d1e581c424866d0fe213fc0ea43418d221a4c63a40a188ea123c39680a085ff32946688cdf27ce3302128c95109a107663458151896205420e7c2170a6a09420a8c4af0065008e01182330207013412f8597122902fe20d8411006502de3448a888047473c119802302c23a4c332406d9032181a011c069004606f4042806d0d6a013422380a3016e05a40038346816f01341198069088e028c67f85db028202fc05b40eb93d627e44f689c1115502de034804d0466008c0de8cff2a0201b422980b7022605d205bc233009a09641989532814708cc4b2825e80db008c0de8233009a01a412f81432a01008e8e780b7004641148e7815722d5008e026823304be054418082331d26176c2e485e10046040c2138447014602dc0e78477009a050403483eb03b2025c03680bf16623ec4820902b200e2c6c07587bd25020bfc7a382cb015d0bfe01f938a83b30fbc1f5823302a23a4c2e480230206109c22380a3016e073c23b81d9012a024c17f8fb1208240ac81290071e8e2c6c075803f055a068445f87bc85ff013401382331d2617240a081570eb612cc27c916708ee2c6c3de87cd0ead07660a882331d26176c0118103088e02dc0e7804d028201a4a8081d9022e51a20ecc3eb1d26176c2e4830108ee019c21390412056409403680bf01222c6c07582dd200e49e493d81cb2096075c2b186f52069054601191cf0cc9040e08183cb0466013467e94b904be18742374103809a01a411990bf0282214a011c233009a0bcc12f83eb0206013405b81d9014608cc12f8003055252cc67e85db059e0504213806905fe05447d88f47208202fc01f90070342008a17fc4271fa23da485180bf007e398401141d981460134119825f07d6000c15494b319fa17241678341084e111c22980b7039e11dc0748edb0c9e11bc0ec84931e8241248d585650c61076621387d70faa49e49408b1b1ff63dac7d041cfa07e055c8b140b788a602dc854816922dd052e0ed81d882070264036846c817f0254a80811928d102de0518453088e109c0268141020602fca5c8cfd0bb6400c425874f0f8a46642e480b70e761894a3483d7235502fe213844708a6040c0a594ab0b9203a40e781f7026e028c026806902ea0cc4801810510961d3c3e280bf016e44848ba918f08ea076205bc477016d052e2238453020603a40e781f7026e028c026806905fe400c05f8105234a4664893917908fa0762081c453239e469a05fc233217e0f2c0a0825f02ea16fc19c847310a61a2c30e84b12c61028e8e780a302c645aa051c0a31a16052c22984472332040c0e780e9022201341198477022652e480887a2814701a411988970296114c22391cf084e01346848095019a52ac2e480a3232a468423e8d0e8147028c044809502c6052c6858453088e03a4686916281470334a5585c9012602540a58d0b08a6111c21380bf1a1e028c1548e449a1f02dc3e091eb24be41a205bcb1b2349028e05b8f9f20ca067c99a80a29a1b073c23b9267021241a2089c1132c8a097a0a5c14b02c640c2685c15d02c64242684d50104bd33f667e8cff809a4c2a67ec965088e54120f3c58f03ce161a67bc6fb0b1225342c34be180a6097a5d0c49b0cc5217642e8ba117c133c6222944a99db169c14e862a99d70da414f82d499cb1a5429581212a3107be0f7836480db01b4019827509625912429ce9323a212c43ad4473a9721ad4a9e847310a632fe0cb84b1023532ee04b8e8e9973038c14492c727690f6e140843b07b532366468cc8995716942d38950990b0e14630c36706b9300e76488c89597074c0ee9012949356ec524824904962b2a5f9cc190a5627e25f5c6f921da1bea5f0c03901c201da5ecc483085a4dbc01e92f6976b)) (q (ReplayFast.packedGroup 6 0x147c36b88250f6620e4a2e8d430c4228bc5f39222920302f459c8d4516791ac61ca8123017a2fd4008890113c90e5609186b10d3614cca068d2d0262243476089a5139234dcb64853309d2351c34d940d017a2b7448786f30d0e0e524e4c0bd0be61a8469d86ba921b02f459a8b3713921a8c2928abd0d751ac6091869b0a665034486813109d22fb469689e50a4a2f746a389e717fa1ac41cac3950175351e2ab89709a5b0dac696437baa220dec2ae4d45a9f63eca6a1c9c91d822692480c52912012f9ea7d8be69a7b17ec5fe481d8c96197a404c809103a4ec269dc1311a6d2e7e90c80d4826353f40988b9e97bb02f45ee86ba99ef33dc37b4d378a4a2f2269ac9e30a522f2a426c0c923b506860d0884c9a63155c37d4d2f8d2a4722696c12f0a6e085c27481c90b1e331c2f04d29967216ec56c47718ee22322693c38524723184a5c86b32bb50ef61b383852b0e1f641de821d1a1612743324d259a161be268fc55d2a0d347635186ba8fab03c40584123978a558c091405f80be1f52286c05f0a1932ee02f8cba88a7017c22941d980be076205fc05f017d054602f8150816f017c05b4cf780be33da128c05f04a11e9e02f87a697d7017c5f54a6b80be29aa4a8c05f12a1294e02f8a5296db017c5b6488380be220a54ec05f1539253602f894c8e0b017c382460980be1822035c05f00d521f602f887c8177017c05d426780be099a68dc05f24d5242e02f890a912f017c44b400780be001a68cc05f2a39345e02f94f09a2b017ca08492b80be24aa688c05f259125b602f896c91ef017c47b4d0f80be416a18ac05f0629343602f93c49a17017ca03489580be2252632c05f18c906d602f81b49a13017c85f438180be0e0225bc05f096d33fe02f931299fb017ca804ce380be4bb266fc05f28f9335602f8f748f7f017c3df4cc180be4f4a105c05f041532ae02f93de97ef017c9e34b3b80be4dc2584c05f26e92b5e02f92fe8fb3017c90840d580be0352386c05f237d00ce02f8032895b017c2564621ad922fda2a6c64b27fa0a7c342938723e6060c37b412382461c343928bcd178e18841b5836917a6278c600854c8c431c9405e8bd3145e2fe4600829f2c7d090e1c994e52b8e1572091cac717a6048c5e6870d0485153605e88250e1620e490a87e10a9a22ac59a4243817a2fbc12188250e1620e490a87e113c61534599424397f23004310829f1675048e5e68bd300be0daca618123195614d410b80bd16660a8433f8b09072a0354969811d048630044558ad68f1b18dc660412380be14d42a981230fb21e32668c55329c933061268ce49957148c5e44ad795ae293c59a4ca59c7e58440584c018c6e2b525fcc63317a124666008be5123245fa5f7c52b13c524065178be48c43192c2a98b1b0c424c8c34384d706b62402336d4bf0cda581a5f4c46320b92f763518be4970b0d4ca7b4b3ba70e1bbc26b4adb8c0229724cec64b0ade267432f4ab18c0217cc53247f980be192c32f856f29921fe431493750d0a4fca4f3c5fb14c5267602f86b32a624dd437b46ad813606fa111d36106b244fa05ec0bd0d962f52083d42d0a2902f63668223133a02f408386970d5a2e145ee8393206e14ec2a98bf90eee279c5588b4e8d5b017c083864b29921ab2562c36b1fc92ac6369867302422b12083d4e5133a154c29d86cd020e302405e8bdd169e2fbc090811d1562279c0fb955c820f041c2cc80bd0c96510ca114107817a2b6c27b8107023a0fdc7058b070cea19a4a758b32960f2f7c5838c00820f267408386dd15bf53942839640820f2b6c05e8adf09ee352467186df020e48e41aa8eda820f192c71794c9133a15642118e17020e4e1c2889556820f017c24280670d9e0a8c1ac835501aa36046fe80d7011a075c08382ef2baa030256fc99d0dfb192c37e86f70d0e19fc28b83570dbd22d602f8151116a00ca56dc99d15b6188629685530d121a1428a862116352b6e4ce852d0aa6192c37e84d716360d548c540bd933a12a42978ca509a62fa456d83fb133a12a42978ca509a62b7c56d83cb0c9602f256dc99d194a50e42768bd3133a12a42978ca509a6015456f95e305f22fa436986d119562b6c59d96a9112132ae4ce8adf095214bc65284d307ba32ac6688b3d0b3e3302668c6d10ce251742f9951499832674254869b0d621a2a655c99d095214bc65284d300aa2b7caf182f9003e0f7436986d1149e049456e91e321dd2fa656f899d09521a6c2cc86b30d152b7e652899d095243fca1c84ed04461b345c28c0917d22fe4729884115be200c655812313ce417c5ffc53b18052b7e3668bff18122674297869b0da61b44a068adf149e2d3a655c05f095214bc26994d90d36546c1fa966100661a2c0cb88ce994b5aac6524c8980be3f325cfc05f0a5e12a42a984e912022e7c46493130d0a32243aa4ca59982017c4ce94d9023a2fbc655852f0952329428d83590c5d329602f899d29b204745f78cab1949330689f899c994b11ac4a88c89854a135a5f7c6d30d9a1b445a790d518112e7e02f85531eba33dc58dc5530ded2b1625d922520bd267635986cf0d9a123c5f746ef8b4a11b2111c05f133a1bbc2a986cf0d9a2fbc2ab83852b0e0d9c64282a301aa088c90946ef8d9e2b143668bef133a2c6c34286ef1dba2cc60c186289637) (q (ReplayFast.packedGroup 6 0x137426f813923da02b22b8d5210bde307c2b88bf503fe280a30cc3d50d7a20dc8dd88390fe654842048919220a179650995ac8967106c25985e48bbf186473f43dba6060d12182c3052a220f6c1b9865f0c7239fc1db85ad1ca6210c3d983a1060e199a1ffca8d0c0231da1edc6b511723b240dd8207060a54441ea85c9037a0d141a591bd02ae054c0a68143028a1af422f84610cbe20e441b841b0ca21f7c3f480d501ae0f6c2ef849f096604dcaae83fe947f1cbc51f43ff87ba0ffca90805b0972315c13d8a7e87b737ec7148dc71c3a340471181df05d60f6a182c1bb037a12643b881bb09321ad40de83050bd6194459a834a92333154785430583761ad445c84430896126410381bd068a0d2c0a18145029a035432885e90d0221f418287bf04b6017415f80b0860b0c1443c82971c7e096c02e4207837a125427882070cbe25dc5f746318d6a48e4318834a8ee30e3c3b847cba7fa562a3b8c39101a91d6e1a28349071e4e3a392c41b0bbe045c08145ff809251321eac69f07a917be5288601175516b652d8601177912ae51c8601165d0f5635183b7993a180454b4395980233fa129c5750cbd06ee129864f076e18e40dd853b081106ee129864f076e18e41ca81bb0d361ad425584091cfe0f541b984a90eb646f2255c2530c9e18e41ca81bb076e1dc41ea840887f715840f6851a87a71ad4b648561004a243a129c39503761a6c35a85ef0bd606f4330865f27da094a1cac1bb09d206ec1e984ab072a193c1db439583760f4c1fd84ab0c920e540de86e10d361ad43ad84a9260e158c59d890e87f71ad4b2583fb08c912ae35a85e723c60fee25583c928a50f4e29986890b4230041fd9452872b14cc0de85890b0e0e54328820f1a190e562998bf70b121ad40de8d4504e6083c06a41bb872a193c0dd864907a50f561db87cb0c0a17fc9d48a9e87a7292c1db869f0d961c9448c41bb87a60e5431c864f076e39fc1b986490ca211a40dd821f08a506ee1e983950c9218e432783b71cfe0dcc234941310721f7c204853b0d3e1b2c32881bd0376127c08c85ad095e0f541048aa90c0a17fc6a18b3d15090f5606a909f281106ee1ca86390c9e0edc204853b0c923b241ea83d3282620e43ef869f0d9619440de875b0db206ec28a849b01aa082455486050bfe2a142e68a8f13824812554cabd12332fe4b0345ad8232040c259858b032a32aa1eac39507a6176c32783b7282620e43ef8639081214ec32886b5037a2fdc06a89710a3e1b64345849f15b50f4e1ca86390c9e0edc73f8373081214ec32886b5037a0f4c23280090696056c0a28bf701a90f4e1ca86390c9e0edc73f8373081214ec35a91e307a60d14a35834b02b61b6455443958d6a1adc2d684f7123214ec6a283d506620dcc37f83b7072a18141fb85cd22ad0f5635a89191a8a16b491c855b07aa179c344859f076e5acca90906317f2292e30285ff14e9246635b85ad09ee1ad42e49511076e24641b986ff1a8a0cf4198902f1bde17bc8af84d9019e18142ff8a8e92331ad448c8a4b07ab478c69d83d4949754441db85ad0d6a179c2cf8a4a97c30b4c5f082d494971b2c35b84f707ee45cc2e686010c0a2f943928bf9145d246635a8d448b5b1ad40de85ad1a8a09cc48c81f31495246635a8d451a8e24648f14d478b5a1ad46a28273037a179c2cf890f149732ac32f45ad8d6a35142d685a10bce24661e98d3b28d516b6a8883b7149616b41b9941310861eccac183a08b5b1ad46a28273123216b41a34919837a197c0a28caa8b5b1ad46a2827323c6179c2cf9511076e0fdc0de83370b5a15fc0b6816f02ce162c24d80d503ea0824340940d0322096c058805d10f916b61fb86b7037a2fdc06a89710a3e14d48b990630b9a16b466c8605123135162f591650bd1347e0ff956894274b4c0909569142620bc50743b7876e181468f4adb95b6350e30285ff0b9a12e45424d3b8cbe06f433082531a6f005c92b4d2983d602da68fc5ff155d15fe2bf865e99b357743c14bf997f22f32600d053099d2ff68c6882497ef268424d866695b72b6c5e64bf58d3e148429f96868f4f1e9c2694bef8ca20352399c4a90e652fb64558b628e1b07cc06a46598cb21c325f3d3ff2ab92e7e1bf92d72aed1c362788d470e1a2e7a4acc37f12b12f8e296858f0b1215543864bdd8a5644da09bc6b5093e1a24232834b080604dc2704b3d8a56148c50645af86e616ba59cc12b00651cce34d8732966f524c1d044bb8d961b3466c432d8942048419684ba966b051406a4b318a86102256ec1ff0587150c3b341a5834a0b0a55ecd3713c529965f78bc493cf13a429985888f971f2c29f854b17c527960918bd4939314fcabc49a5aa0e347c0f68edc921f07c40f684690695243696a834a91d714f44754123872a5aac0914901870a0d9c359950921ee39f21dec64b27e64c8c3428b3106bd0e561ca81230d360d9c1c283bd00221acca848e7d21ee55da310c3670e6d0ef60918395070a22648cb83670e6e0ef21c5ce7d0ca60e2ca8494df11322fdc382439597a62dfc1ca862106d21ac66008bcc8c43048c39b8bcd180215345fc4395872a1ac43478123121a243c4d289011d821a3c05e86211f660dcc91c8a64934b02f42f986a11a5214a435d490f824600446a1490d8d1e1a6c05e9183281a) (ReplayFast.packedGroup 6 0x9c4139863919fa076412c81430ab65914633849f023210240808c6503ea0cc483a4409ab8a0f742048a5f16b2275c0348b628813504c20488390ff631522f7c3292b1917ae2e0936d0b85179e260868a8bcb4d1416a45e1918a19922eec275004621340b84251992606f42e086890b3a0942232c4650bb317642edca5d0bf62f3a2ecc6050bf229da2d0c1bd0b8e170c1fa8d148ae31a640de8d15121617022afce932b1514761a282751d260c6433044dd89623a4ca43825888e716741a583bf9d2652cc33043498d0a0d1a0bac177157e05d2134c3bf037a521c134894d01890d1e1a48473068d130e2a1905e894f16744a8449785e625d223ecab3180d11ce258919c88cb0194a82955f00b6165c35a81bd08ba324cb25827107fd1176a16964488371acc1cd8d3087d314cc34d812f042e13a42f0858f06d6503466381c887af18e4a98430ba0be0c2c91143d597ce571a1e9c1510a390976018801f04b90cf61bf8367037a0d341dc83bb06860c64190930e84d70884589406580ca09ac19e43b7991a32a219ecc410bf629d2135c5f30c0229da0ddc7d115621f4469e8a6280cb01941a686b506fe09ac06281bb067905e60ba817900964d7a19ec3672c150c160de87d9257603520ddc1bd0c921f6433041378a4e29ca05bc0c70abd02ce0638560810b0e6c1cc82fe81071a6c254868a80cb02cc0dd806509d606f404180b7010a09c42ed8049067a0cc409b845703ca0fa44a88174810b02dc0dd80650166020c32884eb037a0edc182845f08ca21f40428143025234a406a43b78376019405980830bb20e4409bc0b70376019405980830ca213ac34d86b5037a035404284610d16130c09b827b82e60ccc0bd4137837a335433340b7837a06ec25380b2810702dc0a281e50cbe13ac34d86b5037a04dc198817902ea25f4041812910fa179a09bc4eb037a17a42f586890b4616842218250816f13ac05b81bd05fe19942b881bd09d602dc17f86650d361ad42f48cd514761a242d185a108c2125c441895102e502de17a8660816706ec03281bd247202cc05b865107ae07c422e40b7a47206f41e9827304e2197c275849505fe156c0f684a90a5e146c9cc9439092e04a468440b38376019427581bd016e11f405981450bfe523ca2682710bb60ffa059c1bb00ca02dc23e82070c92194431c84eb0d361ad40de80d5010a117c230841b009217642ff83f108de050c44183ff119240f42618153026e13ac0de80d5010a11840f784dd01661e8c11a829b076e2cc413d8a6e876f11cc10989ad0c02284209bd23907aa0edc72996bd026d02ce0f784dd053602ca23ec651037a0bfc0a2845d8bfe513413885db07fe0c16275808307e2117205bc65f03760194182814508fa09c435a81bd0bba179c34485a1092e254443e8191016d17760dd8065060a081c0a280c708fa09c427586b5037a106c225844312a205ccb2b9399204e0a4423445ad99224bc2182c47d04e613ac0de83050cca15c62b88a3b08bd15c61388273083617744a887bf120628ec1ff825b07e2017223ec6b5037a17a4344834b092e050c43e43058d6a06f417f82730bd217ac18286890696053423e44d1837a12ae3df866688fb40ec22184d087ff1a6c2569468860b1ad4322406583760c14139806507fe0e4c0de81f307ad0ffe182827300ca06ec35a81bd247211f432483fe88fb0c1423e859f0f9511f691c81bb00ca06f4182827307ae1ad4487430580ca06ec0de847d03e60c14327865107ad0c16032847d03e60c140dd81bd0cca0bd41c983d688fb06ec35a88b900ca06f491c83d30ca20ffe48783d78ac2158c06a84f1043e2f8a1e9c6b50bd20024318834b02a6094c589430583761ad445c8065092a0f4a17fc49901a901961eb830505fe0cf4198837304e654441ea81bd0ae21af441c88430f321ecc03286490cca335418386490d6a167c0de826b27fa28ec0b883a1023a12ac23e8a27065d01960dd951107aa15c410386bd10861ecc41c87df07ae0c1417f833d06620dcc35a81bd04d61dc404285e5076e16b41ff80650746560477745e586e61a3c0de86cb1cfe18e433283070f7e0e844ed8bfc87af15c425985710376185418282ff066209cc35a81bd07ad15c60dd82ff037a129e24c877088fb12ac23e89de87af09ac26e42ff85fe0c1413981bb0d6a0f5cae384a70967192432f44a7840e5484a8883d50d7a20e43ef81bd1d9211a40ca80d5010a197c2ed804908b60f74253849f09721e0c66c8a2a894f145436c868a87af06ec18282ff094e54441ea82070d7a20e43f986b5052211a40be83d7076e01949538c3487af06ec35a829102fa544463683d5040e1af441c87f3060a09c413981bd0ae208240c886190c7234ec25985e710fa020c22d83dd0bca22341eb45e5983e17941ebcc5519b20f5a2f2c82f0bca2d6a2b8c17d040e54440de80d5010a137430c81990c72006c98b8d3b017e116a26ec23d0203319406a87bf0201129e10395c485ff06ec1828273037a126406a81cb092a1224a8886b504120bfc0ca84690b3e19243e542ff87aa1adc35e884110065484148846918da05f425385ad07fe019417f96071a3e5252253c3d50d7a210440188390fe6548430c8571094e44142f28c54894f1af441b87e910721f7ca9086b723ee516c2509205094e)))) (q (q (ReplayFast.packedGroup 6 0x56c7c685da84a3000c03286b3037a20d42e1859d02c2171c2328cfd04230e4c323420983e20d2a103c3990ca654c2093c6850b3646f4a86410384ea0bcc16940e587521b7a054c59707ea0ffa001c0e500ca049c05481bd0006294c017842526761254278845709a23f640f3897727f21414162936081cb019409380a9000612540de8a532b12541435a955f0c8a13440a38495040e13c40f985ff08bd000e032812701521254958933b00060c8c90b80f701ca13c43ac40e5892a541435a955f07e60fac98d82590962550cb2284450206163a001c065024e02a424a877300064ac40de80d51fb208449fc8fc5247e11b4296825080071dccac4933b0d321ad4aaf83050712000caa1944d068a1c949c640a9824e01940de80a90a66324c10480e5025a0d1e256833d92a243fa138c3b50b1509462aa858a8413006c1fa813d0b41050e2928c2e81cb019405480e50bb104f66498699037a170434486850f4d039664986b52a0a557c2cb88f481531adc0328043024e0824128847d150e0d2434f80a90cce039412082cd02860f74acb852d0279050e10480650152039412b865f0c72094423e812d02c206f42e086851a2a39fc0a1956a81cb0194054825127f23f62054c12704121adc032804304a204b40de849b015219841348257268a09c49018d0901ca4c14ae94271837a17049c486851a2a45dc0a1847284d31c242e340a9824e126c10486b700ca010c128847d04d204b40b08699037a0c1c32e87bf04e2095c0548735059a18749be886f08460cf454d8c8a867b01940de85c10d0a34540a3956b1cfe504c7c688431d7a2e0a138c127037a08243df849b00ca094409681610b861a140a28771069509a61a6826884a31174032420980ca094403281270d6e010ca0585eb0b3a0584342833d037a0d1c333866109364dac1a2859908420d2423e820900ca50b434c85c70482267c138434780ca1adc021940b0bd616641a4847d068e08261ee82088693299430285f9113626c2104c6cb287a581c2f982092b1a2a042508121137e18d4504434780ca049c35b8043281617ac19e8599084211f42e3824126560d1c138c15b04e10d1e0328127281611f42f5833d0b3a05840de800906e60bd42ef849b271d09c67c68a6520c609c4ac68a4315010cf62ce81610b321a141a3834b195e0eb417a832309363f62128c031003e09645dc42098d1e094441c86bd282619bc350965f23ce2dda0bfd4b902fd05de140843c824f05dc093806508ca08249c483f306d62dec7e282592402063c8e8420982ee049c0328465037a08f4529812d06e2095c017917b0ab6082444a818b071e258417f866684e31a7c83193dd2b1908561a6821512b109463ef8825097e2a020bbc06508ca049c0bb85c30d1229820bbc1bd0b8e029467e412788ca019409383ef09d609420b1c59d04ea0022093c06508ca54841388127037a1a640bb8a53025a050c19e83dd06920e1c12085bf077e058c65f94dd06d2137424f8687023210241a589610c72147226ec143037a046c739819109ba10443df93050cc9137624c8451089e409c5904163a87a1af441c87df023a059c0b184bf0eb218c4328848927ba5a1c2a18b58870f019423281bd024e05dc5298349028604b434c85c327f21a243428387069645dc3b88499063e19921c3c9751d2658621a4c33d07ba11940de806502ee294c0a1801b025a54841388127070e0d1ca1e85c30d0e09041b48349023a046c83a85dd03221ed41a1835b0f7e0b521a4c6bd10721f7c25f93dd16850cf623281bd00ca05dc5298143005e04b409386990b824e24344868506920cf408d84dd069645dc0f587bf0a3b5b1c3b844dd837a25d474980d314d50cf60b381632a1905de03284652a42049c0bb84dd07ba0fcca1e851d04824acc2af833d0c39157e35e88390f32548430c86730cf617bcb03451d8d7a20e43ef8065037a170c9fc8d1502861474540906316e2581a28ec551097e481408e8cbf16b6142450144dd837a1a642e085c70d121a142cd931b11625434212815b08b612643b88472867b18e428e875a82ef09c403284652a42049c0de943d067a0fcc1c385c304821c0c959817709ba187431c855f0eb718c43288b311835194663485fb150518c662d85fb14fd157e1ee851d8d7a147441c867b09421e641948b4489bb049c7ec417789321144227817b02ee2134987433d824e01940de846504e21a642e085c70d121a142cd859d26365a94458845b0932157c3ad427180ca049c232834d04e20fcc1c385c309ba0cf209ec51d094612845ad867b0946128409e8a028a3b506425c4387837a0d240a18d1484e31dcc0de85c10d0a16741a4851d070e4e3a093c46500ca165c13995050d6a557c32281bd04e218c4632812719fa2a7497d8edb0479049e0938b2084e71ad432882730bd1191622380232a8518c603284652a0a06f435a86990b2e0fcc318812d03b24744a0f855b05220aa4a9082712abe109ca34849f081218e44b284030886111c3228665059e297c88289788c8b127ca0988390fbe1e0462a90632346184c7238c5c8c630194232941f2abe54141f983dd25663b6cb22849f0c3354842f9965f14be2d647f08bec8be7504c83188390ff62a02138c46500ca507caaf950507e6165c35a81bd0d321114227954312ca) (q (ReplayFast.packedGroup 6 0x2e9e05e8d031c2e10c47124b938dba0b625c1d4c100aa0be25bbc0bd1a6a3fb251fc1ed01a9258625f80b912c10d6636a8a6d240a28fc4d44151950a34240a883590a352dc63678c3496c719a4741490d921a54ca5acd3a52b1128065d38b01140211cc63740b181622c6465245efa52a20dc8dd869f20fa17e42f385ef2b6e1452541ca83150215445734b3d8b3a05845cd4b358daa2c8625c8a809637157cb2f86ba961318dc5144b078d964a5441c8a75238a28a24b8c6492b111c76107897103e21c7222dc3bf08b6048a56dcd1503b116d62da8e3f0b1d019603289bc84ef1d0c75c82771da92af615e924b2d01202640495a4839b07340cc4ab38a4e2b8a558c0c9062e0bec2324aa993f214946194a9f8492289a54cc0ff093923ae0ff88ea89e313c424a86672562495c51d875887b305b40b783d895072a0431a85511861072627881c915052a5e49c8b0693831a4499c434986920f2c9b046ef8c561bbc3164051a982014417c45f98d7627042fc483d9ece3e1c7258f79107a3d12547c41b1a152a36133862a845b08b49424a878456311a542c03308d61822541c0d5041e2f8a53fc6a30d42325a53bc66b144d29ae2518c5894c718dc5744a5faa6a313a52dc6cb0d9e330a528c637159d292e06982a728e1227e2af8fec8237064c08d41c989e21b7491840af815e05ac0e4437d8d9654ba0c6c18d06f910ee44f843b2ae63c1a521cc130c6e2b8a51ad48b05a524e651a8a4318e9235e49c88d694870f8c6224a3587c63062518d11d226a0ab47cb4a2d99ba332c2a18c9e945714a46154a278d2247a2509d2a5196d25562b08516831b063465e853d19410df60c68ccc837306e41be89550a7a329a508d33f11b128161f18c108c2f469430b912693bf120c3ad4213842639424edd0a50862428221ac8d926ae0eb21ecc3d91249067e7a78e51085a3d440008435033e3eea23cc48308f23c0a21acfc9085a3f2a1d6c3ad13b610d421b8f1693b73c3c21c91a6937f3e0451a45db8b3a1712109c21304f2176a4c1ca35146228b45988a3692fb15a473b496d8c5618b404c8c88875b461c8c0843b1df90c6618c83ad054e31822f1c5e30845185e30b91ac92c341f4546473b858a31ea01cc039006e00021dfc3bf0e750c161828eed22d610c48b14143957a25b40a1896112fa45a429289fa92c3258460e4143828627d24bfc6d50be6220c2928c2a92fb30d44bccbc912eb45a461748e997322e2c5bf9169172517e62fc89ea83cf14cc24a88e903ce158a4b9c9bd0a4a2b9a4b6c6a303aa258629289ec92bb1acc58d41a58daa4a8c18682470349222ea6c888b0a4a25ca442c4a9110a0f2c28d49498a4a27c248cc9ad0a4a2a6243ec87d28d1243e35191b48f070a0c3c14903a73204741ee943724690f2634c83c888271ae441c883b1016104a33bced705b112f633b84bc91eb025c04982d691bf18d47f648dd8c2a010a080c2ff0201236e9bb87bf232203522f2c6d50bc922e6a6c88dc911b0fbc44688de916314c4acb489b9a2a170a446c53309d24a3c0ae88da8fa31b343e848878d9a1a3ca3a48858952447a095c13302563452441c5291fd91fee1ee96208fa318d4a2c45f38be627ba3abc391121d06ee0dd87568f971a9c4ae42638cd2098a3a3c5a30e8d1ed64438834805f00bc8bd43418d1e0d023d3c69523e91e8e366940088271a44209478380c249121d2c5290749119e0338466883f038c20f476b82121daa3c0c0931a311d6e219894880d7025c03542d18d9a0b42131c6d104c51cf60738a048e4b59dc4424709ab0a345a381d4cf12d919ce4e58525168d19b664c807b196519460018fed1306318a323d39d186d191625695928c63415ca1d9265105d04de09b8a6c8c3304f44f945ff85d63e9a2f2c9c10bca17e62928c0e8be714844f845ef913627d22f5c9cb0a562d0a2f3c9f70a56305a2f2c6d301d5178658486f68bbf0fbc2e343b7a7520eda1e9c19507a51776764851883230e5c0c883648bb73bec7a58f53209d1766ab88c1289bb1374609418d831a14fc64745a18d320afa2b8cc6b1691157e4fd852b183514765398529134d137629589f2897f29b429589a688fb18d453c447383fe4a8a1c4c52d071111962f282d287131a141c4445d81de0b52204c5332a250ffe56a863517a10f6e34d83c98a665032167c2cf0bc10efe39e8e9b1df210d478143059fde3b9c219915c84a30784aa54211a636066209ec525185902e633686730971019631a89f6800706f400180b90176019441a82510d6604f4096825702c208442b840bb840e14cc20d84e9017504f603280030d6602e4128931b027a081c0de883507260c121d4c6990b7e179a182c6b3060a1bec0a2855c827b14bc04185bf02790e26344855312fe2c6a1c3c3712b2d0d262369360820752e4081416384822242093c05300ae072208bc5972a860f24b2540b980060194128812702c60e4c34c86b30b7e06f43458207106a1bec182811703e202e417f83db237a1d62182d4ab0695058e00186b3024e019434c825100b64e52093c2510006019410381bd106a1acc34c96a5060a049c1cd80850cce28ec22d41278b8216740b0816308e6055c093430580060944032942d072606f40018065106a17041e0859b0d321acc8f28161040e058c23986471162) (ReplayFast.packedGroup 6 0x1b548fe43d381960f4a458c9012aed0cb6295832c8a33146445a478181e21e0244fc497069520ce0e08833070a0a5c44c9197198108566938214839b09243974051853e53045c180510036231c0e69428913711b40104215a93a085225fcec1097e41f243bc34d12b1102618e8c56842b01a4204821510ee2a1c00185bb1d8228da43bc21516a51cbe1318a770d7518862dd8af2842b102410a872f0c42000c428869b15d20d9cabb817d0dbe14bc57393e715c91cbe10a840915761cbc3c48003252a20e4365889a8e5f085434d8533241a102410a8abb00064a5441c880b0d9628f42de91c507ba19cc38ac4e9273108562048069042a000c43b872f10a21c543a1ca4324b604844de472f8e86000c94a88390d96471455d440980d2311c0348aeb0812004444f440980d22bac44f869b00064a5441c86cb0d1e22c4204872e916317945a58247069a433244fc06914ea000c10a929510721e6434f86cb09ba1aec5218b4b13e6091c93f489babca471243bc4bf160d2196b538b428e87542c2f5472fabd2209238acec11575079e9cc81e68ca3281461b45e5961229d21dcc3670fb20e041dc4519812a026428c45db985a18dc573447d8a1228f2185c3711161040e254946880d3557c03481030616170c344937714c2294a185c0690d324fe415f41038616040c034847d06e222c457e45d7a3e232ea23ec47d020608f4034447d86160f26359848e8617301c03440a181be0282081d54100d101f631c95c080d30c2c081806900fa0f2221fc6990d16129c26743c98d661a64ad494e50eae157425491410106598456d859b07ea23a2185c10300d20636ad480ba80fb040c35980690d32533c03e859907ea1a2c04184ad054a0d220a1c8430f6621044018c3b172a0c2c4fb410380d2177c9fc8c550006040c0a18c29031a0f742e285db0b3630fc6268bd50816255c4a388e918690636a1e86b91082200c61488430f6620fc40987c710721a3c6288c3f189a2e644a1894513f62f543e88595235e102c487905f2446474c2eb843f03be09f443b414380d214cc0818003287a1ae441f88130bbe4fe434c940d2cbe0f240c68c6d18a22d4c0a194a08793171434488bc831b4fe403483f50a665364432889a82070f2438a859b0b3a1a149fc847d000650f435c88370fd201a42ef8f5b06d2040c32888e9121a0dcc2f2882b2a7618ec0c6465188fa0f249fc943d00d20fd4328471588fa4fe4a1e80690b8a44041e4865180d20fb436580030d7220dc3f491bb107e204c2ef8f5b06d228d414d8033119e25fc2f2865100f625e2328cc1d18462fb460f43c980d20f2423e45e58e2a2f4223ecc5527f2000ca1e86b910861ecc41f881300d2177c32887430b8616742cd889f16ee1cbc23e85e511d32544463472f8d7220dc3f4883f10260fd468a872f20fa179428f88648e5f1cbc467c52f10c9227e2cd859d0d121d0c19e472f87fe1cbc38a447d97ae11f43978aef08e627da432c19711091d0ea6c888111ae41f2397c63515ca45a45764715989230c46588c248ca350f44748b948bf3531c56745e58d9625fc83e435999a21792034c69900d20d64052820704ea1acc1b483932c825394a068507121913c65c1807c86b350f40018c5506b21ae4420880309e229546068c1b1822130c4f544f1a87a000c1ac86b910721f7ca9084f12d1a48122f7cbe713ed13c63a18b4486b301a41b485c7000650f435c88390d32234c35b85e50fbe0f741ac8c0f183601ec60643598aa248145ad8be7140501a662a80690bde13c49fc80a50b8e000ca9083dd0bf20d647f68e2d1bea056c0b395a9197e33f22fcca812b1a1afc5f38839137a1f7c31a9205184913c699d918909e117be2f7806927f21adc27b800318aa17e4a9086b30d7e3fb443288410d9a36d43d98803169e2bbc1238aa314ae0c2c4d945f9aa421c522f7c06919a21adc2f293f900061c541acc6511fda1b3c3668b692482318a034c5c707ba315403493f900060d62034c06927f231545ac933a80d34fe403485ef18aa54841b980030bf22f8c7f645f98d7e210c3d99521150256345f3847d14aa5a044de40b98bf21a7c44f40698bde4fe40018699287a01a42e2872f11a614b41ab88ce80d34fe42f780030d320f74a1e837312c2549c469852d00d21ae41ab849f107214643ef853b017254ec2af45ef8bde171a034d43d12c214b4034472f98da1adc2f28b1b20fa1c56540958d17ce01921acc6bf1072210c3cc87df0f660d645008a812b1a2cd4397867b2ca226f2369ca6507fe1aea2f7c5c30d321a149ca804f287a5a141ee800302c246f459e86b90e2a0d6205ccb35097241f45bc8b1a80d301a436a86d30bde157a034d43d0d7220e43ef80690da202e45bc4069a87a1ae441c87df00d1258635c88390fbe1adc63685e515061aea034cb1b0bde01a462c8a8086b30d644b04a01aa4241f44b080b91401316690287438a1227b213bc40b0e8609dc753406993962d0c0348b4498af0dbc1a692fc82571a24095909498ab0dfc62a46e58d121b925fed45f2aee52e45fe4c55aabe0d342e180a502c20022062c34d018930be1fa8032980f1adc0214bfda5aa0d0a5f7c22112b12dde1ff8b76815f05940574bed8c7644225f3c12129ae4b2c35c447d88fa28a25f2c6992a252f8e83e86cd18a1))) (q (ReplayFast.packedGroup 6 0x422c846952701f2166472f94429293473c845460b850210cc305447588ea4a1a498c08f29f11eee3a287bb09b2120c4cb83de92330edc509490f861a2af2483d09908663a52481c5f513612406525819916c923b632f93a50ccd17ce03080671dc90a6e5c38ba5176e2efc5d685f3178508fe14d823e91d70fbc09585c091c7330416c48aba97246741ae41a58a7e06920a0c1412089119634491010959117622e8464899b1a5445543478a6613a41a384ad07da13323ded2570ac50f3e3de83cf21fd0cb6123832c894f1b3c47540aba83602ac64984a6915716543d1488b8d6a5414aaf811700b623b242fc6a72b96217c8b4488381fa05c221dc43b1fe11fee254869b2bc6591a21fc4a927320fb421f417f846605fa3f1c17d06d259023eeca9707ee433a3d7c9b50bee28823c0ca23024231f23b3cbfd0d6a2e7a3a9c12115151d0e57f812113891c5612594488dd3150c35386cb29b64f8c38b46e7969e092c5a7824d14651aee36594da8ce714dc0998059212919a609983f1212914961f185248c430da4333866109361dc49fb83d08c331b2cab7452588161aa490287dd0fc614ec40985250ded17ce352840b0a861f722f2cab315d1139635984e48bab0e4c9fb45b5abc601f22afc5f3120228aa292c6390ba91466069865a89cb0e4c1a244dd8a622f6c28c44d58062466a02fc18f0a6250740e1805e897f16ac209c25b04290dd631b8a9e835314fc0d484fe86b30f742dc42c38d2218dc12691c283cf04844d941cd849626ca0d6c9190a5226aa0d4c19d287506962a18a0282a30f8c2a8414389ca079a09fc29f07490376af286ba80fb085403480dd172227cc03e8c3703fe57a4001813f188e30843b382190a761d4a09fc003042a01a406e8b9113e601f461b869f23a606a4575830d14e901f606e806900fa137430c815101ba01a403e84dd0c32000c94a8837237604fc0d68c42827f01f403480dd042a2e445a589f300064a5442187b310721e1c5008aeb034a29d203ec06901ba2d2c03480dd00fa311c00189f3126202ec5f38c1280fb01a406e89f3000641f494a8839106e1e643f991bb18422f74609869b0a6604fc3c08aeb00fa0cbc12385e480fb1cdc0348931023a050c87f8c2d093e1a242a5964d00fa13f20d6cbff09ba1864254869b1116572c620961328d60cf20a8c131188d050e2748533095245049cc8c0102a242d4373826f0391049641b884323761ecc94986e881d727645c48b2d1716238c5cc40dd81d6037409281431d82073428e8ec10006104c4a183dd023a231cb4c81ac839b000c06e81430b760494075805112c22ba4294841312860f7408e88c70399050e09280dd0006579483e8b530d660e4c9f98b4f0d9a050a127c68f0f5a1ebc5b18824824b0374001821500d218cc127918d18762e544fb8125035307fc1b4869f252a2a848e9883906e60c1c3ae953305b205f40d4424f81d618dc36a821501ba000c034805112fe25845288a6303fe0b0c57241ad80061aec3518a6e828728bc5a2412598a21acc61281431ca5037607585330d36000c03480dd035a04fc12785bb024a1acc33496991fda50344b94125800627ec4a38c510d9a3fb429281251869093e0018b4f16a61b341ac41ad81ba03ac00181ad00a2093c1e48b5286b31acc3348b450ce63472127c5bb0c421acc33481cd95ca1a8c48341ad80d201444bf40dd81d614cc34d800300d2037409f907d035a16ec1ed81cc824b13a4299869b000612a4a7e91412732300408e83dd10fa04945ce8c48839b000c83e950b145106b6001869f0ce62d3ca4883dd0e2904fea06918c81bb000c34f80eb01ba014409f84e9120504fe001890f09525364299869b09d24504600887d0ff5037607585330aca000c10a86d50c6e0734028895914a213a42da80dd03f201a42f2824b24b608c47b640dda52a210c3d98837237620e43cc875d15420e9c1ba80dd09d214cca7e90ff09aa2b941ac8ae681bb047492d832f035a093c06e813e86b31a248e8964d0c7218a20e6c00300a22582075c00301d654840e68359097e1b343198fec897f22ac4fb435993962d3c5a486cd0c66220a075c6b7097e03ac1ac855e81d712fc0e680030d6e1d0c4a489fb13ee3344366863301d525264a48ec11286048453649498c6622ae60b8bdd18491d0e5a18b4f0d9a18cc45544bf839a000c3a186d5097e17aa3a1d29510721f7c3cc907d0c662d3c60b85b313ed073600181cd0bd616ec3c08948839b000c03487430f0225fc4b081cd0b76250c0908ae2839b073451e496192c2272a3c0c2f927ee1e04265497f87922a1a455c8ab16891d0e001821500d21a7c83e92950c6e210c3d9897f131a28042f28743157528069fb95b1099516ce090832f0b663fd24c6cb89165a048492d8a4c92ff08544ec89bd27ee132c4bcc3730cd70c1c38946698d3612a41c4868a8c03167ca3441cd8c022aec4ac81cc88271a3c209866b0cd23eda483c5bb12e6241c57349618b7626f2471c12111c5240e94a88391016243c48194388ff7243c9cc8abb0ff62d324acc6371575255e090894292932b8c29589bc92872c0c33486752469243e94a907d107225cc32a8672910b16ac52f46e78b4e1b9a2d1c52f110908fe2d1823e920314844a448e98a46263205fc095017d1d460748750916b) (q (ReplayFast.packedGroup 6 0x1d64678815b0be6062401c80790e461f6c0c981e31e82004c84441e3a1f2453c8b885ff22c1064e8a690f522ba45ac4ca8fa683133a447708eeb1c863b9c4ca808b0ea101e601c80788283051c9b982410236142c28980770b961cc40be83072632000404c86992bc6540ca0e87092a26345401985c128361a2c764823511661084a12862b242e18e40a08189023a053c0c94189899e056c1828b7f13c6062484480131d210506a0e81e3099e07a421d814116a62d142a18b4882831a7418286c103ea08a40a08c3d03fe27e20a0c003258a19e433a822d0ace15a40a08fec845b30e442c8c1e8453579c114800311224c040a0d1251f4a0ac40a041f583ea08a400189db1d3d08a688a8bc283eb4abc1d387ab2376314c61e894b184d07a634e8b7f13c606249578ffd17a5078e08e84c9032723645998d35065e1e7c3b089e3034e2dfc0c4c1ff1795051e00085c32a3e197a0a2c685113e2e8a08dd3190002182c32f410f82b6117a03bc0010cbe547c2e091d1079656ac03b944301321a645b688d280ef4ac4333809900ee03ec382845308b101de296858b0a220d92000c4d70b324e2428291d100021254296849b114a23bc22c82511a35000626b938927f247442828599013200040a286b500ee225c08d810f022223bc17f81f502be05841a1411b8d0e166408d82ff284a062208dc1470235062624c8189192a051c1338660831312642cc938927f2016c0c982ff04ce2a3414c92b280ef135c9c491d100024fe4282849900ee051434380990b32506c22784510912172c0168233046a187454686390cba0624a90886703c60ff426b93890002474428288730289078e357833b03d2078c114895f045905169c493f900b61a6404c859909321a2c0ec8233046a1cac0a28a8c845b26d44db89ad278626a203bc05b273e4d1412a84dc8003135c9c493f923a214142cc8699114a4b0c24e84a908b203e434580010466225c0888115067205c2000c4d727f214149c491d10b32229434c84a908b21a2c35783cb0b96010c8f1876f093a03fc07c80f301ae4b0c3088001045a187431c8293056e132403b8197112d01de357869d044e095428e833b13060b7c51880771f12420c89e8ea90116120c156407785c2099438c878f1e323a7c01c807684cb1dfc92e829504ca439215bc6af0d3a116429784a9072a089c20f833b0c1e0adc8b742938d5e257c21e833b0906019c4b1808b12b6181c42a82930c4a0ab40018c26855b445c81582e7215d0a4e4af84c907b224941499117029640aa149c003145a17f44f4422d89ae4e241e5849d01fe08b2000c4d727120f2c24e80ff000208b6ad5866080031a6426b859927124fe48e888a50952141434586af00b60f2c8f1849d01fe03e407980d7258618442a084c9052600049fb8313045a43f47bd90e320ee3afc170803703460ab43c2422d845a089c12c4313a28e0b7e0018a7a845b0b7c132877524ba1e4c38c831309b63bd41cf8e9c80033f7c0008fe3045a3f6a2a0c2931dd22972149cea312c644a478d91110526451a21ec43d0a823c2413f8eb88a830a2413e9106887b44f476a828121d5107e5378625176a440c7829139083e3e4c21e8f42883f29cc01b85450a82107a312c4d9107a408480d8e79052640a228ec5f30c1e265415b91632122446c8b891310906074c44e9246856f265415b8eeb21f245847c780371f4d0ade4ca81df056e3b3c89689df21cd0ade2f986250906147404582b7248d14767b9875b1c850ade28e82ad14f60adc6e796068c4b44649428f8a8c1f453c770914b225643c48a880ad890602b22f0c0e100fd14169c491d10a2214141e585e10cc2182ead583648c0f2a443038289050243a2303ced104fe3ad22f0d38927f2016c2cc86990cba1b7c31585d385924bec12c45cb89ae4c8c32593890cbe19848e885590e05135e98c846e890b3014605863b181110be001872e876f24641db8c9c877b096c34c82a1269608f21ccc4211f190c460e388a685db4e24174923c85bb241c21584391d2d098632594c90ade207407f826105ba135c34285e127e50b766718559072e4c8a130c7f9103a15bc07f864b08da1bbc018801f0f4a338c130839700fa09b61b583bc8397063c8f9417f849a4dfa06cc6952a3102b607182df0eb5004e848843300064fe42cc85ab002641fc056860f0c0e0a042e4817f20e502b6848843327f2206c391937301b23d7a036c5cf1c71004e009862520f64e249fc805b212206f41e580030b560b7407182890c1e205440b925d0f2649241889073055212c498d8032802718442d59091212602b484484850b96000c0368e91002610cc83f82e30c86072c30340ada712508c9fc861d046a016c2cc9091037a363405641cb902e209a009d38928464fe430e823500b6166484881bd1b1a004c84480ad92221ad40ec91d08027508c84993f92122100c2198965296641cc00982810ba501b631c865f212216ac136874f039618e420189650b96000c1769087015a01b43e142ed8b5609b43a781cb0b96000c22894511809072e0de842f2116423407c816502b23f1c806810507be04e484781cb03b615e406a908507321582136c5cb00061f1440d80ad210e181c2178948802716ac17690910006172c00983c304da421c3bd881b0c163a443038427085e) (ReplayFast.packedGroup 6 0xb3492b83af03df4c6c0f740a58042197c052957b0e0a009a052c5810af6199c07d865f000a1a649a9827100ef0b349c04005800a13cca204005800a197c17480050442087c21a802702d605b434c940d27020294034955f1d2601da174c355041e087c10b955f004215ec2bb845305d20ac465d80d5060201a4625946f2cba18e429d856308760d94765966f08a243445f9837d18a5114e002865e88a34e641f6833c888f12141be443b8d4a1aa46534355800a083c10f865f0127342c0348940800b083c10f82170b0a15f42c18355287e01a437d86f719ee337c32e8269012606f400243558042160c2be8585092a0d54217c755020d0f3e2cd85c4820f135c0834355842e0d541078495079e066400d8bb886ab0084034955f06aa160c2be85dc86ab12546298c4f043e083c2be8c4b06aa033431d8c3317a6108c613919f1a1e107a1aac94101a90ba6066865a80430ba40104213842610bc7a7407798f229ea010c5990b8201dc29691d10b3200847e240778b324fe434c86df00ee174c31741c99f523ba47e0407783921984a6786670936099c2cc88ef0b824cec03b88a523a21c340f588a083931664a678699284a10ec1aa85c123a20724469435588761664a6785c100ee229439b83550c3a197466a892c88774fe42cc862f058a3f1221ac5810aee009a217cc4b152a102c534441f8ee20d921fec2351fe50fee5248aaf164a091c5ba43df82823692137c26f02c10f669668bfa877b14ac5f343b99786334c0ff8a2483a31a9c2a184a10d961a4ca6d894f0c32213c1be871703a203a43f7847b05de043426f420184025724a4a43958b32008412a825729ba11ac0194349848210ba1a1c63910110ce60ff82190d7e0dcc5688840863b0e4c0f743139416102c4f442f78d1216fc26942eb8a962ec2173c2ff09550a1e29a807c8477247411d828705ce3c7414190de85cf0a241428eae850f452476f82872189001600288e085bf47942e142b7819607b43a6803285631bd48bb406f808a4dbc3e087c523d61c8c0379220855b3c6439e878e85330fec2ad4295820a0f7a149c6672656170a119d37b259e11d206fc0df1a42027a116c5c900061832113cd4d0dbd04de1138137045a091c2b8422d844e08cc11681372b8a548436a836b031e571c1b18373051e243a132c0030b7508ceae28af72a41089ea9082270bca08cc8c295c52d86571c66d83732a7614ec8994251831e50a2119c003230908b6a468b8e8453095412b8ada844f1794a90851f288908167e98e6504f23f720fac533218107a61a4938883c738ec85b862c83b71a4c39641c1832e2a120d8c7e5097902860d891ee806f0ffc94c4027806e07042c38535014201f443192b117ee25dc06a8027037a38dc80140378b1a161c01b8535014201f455f886303b6016c21a41db806e16342c38535014201f455f83ac8383218c2c38535006e2a22050d22d0141068650883ac81432d4443185870a6a07044318c190b0e14b461980a103421f9c82b41c1983204844fc41a184821232050c0a1245a31149168b5110c600dc050922d17a629ec301824b0fb90286a2080370141057653d8b51048e2bc2050d55f0cce171c459933f007f23645e940378b1a25dc2c38535006e1b7410f803f11ea1efc06a82fd08b900fe10f822127024cea01bc5870a5a07048e889770b1a08840e0933b1342161c29a88630aca49f417b8427242e0aa401b845f02d2057426881da806f0aa4213844708a6035426880271c6e3eac01b803f1ffe419c0d08f12807f02848d24037806e00fc73241dba2d6525c8b380a11f21070699d89a10b0e14d493e82f70a5a163422b846123f605a40ae8453044225dc90b84d11fd245c4830916b22ce3e444c3915a832b051c11e41938e862b220a3c37f0a92517c15194812aee064c0ca814701a9064e1bf834d0ecd05de1a6817683130ef42e1417786ce565ca40957706fe4c7c1dd832103c20ee20a5c25b1b7205065b98141162e583c5644147843a21da0a0caad162e2c8a09dc1f319bd046e067947281a32dec27840cf8fbe1e647e180a98a5616ca029c367053e0c740e08ceb17c239bc26a8053240254fc304409989aa226a03cc00310a101b635a869901524e52035c3730cd62f82006c7311d91000698c846d0002199c34c811b0a262be408d850b0d32544c08d818f001900e612b8255006500360a39319001a004e12b8708801b05040a394b326e6046c28580770b961cc400080992a06065471b8ec90e0216649c4942501aa28eca21805b1a12485c06b842700d6089c009817319e2003403c87190e461dfc3a2925d0fb600e4067806d0f763f5c7fc81771fd501b68028fdf1fee01b47ed40cf820a0624425813903b6425a01cc039019e3d04811903305ce0a52067d045203e40e403690188073404c804900b00da403a006c0cf0072003473d897d1ccd00360068ef51e0e3c44766847702950036082847903121d3c3a487db001a3aec7a08e8a801b00345da8f991de100360ee84d9027600342e782eb1ded033e7278e631cca395472e85cf019d00e601c87d70fa61d240688e7508f206247338e6d1cd6074c4984189820a1d0201cc18908f200e424987651cee1eec78141899e0e3c4423b8492807311e42498e991c92074c0d1820480274e246848227084e))))) (q (q (q (ReplayFast.packedGroup 6 0xa670c8027885a383a00ed0a1213610b474f401987de4e22002c005003214b45898027003214b402685150aa60072013d3190051007600c8027003900865648aff0326076a00ec0190a5a1a64a068019009a591400c804d003a14b401084d70a2a14ec01586af189629ec6278bd318a6309c2fe885e80570064296804d1f5e008402d84d70a2a15e421f802a80b700847ec402b80ee550401080b1003214b40268faf003a001424d84d7020e573429d85550af232ac1378bf314f6312c21d965d0d3243443b89661032e0d14345834b15b6166c0ab814d019617f41cc89f900b600ac10281a3117d032e2238c0a80ef006429680210d863ef44768579020d0136254942c803b0064002801d21963d744ae849b151d007600e86b711b900a6010846e803b01a401080190a5a01342e0838928de166c344950500520074366800308de1454a1e8fd9092a126c2bc873507321b4a026c06900b600a434c80190a5a00145899685043d00a600c84a9117a00a400c888d004201a4af184a929b20904001869907ba168c2df81970d1621f434e8fd90d7253f42448839107e04743cc87c7065e2ccc5a691af168900a60988018803b006400e81310042006400e8069095209040019645287a1ae441c879929fa3a1c5a740278a5a2f9200ec02100d2090434c80190a5a179c001940d169e22442f78a80803704840ed401980ee007400c84e90d0a17041ee869d285a0084b2286b30036000c35f8839107e1f7c40980270aa22f1460d8c15182e45a46064027986a2f2460e89751861006e34c80190d0a170c00e84e900ee1704b42809304b2100427983dd04822d444fc854f1831006600c801d09d201dca1686990d1500662cb859d02c201dc00e8019009a00a400d80cb012a13a45dc82410d324e541e084f3004e09648de837306ae5394310940d10de0c1c2bf83bf16fe18e45e389a32ac2302c59b8b40819713a45dc869904b24a841b695f0805300740b3814f0d32165c372401b803a13a403b8019177209042ce859b285a13cc00d93090065006e4738c7f012e47cc46b8891128100660108005009a00742ce801b0052171c12b80570b2e058400c954101963fcc0138005004247fc36e858b0936107a065d2d502e224041ab91a880531a64150801d09e6165c02d806900aa166c03b84e9225e0f042ce804d000a032c0b892d50051032e02d806900aa166c03b801d09d244bc00d8597285a13cc0268027000a1a640ad80cb0b16199c24b83c1028a27e410981eb213d032e00e85970032167424d81610ee246f2014c1610195007601480930d0a1b0c0148093004e01dc00f8597084200142c485330a6a1634026801d00d2171c462912f02e605ec96a83370197084c4fc401d8052009c00285890dba006c00e85350042095c4804093a56a170a014c077004e00142c485330a6a013434c80290b820fe454d817302f60cec9714029800a01dc02680270b1214d42998bb90d0a166c3618597084216fc7c68028809b01dc01380050d3201342e185c70d0a013c4f39394809b01dc995804d0cce126c0434077804e0014ade402b9ede3df413c8e4c80532f1c5e98b3313c62f745e24027804e00a403b85630f7e00aa03bc027004207b40f9855700ee024c7ec955f16de0b141b0409383e600140138899042d01de34c8027004210042ab812d0052198433385190af215d4134950504ae1c741a381131c6d009e0148077004e024c41a932f0f7a02962bc8666812701dc0108027158e1ef42b185190cc1009e03b8027005214ec0498557172e029432986f5195630cc0108c272cba001434c84a514f62d44578815d061a0a8455489f901960cbc090892d1831032e3ce87970f161fc415e84ff051e4f82052cba901274c1c03b87bd005200843308563167607b428c955f07fa0d9203bc0932b1201dc002869904a619842b1865f03e215e40bc409380ee4c1c01480210ac62cec0f685192abe0ff497a40778052155c052802b8cce19843298caa804f01a401385750dba00841fe8667005658fc3de402b804e15d4333825300d200841fe802906421f6459d81ed25e9009e5f2806900420ff4014802b0aae009c32f86f503dd00ae010806907fa00a498387bd0cc2158c59d81ed06c900a606580950ac63b7404995890196158c03b87b5003200a4066918904b200aa066c09306d21a6410840938196158c03b80290186006404986f52b0a096203bc0cb0ac6030c00c86992ace53dc2b98a4509ce13bc36f865f0cce2ee41d880768057033401482750056478c0618019010e01a44cc896b119a09dc48942178aea1a6436f836924ad05e69c681788423094c36f420faa92197a052c5570fb1009e2ab82071955001634c80050b0a160433392b1004e503490b4027800a161433385810af61a641384005800a1a64013857d0aee1c1433383b50dbe0b348c4402780421a6401384950b0610bc108820f042e2534150869907560dcc05281f7110250340de88d7128223fc12783a2842f009c2c186990422083c1d5800517ee1984166948484231a648ea4027804e197a107c20f042e008436e8587092a10bc0028699281a0ff41088364843f503412c40a5800a008434c80a50b0a15f42c184d72ace4cbc36486c30d0e462c28a83b3043e198498291770a3250340f7421f8e76) (ReplayFast.packedGroup 6 0x4320dfc02f03a100ee017803a836f00bc92c419d805e21c200ac02f0029030601780c082d700bc4024165833a1daa0acc2eb1779041600283692b2e2b7c13440f58c6e193206dc35b037d03361fe8c8481030e4c359800507920334a51406782420cbc0ea94ba8097180c38a4035806a05948b74035806a020407a909101ee3b5c7c88fe90096019c9df903080cf05648b7404ba2623e4415482b322364acc8664035805e3b5c7c880870e6a012c8668fe9006a45c47da91630906019c394876922de05640b5903115964244051810509b2036c0db8f6b04061e4489882a9073a0b6c19140359dae021c02580351fd207840514035810e007c01a91e322c500d601a916b0ffa45ba0f0c16b22dd019e3a4916f02b20a548184035805e22bc8ad83c300ce021c0258fe90e6a433401a8ed71f223ddc214872914ba1ee48b783e702b2277412281050e0d07065a7824b19ad03963a98a4681430484048c40d065d023e14f81c12851022e002836b031e08f42cc818906c502262a3864110d900be0448375005e20e435e86a1126a20d41ba802f1072504c04586bc811b324c44d408b8d4625ba017c8e501ca1fcc3cc8787011a0244045808f045200bc0508241065e0ca408e867b118e235416081e11245028611483750f0e022c04780a0805f08a41ba80e50f0e022c047802f014301a4497884511a900be1ee8241048624bc3ae802f01420dd435b800504c224a405893e910fd090e1ba8799065219e440580030b7108a60728369227e00bc072837506d2248449183470e6e24a210ac07716090396072891a83c31b5428140e581ca024404687f327b61d74017808b12462394484825110fd0396072839911aa09043c380a10116023c15d830d1159039649787870142022c04788d5108a53fc451402f926e00bc1ba8003042a4fba017c3750142078404680e51336504c41c87f30eba263c34c8003011202440348005130a14049f4897b1126063cae3802f057e418419a822883c30dd400181e1042b208441d86be83c303940f08935125e0dd435a80030122022c04786990b2e557c13982152a52448c7d082cb27e108562cb80932a0a557c34c83750d6a000c0448091011e4b8c0ec846f046a448a0f0c091011e45644a240e587260394b648935072a20e440f837501421acc0018005294654c43ab863904860784449833913090786048808f07550396b648935072a20e440f8091011e263c2ca839307ae187a050c0e506ea0dfc00181e1014223f41be9413042a266a1bfc14711f9078605088fd06ea504c07281e111f208563b6837e81cb0dd405094130006039447e821513250786120824b049a0dd4050941311fa2344419889c81cb02841ba8089076a078400280e501420dd4a098375011a26044c593e712dd0ed600280e506ea023445d88c127ce22da1bfd45d12690396050837501ca504c1bf8917236e23421bfc3750006028447e82158eda543c49a40e591fa0dd410a800301ca527412d40e5811a024404586990ee65a7c9a28fa11f223d5c000850b01c9078641a8aab1269028647e883902ee0284af6881f0eba24bc9f7808d01162bdc0a38893169e24244a940a1876a0244045814728be55dc1bf89050e76096c73784d52a9e11bc0f08d23014206621dac21506e90ece03483b186fe517c1b3873b20d90eae2ca861e873301a41ba439586ea0e2600186be86fb5694a2393ee86eb558c49f436d853e50a49fb850b06e653b4316436583e624aa1b0c4f32c4d0d5655d8251168d0d1e9f3817d285109961b8825104422e3210bc4050f9d037606e8217068e099400185bb13ad0d262d5825a81bb1a7c365863704ca000c03c80dc84cb0044132426d89525aca102c205118d099609b8637149e085c5a98137080d085e1328003042e09b4008813684db18dc7f686cf168e0d54596863706921afc10b8fed0d9a2d3c29888430f66210440186fd0a7615ac24494bd060e0e841b9826c842f18dcaf2821686ab000c2dd8e7d0c7212445a786bf1072207c9d8828f28bd0d261328b48868f0d1c120819b00f90d1e00185bb0c6e1cbc2948b48868b2e0453d833b188a2e5c57886912b1d0cee4fc8b9703fe30f219bd2b705b10a7601885a7053a0ba6236862e85bb103c6b442cd8b2217dc1ba42c5a332440c1408f04857b12a42b142b59abe543213cc4350cc509de66a8bea84e3001412d426faab230ea134c6b306d259041c9963f29ca07b42eb86f8834b157c001868f04d24a5441c81a504de41f431a85ac84df2bd4587426998da000c58688df195906960d285430a7e4c743e88c8684b3295c4d981ff1545094e36b89c10f424ef2127c3712ba108be5a780032b49088629f88e88363092c197822f03621e7a10fc6332bed085e1a4807c84271b3c672417fab5e05fa108c4b102c1007616e801c840b0dac29b94d3031e0f2c23794292d2901060ff81211dde1f9c3d987630f420e9c1d1928b00820cba03bd4cf00ed05fe31b817e83df051cb1a41db8a462d520d1c8b9026d00ee01d878282071a6c081417b86e2236a0bcc52905660ad4b1d414f800a2f320a6ce6f033105162088131858a281a089c4c507ed041e3669474819b1d5c2ae40cb91d6010a058c019008501de1ca80d080b758a4463402ba00645148878f171f5645e485481a31cb5)) (q (ReplayFast.packedGroup 6 0x148caff4129802600aa08cc25d0569045e1c291972b0e08743598d24822b1b3c58e40f5a93a00ac07a4111a4121afa080d17d0ad903d61c5841281bf00d418240d7831207a2046c6cb2d3901b606b8699281a01b4009852f0119035e2cc801280db004c02ad4cf01ad013e5ae80808073549c14c4013800a0da408288c3009e1704009805500721ad408b40398026013c2e085c3020a001434c806d0072324c1e692e31ffa4d9419a804309ee04d40ba403987223d6c2e085c306d2527400286990072037c8f9818b023204540888e7301ea0c7c58c82cf05a9037e09885c280db013c2e18105028901561b4812d1156024c2e0812d1eb601b2009c04f0b820fac04985c31d920da409680df00aa004c1e98ab125220b9a02ac05501bf013c2e1836901da294c0c5836305960a5c65a810080ab013ca0d80de809f1a1409481630d32165c3448411052e013c20c953306d24a4452981971219013e08285970252058c0b886850b361a643448411052e106402a9563009d0156486801300d1013ea4e842106d204b400285ab189605cc12b85c72bde0f7402783f500aa0a6c27b82d9060e06440e488d909121de44da8313058907265e38543181506468d58f15122a07220b9c36902e505c62cd85970252104414b83690d0a1a240968699083205c40b9c725069505c600282570b8e01a402781710d86312c5fd8aa50bfa2e6a0b8c00504ae171c1fa893282c704a4a998369252204140c58a532ac6010a094c597020a0da41e892910cc20c7c3b8403f8d6600fa07ac735044a05c206fc0050d3214e4a06404da306013206bc59929ba0a7c9b08a9d2885034e3679382819b093407a40c780023f12040c0d51a16198417a86f88057558c063802a807f0e6c10494a28057001401f86b307921a6411e88b11d8e56a4a7283930eae54c4685802b23e100fe10386b3007e56a404094e50726139441a855906960bfc0ab87588193083c330403f896200fc0b040c7807e084435980d2807f222441a402b906a013400286990b56108ca1684f7018600ac0348003263647944cf9199234a3c5c103890b078e3b6406a918701ae55f2015c0050186013427b942d106a108c1e486991896031c37c86531a1610640158667147600fa015c6fb0a765974868813709122a6496180f301f200ac05e83d8805713dc7c69685054e2b14b42920309ee2a6c01585fd121626fa063d65d018613dc09b8373018e032406686610cce0ac424492c301f22fc406f8f8d153609ea06fcbdf178e2e1c59f8bfb091627a2066c3072a9228ec5d388d9170e0aac59f40c7a90a2a9a061c0c724ae2a9a051c3ed079d013602685df29a202ac026c04d0d660f24002869919262a9c06180a30952037c46383f5119e345416f8032814701343338005154e03e4330864f0c725aac35986990146170c0348689047629ea051c3c907fa01340028aa7018e4c6c18e404d8d660014649804d283e0fbc21280a309d6115a051c65d01fe1be437b81f305ea1c34a6c855c809b033405186b3009a462406fcc9312a2167406f40cd825e033206fc5c30a1a1702066c0110147001454c96ab1926478c09480cd0faa028c0b18bd31926001454c865f25620c1499582931476171c2ce8623032230ba051c06900064cac182916322d63fa47c8949708ee028c06f416391ae068c4a0806902c6239a094c0050d66013413b8011082903360028a99256201340949217019904a699588b30b8d033664983c92d5621d42108005153203341df85c10b8e2f1c05e83ff05ee2f4c28f8a2e819b033443a86b30d32130424b80d3872646f2066c04d0d660014a1c817324ae0cccaa6404d8792013434280cd0b85013634c95f9070a034c002888f009a0fb41fa86990df615740f896470b86167468a8129056d01361f78005009a2692069c6992bf20f2400280d322a63212069c0d3071a194ca7741038172040cae381d08207040c0e780b903aa07441c980ed06d60e3c1c8864912e20bfc3328025242e017a0eac1030172074430a823c839f1ad40e7410381720e2442187b310721e64001841304b601f41b596c3031e03b4ae3853106e6040c5678abb07aa086408e81f7065e0feca9d853b00be1772081c25b00fa571c1b9838910861ecc41c8003017e2e44b408a74817f202c32a88650b7a28f205cc6990b2e1ad434580b9017e3d6c0818464839f0d340f740b98d32165c35a868b017250b2081c255047d02fe44580b9817e040ca0f8203026e147c36a838910721e640348241065e047419486751eb6000c35a96450b2e01a412a81d5283e1a6454e81d90cb204640e780b88407165c08185c107ba02fc034825503aa507c1c488390f320904194867b0d321ad43ef84b9181a0da47ad8875000a07646088c0f0a7a215c60d41038206165c049806925663b6a081d41f017e0e2441c879900d20904194866f0cf619d43ef80052a0a04dc1ee8b21294102fe43a8597017e01a435a8003000a54145a481032cf6156c1d491aa817f21d403485970d321ad404980bf1db60a44ad1823503b102fe0018389000a2d245a995050b2e024c13986990d6a20dc8dd8b4f168a1bac59883730c7200044b287470bd24d5c05f84452a72185a0f0c3891072000c347882520fa2dc20eac25700d1074612d807c805f00bc156410d805e) (q (ReplayFast.packedGroup 6 0x1c401380370d321a5c34d83f7075a13dc2b280bf01e3005c46540bf9c3e389c1198e0e817b020401b86990d360fdc014c071013a00a2013c6990552096c01340af9c1210e4715409d813a0de467d409d885610cc67c4027813a0aa40138081006e02bc7138d2b1dae515c6838e41024502be04080370d321a5c00181411a2636c476b8b10804f02741548081006e1a6434b8027015e197400195bf028221840c08126815f0aa4040809d006e34ac76b8cc71a0e383c2168e1923c6007c9794027810200dc34c8697084606ec70c8d2b1dae331c0138d06813b0aa404086990d2e027417880bd015e552432e95bf0376104c09240bd8552027405e82f10db21a6436d869b1b72049415c810707f637cc83194a7026e163c6ce856502ce1c6c1188226817b020434c86810cfe1a5c0dd84b32cd221ac2f840af85e202048f1932d084600c482e82a6814300dc34c869b1c4e10a4434409d81021a6434d83f7013a020434c86810d2e1a6c54b80af00fa0284996862f01021a6434b869b152e0aa48c68003020e1a0c1c48839017e12ec7f687110bb102be0408037085a0aa436c86990db61a5c34d8a9700fa02f41578db3015e33ba05ec6d90db637540578cf2814336b41578dd2813b36ac1578dd0810350142138081014202f407b80fb01fe117c00b86990d2e096c0a0813119de36140b3815b013902f605e80a102c502f605080810d2e34dc05e801727024ba4adf86e3189502f600b81248143109c36c86db000637cc0a5816f02da0282040c681010250940a78d37108e28ec06a80fb01e202f436c86990d0219fc36d80170966197c12d89110eb2012403e862f237a0d6c0e240bd8d020204a12814f1a6e03544798a3b108e1a6400b84b304b604c43ac80bd02ce34420a7c14f02c71b6c1a6813106360c541c0820d0775053e34c80170825020621386d90db602040018df31c5605b422680a182ce056c6ce8d0705ba089a040c6d90d3219fc36d8697029e005c190826b164e04940b1817102ea028404083852cce1bea050c699002e096c34b814119c21a6c050817319362d8462f878d161505d634b8c3c82e71b6c2a188c31b6d028634b869b194e2df464080a119a505c634d81370d321a5c3468a1b142a282c3d7808d106a28920b1c0170db209ac11e414f829e03dc07f86990d2e005c32f825b028204940248da119de0a0453d414f9a6e1b6c06a8ce305ea0d720a5c0031c5504c634c869704b60f7a093ccef087236aa092c6990d2e052a091c4371c1d02f634d81370d321a5c03e814119c20d1204ecd53081e34ca01bd563006d0266053877127ed00de5e98099006e02740a7868f017a16ac1c4883917f2209204ecbd3013200dc001809d179a0e2441c880b024608bc5a78241275621941f4807c82472f4c04e8163179902760028037813a2f3409180370a3e0e1c69a80368247026401b823d1a6900de5e9809902461a3c05e80370711048e04e8bcd0132004a04ecbd301320e2441c85ab0d1e02f45fc8825026e004469a409997a602740918099028e049c3478389107602f4098870b0d3e1ac49fb8373024a2dfa0b1d50b14b904c656a851f27ae2992093c09d13c902665e9809d0132048c1c4883723762b544f28bcb27ee042c1288373179e270c5e4409982462b542008681002e132c128809882470e2441c8003179a1954599409d97a60e2442187b3013a0f24002804314ba278c5e5817708e62dfa04ec3c9008600145e9821515b22b844dd852902ee2b3456e8bc6803714ac00d4091a8422722020c041013a16ac0488123024e04dc1f186b302620d4c50494f50a4a287a098cb4f0a9e090441986e6824f16ac09183e3020e288c5a78ab50382153a048c107024e333c04e8107169e1e04651920b0121049eb4b8040813b01040838b8518f9010660b8041020e313a020c09d026e1acc0938b4f0b56489c09186030081049eab385ab09ea048c30189b2813b049c3688b4f020e1acc04e8ccf1782288c0ff80cf0f5a1ffc1d1837315861bea04ecb4f0b5604dc35981310242027441a9227143e2824292812282632d3c2d581370d66489c09183e3036226cc020caa314ae01045494127969e04dc098812704963d9432b4127969e049c4d982590cea1e3439387e3146504c65a786910f3a1e8440786d70ce216dc1258a78824f079c1954107824e04dc1e48003071220e43cc87df02c6041c0988171169e0484054894282e3049c0b18389107204dc4434131824e04b40b183c9026e05c43668131039a2d3a0b8c127025a058c1e48389107204dc34788250c6627da083c16307920e2441c812d024e04dc3478173020e27f20b1c3c902520f241c48839025a049c09b868f02e204b409386b302c614240b9c0f50006049c3598c1106722e220b8ca190d9a55a4412416381ea000c5a489d106722cba0a2c389107204dc09ac68f104a04c636886cd11222d3a096c3c9025a049c1b896c104d104b611e812782620e2441c812d040e106c002853506e205ec20094e7002e082c06a8127014e189a096c1350006202c0028cd107924634096868f2d322092096d55b0dda55c409695a4826b000c0028cd10d1e290c09a88250d9e303a09ad55b0bb21954571413180fa09c4ad482070d66106c66887bf01aa2e84327807d29560e4c486412d8bb2) (ReplayFast.packedGroup 6 0xdcc9fb8ac1061a290201ec03d18560124308949d069e30cc03e836728be08d498d890080932d1ca4e834f186603d461a8005028e2c5403c8cb2807b0d3c61980f5186a518c01e834f186603d461a86ff06e6031201ec565069e30cc07a8c35028e069437f83732aee517c96a886b210100ee5a78635158100be5068ec10359009e3088ae7002630b200fc55f002e07840e883690abe005c03e8241071220dc8dd8839101620ec001801f004e09bc014807b0fea44243098c248053311cad28c50804f0744013807c803f01f400f8027a7ee50a4011c3910299007e1728c2c802f041c1e4839329461acc3ab807d031a1574003852f281a1cca003c007003e005c01e816f004600bc038844b004d005e01e8007002e00a4715802f003e001c00b8697009237846d98027050a0cc40b4834d00762962024c03d000e112c03840279b8e38ac340867f0d2e38542f68026807b001c00b86db009219dc01e4049a776001a01ec007003e05bc6d9802f0d321a5c0a0403b802e37ec6f0839f1b3100be00f800702de052a00fc007002e007c6f7802988aa199a00fc01f0d2e1a6c27b8dee803f1a6434b869b00e2125401b8df307ee37a40018938800f00a436d835f000e007c038849511f602140124029800e00a428881ed003e005c0c18563092a52f423840298052025400f8007002e199c330849905fa28fa014c6db00521a0433f802f0bda001c317807f05620d72017c0170cc2007c03884950932001c36c8301005e00ec04b8239297228fc324953880771b640038071003e125424c802f0db60d72014c6d9000e007c0388499092a005c3308029005f1bd41818364805300a4017801700921982017c67f069500a600b8667000e07c400f86d90cfe1a0c24c8495009e158200fc01f005e340200fc01f005200bc20e8e08805f001c00b80a50e7d00a6038869b0d321a5c01b8939020e001c00f802f0db21a0c99685790531007e01b80070a761a6434b869b07ee027484e801f086e10b449c8e130af204dc0888650803f00dc34c869b07ee42740038697010215e427b40078d321a6c0508007006e007c01483f7213900be34c869b07ee02bc01b4029803e001c01b80a1015e2184038401f800e1a6434d83f700e202f4003803d0142007c34d8699006e10e421680170052198470c85cd04fa0a0c6e4942f1b7100a600b8de4803f1a5c34d84f70052007c243847f1c223814a2586492951007e0b68d910052126c00b8ddd00c2007c7088e0f037a0a240178df7060603540f58d790f6e381427d885d02ce34fa00fc1d3002e3774071869905c600ec00f8daa805300a401b403d800e028471880370d321a6c21c80f0800f02f40508071002e109c003844f007a378c7068e31276a0a24390879500de359c0b3816d1a96103c6cd406f802e378c1998dff1e3205546cd403d802e19842278449084e056c0b3816d00de038c01e893d037a0a2438f87210f2a02b46b08d411b263c646fc830305fe07ac0b28d7a815b24f439087950e320a2405687bb1aaa354478c83311ab900f636c86db1c32383c6b4803d044d01be00b8ddd1bbe356469c803d890613640374007800e00f421380a100c2005c7148de11bf6385407182e103be120c0b58719127a38aa03fc0170cc1001e715803d00e2126421380a1002e06f4330936b000e35947148de11b32385414485e10f761c6201ec0a100e2110c03f803d1c1238ac00b8661060606f417f81eb1bc24ed438c87451aca497c6bf403d9bf601c42218e091c56005c6f080a1007a01c471481df0cfe1bec3418495084e1b6434c869b01c60a2417093b51972067439082a908fe20641168119122236bc28a85b1076d01fe00b8071088602f4050833300fe378c7068e311bfe0a249da87210f2a3c640a98d9a80ff01c405080bd0932005c330807f017e054c6c740bf80e2028405e8499002e198403f80bf017a03840a98d9c81c3028400b8427017a03840a98d8a81c300f40ef80e305120b849da819d0e4211fc40c822d02a624446ca40bf8886054c6c8407f8886109c00b80e1017e4ecc6ee81bd05124dac03f8df7124e1c8205fc0171bc238ac14481bd276a4dac39089271bf502f60508071017a37c407d8d8d017e37bc24c80171bb6018422486611be637ac0de828909064dac0178de6817f028434c869b017d03ee0c280bd817a37c2078c3f71c1902f66ad80a100e203c426c8def1bd6112443080bc81e301c405080f1002e1a5c34d8def1bb613dc224844f1be637ac6f4828917b103c634c869b092a02fe1fb80bd806e3a846f440a19a0234140508ce903ba01c405e84270892113c67d8cf909b2120c9b787c123d648847568ce6817b1a5c34d84f7017a1a6c34b869907ee33e454b80370912100c00183890f92110205ec6990d36125401b83f7013a341a050ccf502b63402040ce031c0e10c467c4071802e199a013c5cf1895007e26a91e2802f005c01380f0802f020400b801f0bc6028200fc07101021a0433f80bd2c96341c00f91d8817b005c04084230143386432e80a0802f01c404086990d2e005c0dd8e56802f01c404086990d0219fc34b85e92b7e02f46838003002e096c0a08cee817b03dc043801f036501c605e940501021a64340867f00e2108c00b865d0bd20bccaa4841302c501c604080bd265a)))) (q (q (ReplayFast.packedGroup 6 0x1e643f98a3d100614249ee832914da19ec01c81a9004d00e601480690482000c00f85650a5e12a402d8095227e030c4aa835700022324111803880df00a4034824100de000c23e8a6d07de016c51e406f8006007c013853f00de235c0cd80290aca4a544208803015629b429c8509012a417c51c406f803e14a4831401f803e00a60068a7480470dac0e3934e803f0014539400d804601bc006801f06d200a403e80030712090441c880b2b4a1cdc0918b9917162e545c785af27ed00a6011918300dd007e00f8022801b008c006801f80de16ac8c18016801b0034001802300de0da439b80230b5601bc6148c3f0d461ae441c880b1076210c00f802704da01f44fd8241074a0a7c014401f80de1a3c1a38a6701a50036011806f06d21cdc0448003004616ac006808f0dfe14ec4648011003d023e011806f001a4a54420880310721fcc40583732a6605f404795a50482004403e408f984a30ec9538543004e417ca6989f6801b01bc370808f06e60034a99408f8dfe14ec76440898006008c03793f706e61bfc415863919da0f6c0448027241e593a044cf5b01ba16d4047402381120184054808900060e2441c880b018a0904ad28023182d02a6044806f017a0e2441c80c50482000c40595a5011202a45a7802380de16ac01140a980060e2441c880b04825694131806f0b56033c4fb802386d24fdca1480d70045022600183891072202c06282412b4a048c3ef8799020e01bc08c808917322cb45c78b95015209944ec4089818a090400183891072202c08c81072b4a1f7c3cc806f0112251c5a98c5101520ca44fd866f01324fdc4bc8cea8113031408c8137024a1a7c062824100060e2441c880b0232569403788430f66210440187df0f32049c05483291d0227dc43d89f1064e0c941f283e127ee042c100837313ea1c4c73f83a301120b8c0fd81b6824f2d245a7813f13950496120806f06e2000c1c4883910165694154812516922d3c1108354824b01bc1b883891072210c3d9879906524de433d811d07aa009c03d88570a7e307a08cc12300060e2441c880b018a0904ad2806f171230441c488430006041c60d8c1727ee0a7c1b983a5241e27ac1288026818b0e2441c87df020e01bc03e9377023200dc062802702a2049c09b8b4318360494ad6412780de02f403e411980fa1854062806f00fa4ddc2d5802702320496319806f00fa0dc41c481070b5600bc1378c510a7e23a460b40c580de01f41b880c48247527403740ddad8609b2045c8370fd246ec41c87f32c9a152c06e82ef246d01be037808a81bb12943e5922f042e587a045c5ab03a101be037808b06d6028408385ab01ba04dc0018b01148641f2037c36b025e34b411e820507920e2441d8839004e000c06e868f024601bc36a807b15c9048e0698ae8811712d4347808b00060e2441c807d0482098c09189590bd62092091c38910721f7c3cc80030b7626f4054c0a90a56255a045c36b0692048c14385310116009a091c36b00fd022e1c484b5026e041c27c81e10456088453140498116012208cc107004e07842ec955b0a46542c536411183ca33544714101885610cc75b827f1da5036e06d82d481f713bcb1340f581ea1e9cb1d40f58daa22d4945875f0ec248543d8832f02f20e9a078c25128520264013817d19d648cc3d687ab0fe646ec9d78828819709340bf404d809a032a003c0070b51038e003841881c3001c30040d7800e234a062c0071fc902fe0038776817b001c20040af800e4d92056c0071215029600382be8143001c1c1409d800e584a04ac0072a250216003946a8103001c8ea407f800e1b7a03cc0070d1501c619093d080df2d4c32a8af280d72c94b408aae80cf13a438e81f4804b00940f58516805f026417c4027aac600bc0138c351866004409640279866009c0358067071220e4405800300de5692035cc3300ce009c31a86e103c20aa4308802f047a00141f485d8804f2b9c0338611002601ac319802680d7001c01782a118661b840358ca9273a0782035c06718661b2c0178011026e087a033c00700ce00bc15f8007005e01ac0338c33071220e4365868f054204dc02485db104901ae0039617005d019e003806722da00ba033c00718660e24033802f080201ac5d98b8904ca2eba035c07118620a7401783711866000c34f829f00d64fda038c04f005d01be1248a7080cf019c204802e80cf30cc25f8067185a30cc034802f293a48fc2cc818905d1019e616949d0b4200ba029c00700a647ba030c0070541013e5bd80128093166406b403b86d61dc41ae95c30546061c06a402f807630cc1a8802e807727bc0018b47007601f41208067181d00ee017803b0712000c41c807d04822d1c3cc880b26f20ca408e867906b207d201dc02f009200bc01d802f000a00bc299800700fa04f41208891281a176a024c00516cd00f6003940c80770014506402faac600bc01e8b8c805f30ac619802f079230d4a0988411006157c4f781ff28663072017c02f13de30c42d5838910721ea43e88026805f00ec00b80490daa14a4017404998da0e2441c87a9104a30d400180490c66283c0ff92f1020101261c48841100628340ff9433190500ee3d489cf00922d3c5b483891072209401d863300262d9a024c9cd03fe0e2400183c9108630d43d98aa1074e) (q (ReplayFast.packedGroup 6 0x2d4205cc001184d02de0008b96815f000461e40ab800224ea054c0011369028600089f88127000450a408f80022712045c00116ad02260008aa48107000455c407f80022bfa03ec001163d01e60008ad280ef0004595407580022f0a039c00118a501be0008ca680d70004669406980023202032c00116f9017e00089e080bb0004512405b800229ea02cc0011615014e0008a948077000456440398002275201ac001148d00a60008a0a804b00045454023800227fa00fc00114bd005e359839329461d5c91c83692a66041401e8ecb15be001c0cc400f8002313a006cbdb004d000e2548026800300041b58003001e041a001c017000600045bd8048800700041b580a100020dac9488017028e008c00f8039006a52e415282a3000614c40c795c706220dcc1c880250a76137402f80590e1e0ebc660805d02be31e2001c03b001a005c0008003071220e43f98039028e0edc01283732b8605f401483f12cad00ee00680170002000c1c488390fe600e401a82a506d64a440a383b7004a0dccae1817d0c8a00a2012c38910861ecc00686ff004900d61c488430f6620e43f9800d002e051c001800106d6007c1b1835d02fa062c0c78373004e00d431c862b0c5a25b434484630cd24f6c57d9681171100e61b59291053e0264a3880098f7e33aa001c00106d6066c00b801f001a00dc302800307124a4441f877d00120aa4128829f005e02649fb824119d60c1c145828d00ea01cc05e861103c60edc894929f1f59002600180170046007c01b860500020dac12d803b0d0a169c455803900120d2c8de8157173500e601c8017028e0e3c064403b802e051c01c862b0546032201cc00106d6005c00181470142096c948801f006e18140068639007600d41b995c7016e0edc43683fb21b900d61c488430f66003473f802580d62ef2001cc07000300040368017000617540004003802e000400194df00a5000e012800d000600e401a8a1d077a31da01cc3891086003400b8001053e0da401a8a1d177a0e9439b8cc8806b005c00093f706e60da414f838910861ecc41b91bb001a008c53f8e7f0dfe18e46768be1060e0e845d5815906da01fa012c00d1696005c10a800183a201a400b80250b3200d41e480931f8a4acc000861d06e618e44158b52806b0094011801f0bf62d32012c1d1004a016c001838910861ecc01a8005026e005c1e4801f01d65a041b980c6806b01f491f8025003e091c1c488390f320cbc08e8003002e533c0118019006e108401c87fb2bc64acc11b8001066a0cfc01a8770807301f491f8039002d016e0a38016804b000c03e800500b6009409b405b800a01f4120801700460f244e388390f321f7c194867b004a016c00b83c90b3217041ee83f31f8a4acc000861d06e618e441584b91601016e00b82ed00f900961208023002e0f244e388390f320cbc08e931b247e1664a678019006e108477987fb095214bcaf192b30c12000430e8025066a02bc133803581be00d444140398b324c441744029804e04dc1db84ff2bd629aa011c0290172005c011825b00c201f2011c6b50b3e01e482e841716d6118c24f838910721fcc00680390106009c323802280731ad42cf807920ba105c5b5849f071204dc0818038805300a400b86b505223b6c05e80d7059201f2014c01701720e242cf86b500f2127c0148107026e00e482e8513285100e641c87f3001a009c1db8be909f900a62cf86b500f2127c1c488390fe6003404180270c8e41741bd846300470edc27e401780460ecc03b803900de008c00980172b1a2f5c2e8812100c9005e011801300ee00e41c4801700de235c2fc8a81015600dc02d965f17ae1b544208803034a009c82f802913d901ee98d86850b3a0bdc3fd86dd120101de0378023002608f201cc6b7002e01bc011801f007201ec1c488390f32000c34781e1104a41f4185807680f704dc0d1804c8073005c0378023002601a4120923f028a01ec01c855e80f70e2409a883880ef19d43668b292ca23f82037c0050045016e0118013004600140118069247e005c01cc4a90a5e11bc14c8c02805320dc8dd88390fe6016c04540238052008c0e84029802e00e4011800d0052286400192951082200c0378cc51932150c82f949d177501be011800d00522864001929507b631cc295836901ae19b202dc54b2c3e184cb2640298052000c94a88390f32008c0068369007a1cdc28f828704822d2c448832f2ad20484aee4029801a30dc014949d00064a544208803001a016c2a1905f1721016e0068c208053008cab4802300060034af4907c8047008c29a803d0149008e00b823d001a0e2441b8023237600e401480272b8e14c40c783732856177201cc00d188d00a61b8800d00f63082011c13704da191a00bc107002e460c11e810707d2005e0948016803f00a401c802b0072007c2b2805b047a008c3478ab7146e26dc3e888390711016e01183c914f900e601482150071008e014802300b601dc009405b8052008c58280128073004c0144023803e016ca098839106e21043ef87f32376200c01180270a7e18c4417924317ea4424a1d86ff0e96075c24082ef01d222a40604023805201a401c89a70a62063c011405b805201a4a68803900521adc4d3804d14d900e634f86e10052007c2948069048201bc1c488391082) (ReplayFast.packedGroup 6 0x2060038069002201fc00686cf014a0184024905d026e3044000834108c614fc31b808b049a1b5c5af8988801b025c0768061000e00341b5887906c500360408011047a009c1b587cd18ca070c44a803306c60034059813a804f021404c80268023001c05e8011012e0dac004835e80230044027c0092a6500460be8073009e0004057853f01a60494008800b0189034e00493f681a3007406c40cd80ca048402e405f819a03ec02f80c5019a034407d81210181034610d80cd01f60282066c05f06c20014a4e813104b60fdc094834d218d032e07280a880bf0474003873921fe017c15e40bf803a030405dc69104a500de000803700b502c606f806b0a7a01ba056c521015d029e06080c300e61b2c06640518f5a014201bc603006d027621580368137102c01b40278a36009a04cc46b004d025e0c78026810b12bc01340818a62009a03ac52f004d019e296802680bf14cc0334057aac602c2026d5630099015629381be80a34a8c01a4043800e010a025c94b0191010606080af0142007405b8141005603d201fc8070f6600be951805a80571b2c00fc00700e5007606b8119003e04b4a6c84a9013a007419e401f81ae001400080d7025a334408c84a9003e04d4015814313720f7408e80c301960302015c135000200dc2fa80d7026a00042c8812d003e046436a80c3018209342db88110f4213a4a96401f8a3e00f200ec4af0109005e04781ff00f100568f58014800f001c00b804b0cce1efc1cb801d0ab2528a00ec01f04d2005e003881d2d921acc103802b072653943ab8667002e00b400e886b08d2038c287831c803b001cad482070d660e4c40e94e50eae035401880f72d9213941a5842508b6043c85a40178d660e4c003881d29ca1d5cad48667040e035407b96c904ea13941a5815b0eb2068401b4007ad92007c00e80170d66081c01595a907262674a728469047a1d5c003850f01c5005e359802f091e005a017c03d003e14c4134401d807e081cb64801f2b520bfc01b805500be0144082803d15ae2a9c33080fd01e603e431c95d317260a3c120802f003a04d400780010bea202200ec2410a3e00dcb64801f0d561b0c362903708460104089801d00ea141c0034041803e02fcb5d402f807a007c55380f317260904ae9828f06d20cdc330863901f203f428f8105006e5b24378800906b61b0c362842300ea00bc02b801d808255a400e402f923e02b200ec01d005e26bc2668a16805f00bc4044075806e01d41fb8167033d01d626384c5033d017e2b787f901fe346a02ac1170fb25542028d56300a1010650c84ed0081001e0cc91b9000d014600f823d2b520bfc01b96c9026a003c01580d7000217d40989448809704141b494e6805f240c080843c803f2b1c00f80d30175007e56380050002030400f80c3049a0f240178061014100be5638cd1018a030400786330426009a00fc3c9017a005a009c0c1049a030a004c373293a044400f8009001e1b3400980010d2218cc01e91830a3e036a004cf5b0722002400f8369227e007c0258f5b0132014410a8369072257ea00fc11106d20dcca4e805511ea007c06880010a9a017c36880c5018200bc04b405f80aa007c068800102220dcca4e805f0d9601d40a58064803f003c00986cd003e017ea4e83690096015416982d701360c1c088805f06d2012c1b18055049e00f202ac39302220dcc0408055293a090403a83690002539c05b80af00e60314060809704a2009c29f80f0812f02dc0a0811b014101d63658675024e019403a879b04a204f2040d49d06e6044400980eb003e025c02581cb0101025e868813701b502060138013003e03ac088813700960da41b1817d0246040c27f8d2f0181017e868813706e60d8c36b91b302fa1d8c02f81070355012e040804b058e0d6c04b829f00260da40e2949d06e6003c28f801f060e1b3407780c0812f0a7c009801f0d8e003c366811106e6527404b404b853e003c366811106e6527400986c7003e012c04bc0d701b5012e025802706b60da40408531014e0712025c29f0026044404b803709f20374000800f00960302053c29f06b60bec08883692d8214c405383650bb9025e14f800f0026000431986c70222527404b80d7001e1b341b980db816e05049724097853e003c00980010b2618cc36382fb012e0a3c0888011026e0e4417f815480af0b2c12f805701b50446088839100c20da455884b70ccd04461c8831f06d201845588110810307940408317063e04467ad80d481df0aac05b408186d202041c794e318c902061b494e301020794a4e884d044a03f4077811105aa33ac120828f001e004c00084d10686198a0aacc710f4502061b4803d010209e20a9c5f700b5054609080a08097012c02d414f873a003c00986c7000218cc008814d81ae01cc0a080af0d7602e20a5c24b010505160ff80f48003000462240e5800203920a0c001067500860008020827f00040c9413d80020ee209ac001189504c60008140825f00040ae412d80022aa2094c001152d049e0008a5a824b00044424123800206e208cc00117e5042e0008b80820f00040d741038002186a075c00128c903a6000965c81bf0004b0640dd8002585206bc0012bdd034e0008940819f00044b340c980022d82063c001176d03160008c188187000457840c18002))) (q (ReplayFast.packedGroup 5 0x19f4374836f019500460608027008e02dc0148137002e43440038041004200440348c1100461b2ca2c80668023006c02e8011012500a606280c1000a000400b8007008200a400586cb003a005c00380410176093400480208053006c005805c802f02dc01383dd21a2001c020801d008e0314015806b0072005c014803b01b2051412380a880771b2c33a806d01060cb402e4029800e010401986cb0051005e0038077027e005ca9280588053007401e802900aa017201cc00700ca00e401d86cb28b207fc028402b808e03040028131003a0124020802b01b101b6365806e80d72d24003806b0d96024c03e80410f1a3394aba800080cf1eb40ff92a30049010601380c1009e042c00280c301d201240a38040809f5274023c007001100f60908144802301540144009801200f4036800101a6003c31986910022053201ec067007900260048411051e013c0be806d0002034c007863301d61a44008801d06d20aa403980b70dae1c2c16887630fc218f431f80c1008e1cdc0a740478156028400e8049018a076c0d381ab01b2011c0fc81fd13a5012ea4f8134809305440624033819a01a2018c6cf00ea0252016c02d240208d4a388968804f00449ae800b810200441b5800100c2009c0058007001a00c409880af0c6e04cc34886cf0e16203488980b10a6e1b3c4278803022a05f40e181f70ad900c602480850002030403f80b68017004404080010c6e018411e80270016003400380b100021a4482e84631312127c070400b826a01840138011047a020400086370d220dac00380ed001a1b3c42782cd0fee00c4025804901061a940058091105d002e030808500020204063800b169100c601680310b4e00ca025c061004e00040408011001a1b3c076823d036a1694045804b1691022e25685370de5012e030802700020204008800d0d9e471442d86370d22213c3fb823d00ca012c29f86390c52118cb0f80c8810b01840088194804f04dc008823d015a068c013403380660a9405a862e81030044061402786d6025c00186730a6e0dac04b80270f9a2ce499b407f8022030c005c00b06e601fa005c6370d26003436785230dae1e84418878b10921fc48e287eb049a128c1b5807f25ca0aac05d80d9065207dc073830907ca0f8408e811f0cde0c94040836302fa002c9ed81d308fe119c08681b709c2033a040c28f06b61ab4422407f801a148c34986cf00220dac0cd835f06ba05f4147807f000218dc12680bb05862124418800b07ca0f8418787f10f164f6c422814908fe027c30896cc80ff00449ae4049802201fc00686cf004a02940308049010204dc00082cd0269) (q (ReplayFast.packedGroup 4 0x2c0094023802202da009c04f0186007c365810b0002008c00980be8047007c0088007003a0004007802303ee0504429809d014d008e08586cb00021a4400886d70f6600bc05b4017800e01cc00b8011016e1b2c00e810b00021a44aef80530d9600740008691001e4f2c00dc07500061bcc06040178d96042c008801d00021a44007807900b2023c97286a71f6607dc38b807d0a76279a008d49d039e5274008800f0046534400b804d003620b2011c011001e177c0518421026a02e404d812f069a4322010c09b11e1005e00b94d10041005e0088007001e005c00283ef00b60fd42e193f90b3a01c40b08087154e0c644c840218022003c00b83ef00864c6c47b801b86ce02540168074802f003c2e385c127125344095807a8023000409a8153002252740854011801e52740988135000216443c48031003a289a007c011069a004400783b1028e0042007c0110036003c5a4800700ca04dc868804106ce1ba4064400f8036005c00782470022527403e800700ee04dc8688041011a0162007c027002252746d3801b026e43440038041104a20c406c885b104600cc1b3814703de003c35a804a80372fbc0084017806a0044a4e800701061b2c0208017000a017c098806101a1005e01280530942004400380830d96434402081370112) (ReplayFast.packedGroup 3 0x558c0278011016e0004002800700e6030c0018011017202bc0a080a1007e130a001c00d00060004007800701d2015c00c801f000e000400280b1017202bc05086a7098620043f6888b004204d2001c0b90002001401380c1015e028434a84a68003002c02780c300060004348801d0012007c05c854b0046129408a86cb10921fa4353801309c604243f8961f002e0ddc06080630d221b5c3d0824d2b2202ec1948045078a0c9400a8138802f013c00b40098022001c004810a8007001c0088009001e000c01295930186007c00086cb003a006c0074025806e004400380010012002c00e80a68027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37385 : (runProg 6 (evenMask 217) (s37385,get4 s37385 0) p37385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h102 h103 h107 h116 h118 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37385 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7167 u44 44),(R u1 Z4 1)⟩,⟨Z778,Z5020,Z778,Z778⟩,⟨(R Z1764 u102 102),Z5696,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2681,(R Z6594 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4080 u38 38) u102 102),Z7437,(R u76 Z178 76)⟩,⟨Z980,(R Z5149 u84 84),Z980,Z980⟩,⟨(R u7 Z1993 7),Z5788,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6764,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z386,(R Z4434 u107 107),Z7613,Z386⟩,⟨(R u71 Z1174 71),Z5276,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2319,(R Z6014 u44 44),Z2319,Z2319⟩,⟨Z3317,(R Z6861 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4647,(R Z7808 u44 44),Z621⟩,⟨(R u93 Z1581 93),Z5592,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2493,(R Z6279 u44 44),Z2493,Z2493⟩,⟨Z3519,(R Z6978 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3805,(R Z7234 u44 44),(R u65 Z25 65)⟩,⟨(R u76 Z803 76),Z5049,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1815 u107 107),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2757,Z6670,Z2757,Z2757⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4126 u84 84) u90 90),(R Z7472 u116 116),(R Z270 u38 38)⟩,⟨(R u93 Z1060 93),(R Z5173 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2086 57),(R Z5810 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R (R (R Z4519 u38 38) u102 102) u107 107),(R Z7671 u116 116),Z459⟩,⟨(R u120 Z1228 120),Z5297,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2351 62),Z6075,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4904 u84 84),(R Z7835 u116 116),Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5612,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6350,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7025 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7281 u116 116),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5080 u84 84) u90 90),Z864,Z864⟩,⟨(R Z1843 u44 44),(R (R Z5738 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2842,Z6720,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R Z4163 u84 84),Z7519,(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),(R Z5200 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,Z5834,Z2164,Z2164⟩,⟨Z3107,(R Z6816 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4548 u38 38) u102 102),(R Z7725 u116 116),(R u76 Z520 76)⟩,⟨(R u91 Z1387 91),(R Z5362 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z6142,Z2406,Z2406⟩,⟨Z3417,Z6909,Z3417,Z3417⟩⟩,⟨⟨Z700,Z4931,Z700,Z700⟩,⟨Z1659,Z5648,Z1659,Z1659⟩,⟨(R (R Z2607 u116 116) u118 118),Z6418,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3647,Z7068,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R (R Z5129 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1870 u116 116),Z5761,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6744 u44 44),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5257,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),Z5899,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3211,(R Z6839 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z585 76),(R Z4594 u107 107),(R Z7751 u28 28),(R u76 Z585 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5388 u90 90) u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2452 u103 103) u107 107),Z6206,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3456,Z6938,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z733 71),Z4989,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R Z5672 u107 107),Z1720,Z1720⟩,⟨Z2657,(R Z6518 u44 44),Z2657,Z2657⟩,⟨Z3710,(R Z7124 u44 44),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,Z7189,(R u1 Z12 1)⟩,⟨(R u76 Z785 76),(R Z5025 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1770,Z5703,Z1770,Z1770⟩,⟨(R Z2689 u56 56),(R Z6614 u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z194,Z4092,(R Z7446 u28 28),Z194⟩,⟨Z989,(R Z5153 u84 84),Z989,Z989⟩,⟨Z2030,(R Z5794 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6779,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4478 u107 107),(R Z7623 u44 44),(R u1 Z398 1)⟩,⟨Z1184,(R Z5281 u107 107),Z1184,Z1184⟩,⟨Z2326,Z6026,Z2326,Z2326⟩,⟨Z3322,(R Z6867 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z629,Z4670,(R Z7814 u44 44),Z629⟩,⟨(R u91 Z1585 91),(R (R Z5598 u38 38) u102 102),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2503 u128 128),Z6302,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3530,(R Z6990 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7244 u44 44),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R (R (R Z5724 u38 38) u102 102) u107 107),Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6690 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z290,(R (R (R Z4145 u38 38) u84 84) u102 102),(R (R Z7484 u44 44) u116 116),Z290⟩,⟨Z1076,(R Z5178 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6801,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4527 u38 38) u102 102),(R Z7685 u116 116),(R u76 Z470 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5309,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6090,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4912 u84 84) u107 107),(R Z7846 u116 116),(R Z676 u30 30)⟩,⟨Z1633,(R Z5617 u107 107),Z1633,Z1633⟩,⟨Z2556,Z6366,Z2556,Z2556⟩,⟨Z3613,(R Z7031 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R (R Z7288 u44 44) u116 116),(R u65 Z62 65)⟩,⟨Z877,(R (R Z5087 u84 84) u90 90),Z877,Z877⟩,⟨Z1849,(R (R Z5743 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u120 Z2852 120),Z6726,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4176 u84 84),(R Z7524 u28 28),(R u71 Z321 71)⟩,⟨Z1107,(R Z5206 u90 90),Z1107,Z1107⟩,⟨Z2177,Z5842,Z2177,Z2177⟩,⟨(R (R Z3123 u116 116) u128 128),Z6824,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4554 u107 107),(R Z7732 u116 116),(R u76 Z573 76)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2412,(R Z6155 u44 44),Z2412,Z2412⟩,⟨Z3425,Z6918,Z3425,Z3425⟩⟩,⟨⟨Z704,(R Z4940 u90 90),Z704,Z704⟩,⟨(R u65 Z1689 65),(R (R Z5655 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6442 u116 116),Z2613,Z2613⟩,⟨Z3658,Z7074,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R (R Z7393 u44 44) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u27 27),(R Z5136 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨(R u57 Z2938 57),Z6750,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4274 u90 90),Z7579,(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5261 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2281 76),Z5962,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3233 u64 64),(R (R Z6844 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4614 u107 107),(R (R Z7759 u28 28) u44 44),(R u76 Z589 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5393 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2463,(R Z6226 u116 116),Z2463,Z2463⟩,⟨Z3471,(R Z6944 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),Z5000,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,(R Z5676 u107 107),Z1740,Z1740⟩,⟨(R Z2661 u116 116),(R Z6538 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3716,(R (R Z7135 u28 28) u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z7199,(R u1 Z16 1)⟩,⟨Z794,Z5036,Z794,Z794⟩,⟨Z1787,(R (R Z5710 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2719,Z6626,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4106,(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5160 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5798 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R Z7630 u116 116),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),Z5286,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2336,Z6042,Z2336,Z2336⟩,⟨Z3331,Z6875,Z3331,Z3331⟩⟩,⟨⟨(R u93 Z637 93),Z4680,(R Z7823 u44 44),(R u93 Z637 93)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5602 u38 38) u102 102),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u57 Z2509 57),Z6318,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z6999 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R (R Z7255 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z5066 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,(R (R Z5728 u38 38) u102 102),Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z6702 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4150 u84 84),Z7496,(R Z297 u102 102)⟩,⟨Z1086,(R Z5185 u84 84),Z1086,Z1086⟩,⟨(R u121 Z2128 121),Z5822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z6807,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4532 u38 38) u102 102),(R (R Z7695 u28 28) u116 116),(R u76 Z481 76)⟩,⟨(R u91 Z1372 91),(R Z5350 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2384 126),Z6110,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩,⟨⟨Z682,(R Z4916 u84 84),Z682,Z682⟩,⟨Z1643,Z5626,Z1643,Z1643⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3618,(R Z7051 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,Z7295,(R u65 Z66 65)⟩,⟨Z885,(R (R Z5118 u84 84) u107 107),Z885,Z885⟩,⟨Z1857,(R (R Z5749 u38 38) u102 102),Z1857,Z1857⟩,⟨(R u120 Z2858 120),Z6732,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4187 u84 84),Z7547,(R u71 Z328 71)⟩,⟨Z1116,Z5243,Z1116,Z1116⟩,⟨Z2186,Z5849,Z2186,Z2186⟩,⟨(R u62 Z3181 62),Z6830,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4572,(R (R Z7739 u28 28) u116 116),(R u76 Z577 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2426,Z6174,Z2426,Z2426⟩,⟨Z3441,Z6924,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z4946 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R Z5659 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6462,Z2629,Z2629⟩,⟨Z3670,(R Z7080 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3967,Z7412,Z141⟩,⟨(R u91 Z958 91),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1921 u102 102) u103 103),Z5774,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u57 Z2942 57),(R Z6754 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4292 u90 90),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5266 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2286 76),Z5978,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3255,Z6849,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z593 76),Z4624,(R (R Z7766 u28 28) u116 116),(R u76 Z593 76)⟩,⟨(R u126 Z1546 126),(R Z5404 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6242,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3498,Z6960,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5005 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5685,Z1753,Z1753⟩,⟨Z2665,(R Z6558 u28 28),Z2665,Z2665⟩,⟨Z3733,(R Z7150 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7222,(R u65 Z20 65)⟩,⟨Z799,Z5043,Z799,Z799⟩,⟨Z1791,(R (R Z5715 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2740,(R Z6646 u116 116),Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4118,Z7461,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R Z5165 u84 84),Z1053,Z1053⟩,⟨(R u120 Z2075 120),(R Z5803 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6788,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4514 u38 38) u102 102),(R Z7645 u28 28),(R u65 Z431 65)⟩,⟨(R u120 Z1217 120),Z5291,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2345 u125 125),(R Z6062 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,(R Z6880 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z647,Z4704,(R (R Z7828 u44 44) u116 116),Z647⟩,⟨(R u91 Z1597 91),(R (R Z5607 u38 38) u102 102),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2538 121),(R Z6334 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z7014 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7273,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5075 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R (R Z5733 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4158 u84 84),(R Z7510 u116 116),(R u7 Z306 7)⟩,⟨Z1095,(R Z5192 u84 84),Z1095,Z1095⟩,⟨(R Z2157 u44 44),Z5828,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6811,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4540 u38 38) u102 102),(R Z7714 u44 44),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1376 91),(R Z5356 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2396 u102 102),Z6126,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3390,(R Z6897 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z687,(R Z4921 u90 90),Z687,Z687⟩,⟨(R Z1654 u128 128),Z5637,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2584,(R Z6394 u116 116),Z2584,Z2584⟩,⟨Z3635,(R Z7058 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7301,(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5125 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1866,(R Z5755 u107 107),Z1866,Z1866⟩,⟨Z2869,(R Z6738 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z335 7),(R Z4218 u107 107),(R Z7561 u44 44),(R u7 Z335 7)⟩,⟨(R Z1128 u118 118),Z5251,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z5859,Z2207,Z2207⟩,⟨(R u126 Z3205 126),(R Z6835 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4586,(R Z7745 u28 28),(R u76 Z581 76)⟩,⟨(R u93 Z1481 93),(R Z5381 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2443,Z6190,Z2443,Z2443⟩,⟨Z3447,Z6932,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4980 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5666,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6490,Z2651,Z2651⟩,⟨Z3692,(R Z7103 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4058 u90 90),(R Z7421 u116 116),(R Z163 u12 12)⟩,⟨Z973,(R (R (R Z5144 u38 38) u84 84) u102 102),Z973,Z973⟩,⟨(R u7 Z1986 7),Z5781,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6760 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4311 u90 90),(R Z7594 u28 28),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R (R Z3259 u125 125) u128 128),Z6856,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),Z4634,(R (R Z7792 u44 44) u116 116),(R u76 Z597 76)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5413 u90 90),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2485,Z6262,Z2485,Z2485⟩,⟨Z3505,(R Z6967 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z761,(R (R Z5010 u38 38) u102 102),Z761,Z761⟩,⟨(R Z1760 u102 102),Z5689,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2674,Z6574,Z2674,Z2674⟩,⟨Z3756,(R Z7156 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R (R Z7168 u44 44) u116 116),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R Z5021 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,Z5697,Z1765,Z1765⟩,⟨Z2682,Z6602,Z2682,Z2682⟩⟩,⟨⟨(R u76 Z182 76),Z4082,(R Z7442 u116 116),(R u76 Z182 76)⟩,⟨Z982,(R Z5150 u84 84),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5790 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6771,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,Z4462,(R Z7614 u44 44),Z387⟩,⟨(R u71 Z1175 71),(R Z5277 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2320,(R Z6015 u44 44),Z2320,Z2320⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩,⟨⟨(R Z625 u29 29),Z4654,(R Z7810 u116 116),(R Z625 u29 29)⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2495,(R Z6286 u116 116),Z2495,Z2495⟩,⟨Z3521,(R Z6980 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,Z7235,(R u65 Z26 65)⟩,⟨Z804,Z5052,Z804,Z804⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R (R Z5720 u38 38) u102 102) u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2758,(R Z6674 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4127 u84 84) u90 90),(R Z7477 u116 116),(R Z271 u38 38)⟩,⟨(R u93 Z1064 93),(R Z5174 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2089 57),(R Z5812 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6795,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,(R (R Z4523 u38 38) u102 102),(R Z7676 u116 116),Z460⟩,⟨(R Z1229 u84 84),Z5301,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2354 62),Z6078,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6886,Z3359,Z3359⟩⟩,⟨⟨Z663,(R (R Z4905 u84 84) u90 90),(R Z7837 u44 44),Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5613,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7028,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7283 u44 44),(R u1 Z42 1)⟩,⟨Z866,(R (R Z5081 u84 84) u90 90),Z866,Z866⟩,⟨Z1845,(R (R Z5739 u38 38) u102 102),Z1845,Z1845⟩,⟨(R Z2848 u56 56),(R Z6721 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R Z7520 u116 116),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),(R Z5201 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2171,Z5837,Z2171,Z2171⟩,⟨(R (R Z3118 u116 116) u128 128),Z6818,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4549 u38 38) u102 102),(R Z7727 u44 44),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2407,Z6146,Z2407,Z2407⟩,⟨Z3418,Z6910,Z3418,Z3418⟩⟩,⟨⟨Z701,Z4932,Z701,Z701⟩,⟨(R u1 Z1663 1),Z5652,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6422,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3649,Z7069,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,Z7378,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5132 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5764,Z1871,Z1871⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6745,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u90 90),Z7575,(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z5258 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2215,(R Z5939 u44 44),Z2215,Z2215⟩,⟨Z3228,(R Z6840 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z586 76),(R Z4600 u107 107),(R (R Z7752 u28 28) u116 116),(R u76 Z586 76)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z5389 u90 90) u107 107),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6214,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3458,Z6939,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4991 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5673 u107 107),Z1726,Z1726⟩,⟨Z2658,Z6522,Z2658,Z2658⟩,⟨Z3712,Z7125,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7190,(R u1 Z13 1)⟩,⟨Z788,(R Z5027 u107 107),Z788,Z788⟩,⟨Z1773,Z5707,Z1773,Z1773⟩,⟨Z2690,(R Z6615 u44 44),Z2690,Z2690⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R Z7448 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u28 28),(R Z5155 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2035,(R Z5795 u107 107),Z2035,Z2035⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z6780,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4491,(R Z7625 u116 116),(R u1 Z402 1)⟩,⟨Z1187,(R Z5283 u107 107),Z1187,Z1187⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3323,Z6868,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z631 93),Z4671,(R Z7815 u116 116),(R u93 Z631 93)⟩,⟨(R u91 Z1586 91),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2504 u128 128),Z6306,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3531,(R Z6994 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z7246 u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5063 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R (R Z5725 u38 38) u102 102),Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6694 u44 44) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R (R Z4146 u38 38) u84 84) u102 102),Z7490,Z294⟩,⟨Z1077,(R Z5179 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z6803,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z473,(R (R Z4528 u38 38) u102 102),(R Z7688 u28 28),Z473⟩,⟨(R (R Z1311 u28 28) u30 30),Z5312,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),(R Z6094 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,Z6890,Z3378,Z3378⟩⟩,⟨⟨(R Z677 u30 30),(R Z4913 u84 84),(R (R Z7849 u44 44) u116 116),(R Z677 u30 30)⟩,⟨Z1635,(R Z5619 u107 107),Z1635,Z1635⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3614,(R (R Z7032 u44 44) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7290 u116 116),(R u65 Z63 65)⟩,⟨Z879,(R Z5115 u84 84),Z879,Z879⟩,⟨Z1851,(R (R Z5745 u38 38) u102 102),Z1851,Z1851⟩,⟨(R u120 Z2853 120),(R Z6727 u44 44),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4182 u84 84),(R (R Z7527 u28 28) u44 44),(R u71 Z324 71)⟩,⟨Z1108,(R Z5207 u90 90),Z1108,Z1108⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6825 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4556 u107 107),(R Z7734 u28 28),(R u76 Z574 76)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2413,Z6158,Z2413,Z2413⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R (R Z4941 u38 38) u90 90) u102 102),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5656 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6446,Z2619,Z2619⟩,⟨Z3661,Z7075,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3931 u38 38) u102 102),Z7398,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u27 27),(R Z5137 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1914,Z5770,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6751,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4278 u90 90) u107 107),Z7581,(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5262 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2283 76),Z5966,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3234 u64 64),(R Z6845 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4616 u107 107),(R (R Z7761 u28 28) u116 116),(R u76 Z590 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5395 u90 90),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6230,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3472,Z6954,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5002 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,Z5680,Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R Z6542 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3718,Z7138,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R Z7200 u116 116),(R u1 Z17 1)⟩,⟨(R u76 Z795 76),Z5038,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1788,(R (R Z5711 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2722,Z6634,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4107,(R Z7452 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z5161 u84 84) u107 107),Z1046,Z1046⟩,⟨(R Z2055 u56 56),(R Z5800 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6784,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4508,Z7636,(R u65 Z422 65)⟩,⟨(R Z1207 u56 56),Z5287,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2339,Z6046,Z2339,Z2339⟩,⟨Z3333,(R Z6876 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z638,Z4691,Z7824,Z638⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5603 u38 38) u102 102),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u57 Z2512 57),Z6322,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7002,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7262,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z5069 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R (R Z5730 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R Z6710 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4152 u84 84),Z7498,(R Z298 u102 102)⟩,⟨Z1088,(R Z5186 u84 84),Z1088,Z1088⟩,⟨(R Z2131 u107 107),Z5824,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6808 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z484,(R (R Z4534 u38 38) u102 102),Z7698,Z484⟩,⟨(R u91 Z1373 91),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2386 126),Z6114,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4917 u84 84),Z683,Z683⟩,⟨Z1644,Z5628,Z1644,Z1644⟩,⟨Z2579,(R Z6386 u44 44),Z2579,Z2579⟩,⟨Z3619,Z7054,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7297 u28 28),(R u65 Z67 65)⟩,⟨Z887,(R Z5121 u84 84),Z887,Z887⟩,⟨Z1859,(R (R Z5752 u38 38) u102 102),Z1859,Z1859⟩,⟨(R u120 Z2860 120),Z6733,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4210 u38 38) u102 102),(R Z7548 u44 44),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),Z5245,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨(R u62 Z3182 62),Z6831,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z578 76),Z4575,(R Z7741 u28 28),(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2430,Z6178,Z2430,Z2430⟩,⟨Z3443,Z6925,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),(R Z4947 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5661 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6466,Z2632,Z2632⟩,⟨Z3689,(R Z7093 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z157,(R Z4050 u84 84),(R Z7413 u28 28),Z157⟩,⟨(R u91 Z961 91),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1923 u103 103),Z5775,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z2943 57),Z6756,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4300 u90 90),(R Z7590 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R (R Z5267 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2287 76),Z5982,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3256,Z6851,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z594 76),Z4628,(R Z7772 u44 44),(R u76 Z594 76)⟩,⟨Z1553,(R Z5406 u90 90),Z1553,Z1553⟩,⟨Z2481,Z6246,Z2481,Z2481⟩,⟨Z3500,(R Z6961 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5006 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5686,Z1754,Z1754⟩,⟨Z2668,(R (R Z6562 u28 28) u116 116),Z2668,Z2668⟩,⟨Z3735,Z7153,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7223 u44 44),(R u65 Z21 65)⟩,⟨Z800,Z5045,Z800,Z800⟩,⟨Z1794,(R (R Z5716 u38 38) u102 102),Z1794,Z1794⟩,⟨Z2741,Z6650,Z2741,Z2741⟩⟩,⟨⟨Z247,Z4120,(R Z7466 u116 116),Z247⟩,⟨(R u93 Z1054 93),(R Z5170 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 Z2076 120),(R Z5805 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6789 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4515 u38 38) u102 102),(R (R Z7650 u28 28) u116 116),(R Z436 u89 89)⟩,⟨Z1222,Z5292,Z1222,Z1222⟩,⟨(R Z2346 u125 125),Z6066,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,(R Z6881 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z652,Z4719,(R Z7829 u44 44),Z652⟩,⟨(R u91 Z1598 91),Z5609,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2541 121),Z6338,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7017,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7274 u44 44),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5076 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R (R Z5734 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2836,Z6716,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R Z4159 u84 84),(R Z7512 u28 28),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5197 u38 38) u90 90) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2159 u44 44),Z5830,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6813,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4545 u38 38) u102 102),Z7715,(R Z515 u12 12)⟩,⟨(R u91 Z1377 91),(R Z5357 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2401,(R Z6130 u28 28),Z2401,Z2401⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩,⟨⟨Z689,Z4925,Z689,Z689⟩,⟨(R Z1655 u128 128),Z5639,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2585,Z6398,Z2585,Z2585⟩,⟨Z3642,Z7060,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7305 u116 116),(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5126 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),(R Z5756 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2877 u103 103),Z6740,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u7 Z336 7),Z4222,(R (R Z7562 u44 44) u116 116),(R u7 Z336 7)⟩,⟨Z1129,Z5252,Z1129,Z1129⟩,⟨Z2208,Z5862,Z2208,Z2208⟩,⟨(R u126 Z3206 126),Z6836,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4588,(R (R Z7746 u28 28) u116 116),(R u76 Z582 76)⟩,⟨(R u93 Z1487 93),(R (R Z5382 u90 90) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z6194 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3449,Z6933,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),Z4981,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5667,Z1706,Z1706⟩,⟨Z2652,(R Z6494 u28 28),Z2652,Z2652⟩,⟨Z3696,Z7104,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4077 u38 38) u102 102),(R Z7424 u28 28),Z164⟩,⟨Z974,(R (R (R Z5146 u38 38) u84 84) u102 102),Z974,Z974⟩,⟨(R u7 Z1987 7),Z5782,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6761,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4426 u38 38) u102 102),(R (R Z7595 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z5271,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨(R (R Z3260 u125 125) u128 128),Z6858,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z598 76),Z4635,Z7798,(R u76 Z598 76)⟩,⟨(R Z1578 u27 27),(R Z5414 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2487,Z6266,Z2487,Z2487⟩,⟨Z3506,Z6968,Z3506,Z3506⟩⟩,⟨⟨Z768,(R (R Z5011 u38 38) u102 102),Z768,Z768⟩,⟨(R Z1761 u102 102),Z5691,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2675,(R Z6586 u44 44),Z2675,Z2675⟩,⟨Z3757,(R Z7161 u116 116),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z7170 u116 116),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R Z5022 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,Z5700,Z1767,Z1767⟩,⟨Z2686,Z6606,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z185 76),(R Z4086 u107 107),(R Z7444 u28 28),(R u76 Z185 76)⟩,⟨Z983,(R Z5151 u84 84),Z983,Z983⟩,⟨(R u7 Z1996 7),(R Z5791 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6774,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4466,Z7615,(R u1 Z389 1)⟩,⟨Z1177,(R Z5278 u107 107),Z1177,Z1177⟩,⟨Z2323,Z6018,Z2323,Z2323⟩,⟨Z3319,(R Z6865 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z626,Z4659,(R Z7812 u44 44),Z626⟩,⟨(R u93 Z1583 93),Z5594,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2498,Z6294,Z2498,Z2498⟩,⟨Z3524,Z6985,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R Z7236 u116 116),(R u65 Z27 65)⟩,⟨Z808,Z5056,Z808,Z808⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5721 u38 38) u102 102) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2761,(R Z6675 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4128 u84 84) u90 90),(R Z7481 u116 116),(R Z272 u38 38)⟩,⟨(R u93 Z1067 93),(R Z5176 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2095 57),(R Z5813 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),(R Z6796 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4524 u38 38) u102 102),(R Z7680 u116 116),(R Z462 u12 12)⟩,⟨(R u57 Z1244 57),Z5302,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2358 62),Z6082,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩,⟨⟨Z667,(R Z4909 u84 84),(R (R Z7838 u44 44) u116 116),Z667⟩,⟨(R (R Z1630 u30 30) u64 64),Z5615,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6362 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z7029 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7285 u116 116),(R u1 Z44 1)⟩,⟨Z868,(R (R Z5082 u84 84) u90 90),Z868,Z868⟩,⟨Z1846,(R (R Z5741 u38 38) u102 102),Z1846,Z1846⟩,⟨(R Z2849 u56 56),Z6723,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),Z7521,(R u71 Z319 71)⟩,⟨Z1103,(R Z5202 u90 90),Z1103,Z1103⟩,⟨Z2173,Z5839,Z2173,Z2173⟩,⟨(R (R Z3119 u116 116) u128 128),Z6821,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4551 u38 38) u102 102),(R (R Z7728 u44 44) u116 116),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2408,Z6150,Z2408,Z2408⟩,⟨Z3422,(R Z6913 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z702,Z4935,Z702,Z702⟩,⟨(R u1 Z1666 1),(R (R Z5653 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),Z6426,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,Z7070,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R Z7381 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u27 27),(R Z5133 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1893 u38 38),Z5766,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6746 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4271 u38 38) u90 90) u102 102),(R Z7576 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2279,Z5954,Z2279,Z2279⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z587 76),(R Z4602 u107 107),(R (R Z7755 u28 28) u44 44),(R u76 Z587 76)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5390 u90 90),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2454,(R Z6218 u44 44),Z2454,Z2454⟩,⟨Z3469,Z6940,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),Z4996,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z5674 u107 107),Z1732,Z1732⟩,⟨Z2659,(R Z6526 u116 116),Z2659,Z2659⟩,⟨Z3713,(R Z7126 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R Z7192 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z790 76),Z5030,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1779,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1779,Z1779⟩,⟨(R Z2691 u56 56),Z6618,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4102,(R (R Z7449 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u28 28),(R Z5156 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2048,(R Z5796 u107 107),Z2048,Z2048⟩,⟨Z2965,Z6781,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z404 1),Z4492,(R Z7627 u44 44),(R u1 Z404 1)⟩,⟨Z1193,(R Z5284 u107 107),Z1193,Z1193⟩,⟨Z2332,Z6034,Z2332,Z2332⟩,⟨Z3324,Z6869,Z3324,Z3324⟩⟩,⟨⟨Z632,Z4676,(R Z7819 u44 44),Z632⟩,⟨Z1588,(R (R Z5600 u38 38) u102 102),Z1588,Z1588⟩,⟨(R Z2505 u128 128),(R Z6310 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3534,(R (R Z6997 u28 28) u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R Z7249 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z5064 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5726 u38 38) u102 102),Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6695 u44 44) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7491 u28 28),(R Z295 u102 102)⟩,⟨Z1079,(R Z5181 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5819,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z6804 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4530 u38 38) u102 102),(R Z7690 u28 28),(R u76 Z477 76)⟩,⟨(R Z1312 u28 28),(R (R (R Z5341 u38 38) u90 90) u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2377 126),Z6098,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R Z6891 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z678 u30 30),(R Z4914 u84 84),(R (R Z7851 u44 44) u116 116),(R Z678 u30 30)⟩,⟨Z1637,(R Z5623 u107 107),Z1637,Z1637⟩,⟨Z2572,Z6374,Z2572,Z2572⟩,⟨Z3615,(R Z7034 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,Z7293,(R u65 Z64 65)⟩,⟨Z882,(R (R (R Z5116 u38 38) u84 84) u102 102),Z882,Z882⟩,⟨Z1853,(R (R Z5746 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2855 120),(R Z6729 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u84 84),(R (R Z7529 u28 28) u116 116),(R u71 Z325 71)⟩,⟨Z1113,Z5235,Z1113,Z1113⟩,⟨Z2183,Z5846,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6826,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4560,(R Z7736 u28 28),(R u76 Z575 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2415,(R Z6162 u116 116),Z2415,Z2415⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R Z4944 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5657 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z6454 u28 28),Z2620,Z2620⟩,⟨Z3663,Z7076,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u107 107),Z7404,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5772,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z2940 57),Z6752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4282 u90 90),Z7585,(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5263 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),Z5970,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3235 u64 64),(R (R Z6846 u28 28) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4618 u107 107),(R (R Z7763 u28 28) u44 44),(R u76 Z591 76)⟩,⟨(R u126 Z1541 126),(R Z5396 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6234,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3489,(R Z6955 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5681,Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R Z6550 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3719,Z7145,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7202,(R u1 Z18 1)⟩,⟨(R u76 Z796 76),Z5040,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1789,(R (R Z5712 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2729,(R Z6638 u44 44),Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,Z7454,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5163 u84 84) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u120 Z2073 120),(R Z5801 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6785,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R Z7639 u44 44),(R u65 Z424 65)⟩,⟨Z1210,Z5288,Z1210,Z1210⟩,⟨(R Z2342 u125 125),Z6050,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R Z6878 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z641 93),Z4694,(R Z7825 u116 116),(R u93 Z641 93)⟩,⟨(R u93 Z1594 93),(R (R Z5604 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2518 57),Z6326,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7004,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7263 u116 116),Z35⟩,⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R (R Z5731 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u62 Z2781 62),Z6713,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4154 u84 84) u107 107),(R Z7499 u116 116),(R u7 Z304 7)⟩,⟨Z1089,(R Z5188 u84 84),Z1089,Z1089⟩,⟨Z2136,Z5826,Z2136,Z2136⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6809,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4535 u38 38) u102 102),(R Z7703 u116 116),(R Z491 u90 90)⟩,⟨(R u91 Z1374 91),(R (R Z5354 u90 90) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2390 126),Z6118,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6895,Z3386,Z3386⟩⟩,⟨⟨Z685,(R Z4919 u84 84),Z685,Z685⟩,⟨Z1646,Z5630,Z1646,Z1646⟩,⟨Z2581,(R Z6387 u44 44),Z2581,Z2581⟩,⟨Z3620,Z7055,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7299,(R u65 Z68 65)⟩,⟨Z897,(R Z5122 u84 84),Z897,Z897⟩,⟨Z1862,(R Z5753 u107 107),Z1862,Z1862⟩,⟨Z2862,Z6735,Z2862,Z2862⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4211 u38 38) u102 102),Z7549,(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1126 u118 118),(R (R Z5247 u38 38) u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2188,Z5855,Z2188,Z2188⟩,⟨(R u62 Z3191 62),Z6832,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4576,(R Z7743 u28 28),(R u76 Z579 76)⟩,⟨(R u93 Z1475 93),(R Z5374 u90 90),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2431,Z6182,Z2431,Z2431⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R Z4950 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5662 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z6478 u44 44),Z2634,Z2634⟩,⟨Z3690,Z7096,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z160,(R Z4052 u84 84),Z7416,Z160⟩,⟨(R Z966 u84 84),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),Z6757,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4306 u90 90),(R Z7592 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5268 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2288 76),(R Z5990 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3257,Z6853,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z595 76),Z4630,(R Z7780 u116 116),(R u76 Z595 76)⟩,⟨Z1562,(R Z5407 u90 90),Z1562,Z1562⟩,⟨Z2482,(R Z6254 u28 28),Z2482,Z2482⟩,⟨Z3501,Z6964,Z3501,Z3501⟩⟩,⟨⟨Z754,(R (R Z5007 u38 38) u102 102),Z754,Z754⟩,⟨Z1758,Z5687,Z1758,Z1758⟩,⟨Z2669,(R (R Z6563 u28 28) u116 116),Z2669,Z2669⟩,⟨Z3737,(R Z7154 u44 44),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7224,(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z5046,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z5717 u38 38) u102 102) u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2744,(R Z6658 u44 44),Z2744,Z2744⟩⟩,⟨⟨Z268,(R Z4123 u84 84),(R Z7470 u44 44),Z268⟩,⟨Z1056,(R Z5171 u84 84),Z1056,Z1056⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5806 u107 107),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z3018,Z6790,Z3018,Z3018⟩⟩,⟨⟨Z440,(R (R Z4516 u38 38) u102 102),(R Z7658 u116 116),Z440⟩,⟨(R u120 Z1223 120),Z5294,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2347 u125 125),Z6070,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,(R Z6883 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z653,Z4720,(R Z7830 u116 116),Z653⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6342 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7019,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7275,(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),(R (R Z5736 u38 38) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2839,Z6718,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R Z4160 u84 84),Z7515,(R u7 Z315 7)⟩,⟨(R Z1098 u30 30),(R Z5198 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2161,Z5831,Z2161,Z2161⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6814 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4546 u38 38) u102 102),(R Z7716 u116 116),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1384 91),(R Z5358 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2402,Z6134,Z2402,Z2402⟩,⟨Z3413,(R Z6899 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z691,(R (R Z4926 u38 38) u102 102),Z691,Z691⟩,⟨(R Z1656 u128 128),Z5642,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2586,Z6402,Z2586,Z2586⟩,⟨Z3644,Z7061,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z3883,(R Z7341 u116 116),Z87⟩,⟨(R Z913 u84 84),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u116 116),(R Z5757 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2914 120),Z6741,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4232,(R Z7564 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5253,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z5868,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3209 126),(R Z6837 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4590 u107 107),(R Z7749 u28 28),(R u76 Z583 76)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R Z5383 u90 90) u107 107),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6198,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3452,Z6934,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4984,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5668,Z1712,Z1712⟩,⟨Z2655,Z6502,Z2655,Z2655⟩,⟨Z3707,(R Z7105 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4078 u38 38) u102 102),Z7427,(R Z165 u12 12)⟩,⟨Z976,(R (R (R Z5147 u38 38) u84 84) u102 102),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R Z6762 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4427 u38 38) u102 102),Z7602,(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2316,Z6006,Z2316,Z2316⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6859 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4636,(R Z7799 u44 44),Z599⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5417 u90 90),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2489,Z6274,Z2489,Z2489⟩,⟨Z3512,(R Z6969 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z772,Z5017,Z772,Z772⟩,⟨Z1762,Z5693,Z1762,Z1762⟩,⟨Z2676,(R Z6587 u44 44),Z2676,Z2676⟩,⟨Z3758,(R Z7163 u44 44),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z7186 u116 116),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),(R Z5023 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1768,Z5701,Z1768,Z1768⟩,⟨(R Z2687 u56 56),Z6610,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4088 u107 107),(R Z7445 u28 28),(R Z190 u84 84)⟩,⟨Z986,(R Z5152 u84 84),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5792 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6775 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4470 u38 38) u102 102),(R Z7616 u116 116),(R u1 Z392 1)⟩,⟨Z1182,(R Z5279 u107 107),Z1182,Z1182⟩,⟨Z2325,(R Z6022 u116 116),Z2325,Z2325⟩,⟨Z3321,Z6866,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z628 93),Z4666,(R (R Z7813 u44 44) u116 116),(R u93 Z628 93)⟩,⟨(R u91 Z1584 91),Z5596,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2501 u128 128),Z6298,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3528,(R Z6988 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,Z7240,(R u65 Z28 65)⟩,⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨Z1818,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1818,Z1818⟩,⟨Z2764,(R Z6682 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z287,(R Z4138 u84 84),(R Z7483 u44 44),Z287⟩,⟨Z1072,(R Z5177 u84 84),Z1072,Z1072⟩,⟨(R u57 Z2099 57),(R Z5816 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3030 57),Z6799,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4526 u38 38) u102 102),(R (R Z7683 u44 44) u116 116),(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),Z5308,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2360 62),(R Z6086 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6888,Z3373,Z3373⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z7844 u44 44) u116 116),(R Z675 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5616,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6363 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7030,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7287 u44 44),(R u1 Z45 1)⟩,⟨Z875,(R (R Z5086 u84 84) u90 90),Z875,Z875⟩,⟨Z1848,(R (R Z5742 u38 38) u102 102),Z1848,Z1848⟩,⟨(R Z2850 u56 56),Z6724,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R Z7523 u28 28),(R u71 Z320 71)⟩,⟨Z1105,(R Z5204 u90 90),Z1105,Z1105⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨(R Z3120 u128 128),Z6822,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4552 u38 38) u102 102),(R Z7730 u116 116),(R u91 Z531 91)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2409,(R Z6154 u44 44),Z2409,Z2409⟩,⟨Z3424,(R Z6915 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z703,Z4936,Z703,Z703⟩,⟨(R u1 Z1672 1),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6434 u44 44),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3656,(R Z7072 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3911 u90 90),(R Z7390 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z5134 u84 84),Z940,Z940⟩,⟨(R Z1894 u38 38),Z5767,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6749,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4272 u38 38) u90 90) u102 102),(R Z7578 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5260 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,Z5958,Z2280,Z2280⟩,⟨(R Z3232 u64 64),(R Z6843 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4613 u107 107),(R (R Z7757 u28 28) u116 116),(R u76 Z588 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5391 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2458,Z6222,Z2458,Z2458⟩,⟨Z3470,(R Z6942 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z4998,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1735 u38 38),(R Z5675 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2660 u116 116),(R Z6534 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3715,(R Z7132 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z7195,(R u1 Z15 1)⟩,⟨(R u76 Z791 76),Z5032,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1782,(R (R Z5709 u38 38) u102 102),Z1782,Z1782⟩,⟨(R Z2692 u56 56),(R Z6622 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4104,(R Z7450 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5159 u84 84) u107 107),Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R Z5797 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6782,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4496,(R (R Z7628 u44 44) u116 116),(R u65 Z415 65)⟩,⟨Z1196,Z5285,Z1196,Z1196⟩,⟨Z2334,Z6038,Z2334,Z2334⟩,⟨Z3326,(R Z6874 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z635 93),Z4679,(R Z7821 u116 116),(R u93 Z635 93)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5601 u38 38) u102 102),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2506 u128 128),Z6314,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3545,(R Z6998 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R Z7253 u28 28) u44 44),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z5065 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1824,(R (R Z5727 u38 38) u102 102),Z1824,Z1824⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6699 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4148 u38 38) u84 84) u102 102),Z7494,(R Z296 u102 102)⟩,⟨Z1082,(R Z5182 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6805,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4531 u38 38) u102 102),(R (R Z7693 u28 28) u44 44),(R u76 Z479 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5346 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),Z6106,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩,⟨⟨Z680,(R Z4915 u84 84),Z680,Z680⟩,⟨Z1640,Z5625,Z1640,Z1640⟩,⟨Z2573,Z6378,Z2573,Z2573⟩,⟨Z3616,(R Z7049 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,Z7294,(R u65 Z65 65)⟩,⟨Z884,(R Z5117 u84 84),Z884,Z884⟩,⟨Z1855,(R (R Z5748 u38 38) u102 102),Z1855,Z1855⟩,⟨(R u120 Z2856 120),Z6731,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4186 u84 84),(R Z7544 u116 116),(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5236 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2185,Z5848,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4568,(R Z7738 u28 28),(R u76 Z576 76)⟩,⟨(R u91 Z1427 91),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2423,Z6166,Z2423,Z2423⟩,⟨Z3430,(R Z6922 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R Z4945 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5658 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6455 u28 28),Z2623,Z2623⟩,⟨Z3668,Z7079,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R Z7409 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z954 91),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5773,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4284 u90 90),(R Z7586 u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z5264 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2285,Z5974,Z2285,Z2285⟩,⟨Z3254,Z6848,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z592 76),(R Z4619 u107 107),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u76 Z592 76)⟩,⟨(R u126 Z1542 126),(R Z5397 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6238,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3495,(R Z6957 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5004 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5683,Z1752,Z1752⟩,⟨(R Z2664 u116 116),(R (R Z6554 u28 28) u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3722,(R Z7148 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R Z7205 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z797 76),Z5042,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1790,(R (R Z5713 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2735,(R Z6639 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4114,Z7458,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5164 u84 84) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2074,(R Z5802 u107 107),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6786,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4511,(R Z7641 u116 116),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),Z5290,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2344 u125 125),Z6054,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,(R (R Z6879 u44 44) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z644 93),Z4702,(R Z7827 u44 44),(R u93 Z644 93)⟩,⟨(R u93 Z1595 93),(R (R Z5606 u38 38) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2535 121),Z6330,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7007 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7267,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5072 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R (R Z5732 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6714,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4155 u84 84) u107 107),(R Z7508 u44 44),(R u7 Z305 7)⟩,⟨Z1092,(R Z5189 u84 84),Z1092,Z1092⟩,⟨Z2154,Z5827,Z2154,Z2154⟩,⟨Z3071,Z6810,Z3071,Z3071⟩⟩,⟨⟨Z493,(R (R Z4539 u38 38) u102 102),Z7713,Z493⟩,⟨(R u91 Z1375 91),(R Z5355 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2393 126),Z6122,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z6896,Z3388,Z3388⟩⟩,⟨⟨Z686,(R Z4920 u84 84),Z686,Z686⟩,⟨Z1649,Z5636,Z1649,Z1649⟩,⟨Z2582,Z6390,Z2582,Z2582⟩,⟨Z3633,Z7056,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z7300,(R u65 Z69 65)⟩,⟨Z909,(R Z5123 u84 84),Z909,Z909⟩,⟨(R Z1865 u116 116),(R Z5754 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2866,Z6737,Z2866,Z2866⟩⟩,⟨⟨Z334,(R (R Z4212 u38 38) u102 102),(R Z7559 u116 116),Z334⟩,⟨(R Z1127 u118 118),(R Z5249 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2204,Z5858,Z2204,Z2204⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6834,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4582,(R (R Z7744 u28 28) u44 44),(R u76 Z580 76)⟩,⟨(R u93 Z1476 93),(R Z5380 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2437,Z6186,Z2437,Z2437⟩,⟨Z3446,(R Z6930 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4951 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,(R Z6486 u116 116),Z2637,Z2637⟩,⟨Z3691,Z7100,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4054,Z7420,(R Z162 u12 12)⟩,⟨Z971,(R (R (R Z5143 u38 38) u84 84) u102 102),Z971,Z971⟩,⟨(R u7 Z1984 7),Z5778,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6759,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4310 u90 90),(R (R Z7593 u28 28) u44 44),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2289 u107 107),Z5994,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6854 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4632,(R Z7791 u44 44),(R u76 Z596 76)⟩,⟨Z1563,(R Z5411 u90 90),Z1563,Z1563⟩,⟨Z2484,Z6258,Z2484,Z2484⟩,⟨Z3503,Z6966,Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R Z5008 u38 38) u102 102),Z758,Z758⟩,⟨(R Z1759 u102 102),Z5688,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2670,Z6570,Z2670,Z2670⟩,⟨Z3739,Z7155,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7233,(R u65 Z23 65)⟩,⟨(R u76 Z802 76),Z5047,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1814 u103 103),(R (R (R Z5718 u38 38) u102 102) u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2745,(R Z6666 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R Z269 u38 38),(R Z4124 u84 84),Z7471,(R Z269 u38 38)⟩,⟨(R u93 Z1058 93),(R Z5172 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,(R Z5809 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6791 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z450,(R (R (R Z4518 u38 38) u102 102) u107 107),Z7668,Z450⟩,⟨(R u120 Z1224 120),Z5296,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨Z654,Z4730,Z7831,Z654⟩,⟨Z1614,Z5611,Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6346,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,(R Z7020 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z7276 u116 116),(R u1 Z40 1)⟩,⟨(R Z859 u89 89),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1842 u44 44),(R (R Z5737 u38 38) u102 102),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2840,Z6719,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R Z7518 u44 44),(R u7 Z316 7)⟩,⟨(R Z1100 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u44 44),Z5833,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6815,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4547 u38 38) u102 102),(R Z7723 u44 44),(R Z519 u27 27)⟩,⟨(R u91 Z1386 91),(R Z5361 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2404,Z6138,Z2404,Z2404⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨Z699,(R Z4928 u107 107),Z699,Z699⟩,⟨(R Z1658 u128 128),Z5645,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,(R Z6410 u28 28),Z2596,Z2596⟩,⟨Z3645,Z7062,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R (R Z7358 u28 28) u44 44),Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5128 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),(R Z5759 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6743,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4236,(R Z7566 u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5254,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),Z5871,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6838,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4592 u107 107),(R (R Z7750 u28 28) u44 44),(R u76 Z584 76)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z5386 u90 90) u107 107),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R Z2451 u103 103),Z6202,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3454,(R Z6936 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4985,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1714,Z5670,Z1714,Z1714⟩,⟨Z2656,Z6506,Z2656,Z2656⟩,⟨Z3708,Z7115,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4079 u38 38) u102 102),(R Z7434 u28 28),(R Z166 u12 12)⟩,⟨Z977,(R (R Z5148 u84 84) u107 107),Z977,Z977⟩,⟨(R u7 Z1992 7),Z5785,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6763,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4428 u38 38) u102 102),(R Z7603 u116 116),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2318,Z6010,Z2318,Z2318⟩,⟨(R Z3263 u125 125),Z6860,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z620 u29 29),Z4646,(R Z7801 u116 116),(R Z620 u29 29)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5587 u38 38) u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2491,(R Z6278 u44 44),Z2491,Z2491⟩,⟨Z3517,Z6975,Z3517,Z3517⟩⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨(R Z1763 u102 102),Z5694,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2680,Z6590,Z2680,Z2680⟩,⟨Z3759,(R Z7165 u116 116),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37385 ok37385)
