import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454307012636) (lf 155653) (lf 155653)) (node (lf 1342104577880973346) (lf 1103509463463952426) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 6376005711) (lf 1044946176573243466) (lf 6376005711) (lf 6376005711)) (lf 679987)) (node (node (lf 385055) (lf 136354877866086) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 1044909887320686600) (lf 12550824099) (lf 12550824099)) (lf 1098999269653364884) (lf 3383707)) (node (node (lf 12349341832) (lf 9150566947541339553850) (lf 12349341832) (lf 12349341832)) (node (lf 1581121) (lf 7674611227969055965204) (lf 1581121) (lf 1581121)) (lf 1585320401054597152) (lf 3391797)) (node (node (lf 53328528793629) (lf 1103473177297993736) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729796874311) (lf 101165807730720) (lf 57729796874311) (lf 57729796874311)) (lf 66527500755045) (lf 3506533))) (node (node (node (lf 1409359877) (lf 119858981978166) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 134702925807678) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 999913472794427460) (lf 16040714439) (lf 16040714439)) (lf 2023543)) (node (node (lf 3288604689) (lf 112161729380396) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 8559955859918876213260) (lf 135802102669479) (lf 135802102669479)) (lf 1549304248956297288) (lf 3293455)) (node (node (lf 981886983952629915) (lf 123158187999296) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7121298999747529801888) (lf 8781695095570539806740) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1876195) (lf 3506497)) (node (node (lf 106113677893777) (lf 792710508485935116) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614601) (lf 8560289137286418513952) (lf 114912455614601) (lf 114912455614601)) (lf 16040960227) (lf 3449251))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 122054045843544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1008921229322191048) (lf 1153058410315284664)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 765688908372852748) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 999919527894007962) (lf 3326235)) (node (node (lf 103914386186381) (lf 116561923440716) (lf 103914386186381) (lf 103914386186381)) (node (lf 1017928978064261315) (lf 127555697704982) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 9003074085041039229092) (lf 3342667)) (node (node (lf 12013854883) (lf 1103509461987557396) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 101166210383910) (lf 13758980291) (lf 13758980291)) (lf 7315497005) (lf 102265050841116))) (node (node (node (lf 9887797121271134814221) (lf 123159530176596) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4362477615) (lf 765686709349597192) (lf 4362477615) (lf 4362477615)) (lf 1794259) (lf 1810621)) (node (node (lf 10537312389) (lf 126456051843126) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 8560289126291302236172) (lf 1564735) (lf 1564735)) (lf 15101321435) (lf 3211559)) (node (node (lf 6375612447) (lf 9150593986731289870426) (lf 6375612447) (lf 6375612447)) (node (lf 1468229558850871362) (lf 101165405241370) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 128108608413863) (lf 3391835)) (node (node (lf 125355869642884) (lf 134701180813348) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124497688531386380) (lf 936845485422542896) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7315726385) (lf 7084387479601361141788)))) (node (node (node (node (lf 548883) (lf 105564659515436) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 134701986119728) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 130854232637528) (lf 7449731147) (lf 7449731147)) (lf 2007251)) (node (node (lf 1302673) (lf 7822239236948668891180) (lf 1302673) (lf 1302673)) (node (lf 20669939732) (lf 6051198665889813790732) (lf 20669939732) (lf 20669939732)) (lf 135254830104774) (lf 3260681)) (node (node (lf 10404368998033204142098) (lf 125356808634426) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 175926222913568) (lf 8560081965106489327636) (lf 175926222913568) (lf 175926222913568)) (lf 123710025113761) (lf 3522869)) (node (node (lf 53330676293649) (lf 1103490769484300296) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259986953) (lf 7674701306558673305632) (lf 57729259986953) (lf 57729259986953)) (lf 7047258185) (lf 3285391))) (node (node (node (lf 2483134469) (lf 105565599039546) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 16442392644) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 936857580050448454) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791)) (node (node (lf 10805715085) (lf 9150539918246993887276) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277862) (lf 792710503452557324) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 12765696389844703002650) (lf 3227925)) (node (node (lf 18143888236565) (lf 112163608428616) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933327044768) (lf 936836688792256534) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15504007363) (lf 3195205)) (node (node (lf 15100813457) (lf 134699570364428) (lf 15100813457) (lf 15100813457)) (node (lf 114362699792520) (lf 828759099465662500) (lf 114362699792520) (lf 114362699792520)) (lf 15235375275) (lf 3187075))) (node (node (node (lf 145140366778372) (lf 116561655005256) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707709976289488437388) (lf 1103512766159634536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1008921229322158224) (lf 1007675)) (node (node (lf 14161191059) (lf 9150485880549023481910) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221098) (lf 8560081960708442816524) (lf 855787295844221098) (lf 855787295844221098)) (lf 14832853149) (lf 3490077)) (node (node (lf 103914386137229) (lf 9150611993433217990732) (lf 103914386137229) (lf 103914386137229)) (node (lf 55530505183301) (lf 127550328700950) (lf 55530505183301) (lf 55530505183301)) (lf 1892455) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 16442392598) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 101166210547750) (lf 14698504387) (lf 14698504387)) (lf 15906676941) (lf 116558702215196))) (node (node (node (lf 112711552868493) (lf 1736788) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 891813890416492552) (lf 105564995944592) (lf 105564995944592)) (lf 14698569875) (lf 17248821441)) (node (node (lf 1252030385236402194) (lf 7822284280641524072506) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35738356211743) (lf 1044916484389912596) (lf 35738356211743) (lf 35738356211743)) (lf 15101321375) (lf 3326247)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 8560145018799807512602) (lf 127007486189767) (lf 127007486189767)) (lf 135805726941383) (lf 3211615)) (node (node (lf 1324114368627269666) (lf 1103509463061299236) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130305886871693) (lf 104465953390654) (lf 130305886871693) (lf 130305886871693)) (lf 1657385143260479536) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1103509463866605616) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8191291221909447508030) (lf 14027448523) (lf 14027448523)) (lf 2023603)) (node (node (lf 1187857) (lf 9150449846254446313516) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 828743704692031500) (lf 34638307680279) (lf 34638307680279)) (lf 16510599366) (lf 3195149)) (node (node (lf 120407194837147) (lf 9150503900445091135552) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 999880487445495828) (lf 141300197744825) (lf 141300197744825)) (lf 1153045214564942032) (lf 3391803)) (node (node (lf 10805829789) (lf 1103512759717183496) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745221) (lf 87966836359200) (lf 57730333745221) (lf 57730333745221)) (lf 128108608659657) (lf 3506545))) (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 134703462678598) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 1044957166320730200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781943)) (node (node (lf 11879456905) (lf 9150593961442522431532) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 693631314334793740) (lf 136902151184567) (lf 136902151184567)) (lf 121510733373595) (lf 3227927)) (node (node (lf 1279039888305635348) (lf 123158724870216) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 765702099425329174) (lf 5033730115) (lf 5033730115)) (lf 1876069) (lf 3211591)) (node (node (lf 2617548835) (lf 738671711003901972) (lf 2617548835) (lf 2617548835)) (node (lf 127557309112456) (lf 1044925280483311652) (lf 127557309112456) (lf 127557309112456)) (lf 129757540335786) (lf 3416479))) (node (node (node (lf 13490069641) (lf 1638472) (lf 13490069641) (lf 13490069641)) (node (lf 7449485359) (lf 666607513118081032) (lf 7449485359) (lf 7449485359)) (lf 5704933443) (lf 2105581)) (node (node (lf 1220629) (lf 9150539923744552026166) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 936849886958714892) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832804045) (lf 3244321)) (node (node (lf 8117414157133615939732) (lf 119860995244116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681079912863791333380) (lf 7010483408616565243930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029808136231) (lf 3391829)) (node (node (lf 6778298373) (lf 1103509462390210586) (lf 6778298373) (lf 6778298373)) (node (lf 44535388921869) (lf 792726998811541546) (lf 44535388921869) (lf 44535388921869)) (lf 7449927759) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 1785946) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 936823494653018120) (lf 1466419) (lf 1466419)) (lf 48933972254741) (lf 3195139)) (node (node (lf 1252030385236402194) (lf 105565599039546) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106115691405495) (lf 720657310145576980) (lf 106115691405495) (lf 106115691405495)) (lf 1843297) (lf 3440941)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 1071941381092212762) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266394310) (lf 3342687)) (node (node (lf 12215181474) (lf 101166210834470) (lf 12215181474) (lf 12215181474)) (node (lf 990906280989769868) (lf 111063023042628) (lf 990906280989769868) (lf 990906280989769868)) (lf 974947) (lf 109961632350236)))) (node (node (node (node (lf 1597603) (lf 1409068) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 134704134553680) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 8781695118660283990078) (lf 13893198023) (lf 13893198023)) (lf 1108019663920054450)) (node (node (lf 5435957261) (lf 9150485875051465343020) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 7453151215494289850380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66526426865737) (lf 3162383)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557105825) (lf 936830092259754004) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214430625952) (lf 3350935)) (node (node (lf 15100813471) (lf 1103469879031496716) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852041) (lf 909815091565248544) (lf 48933703852041) (lf 48933703852041)) (lf 128108541542600) (lf 3252619))) (node (node (node (lf 10000375941) (lf 112163071557696) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 134704133767248) (lf 130304007577741) (lf 130304007577741)) (lf 123709085556937) (lf 206716307161192)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 738667310608580620) (lf 1531963) (lf 1531963)) (lf 999920078253867210) (lf 3162395)) (node (node (lf 88521223397525) (lf 9150620998433449492552) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 792726996127137814) (lf 13624729795) (lf 13624729795)) (lf 13134568226422340206628) (lf 3342663)) (node (node (lf 11476967587) (lf 134700107071508) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360290619458) (lf 828755801064947750) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 893005) (lf 3539325))) (node (node (node (lf 42334217805837) (lf 126457528238156) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 720650713075810312) (lf 4228243495) (lf 4228243495)) (lf 1745107) (lf 2007261)) (node (node (lf 10182981046450943836164) (lf 9150593966940080570422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 8560145011103226118156) (lf 12953559213) (lf 12953559213)) (lf 53332690034767) (lf 3195173)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (node (lf 1468216364308684866) (lf 828753601236353050) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 135805726957799) (lf 3178841)) (node (node (lf 94569074278532) (lf 1103509462792863776) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 936849889374634032) (lf 59928820162629) (lf 59928820162629)) (lf 16040902862) (lf 94568469331996))) (node (node (node (lf 918828892453732493) (lf 1835104) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3959873587) (lf 891787498916200456) (lf 3959873587) (lf 3959873587)) (lf 1531272257522401300) (lf 3318163)) (node (node (lf 12416458889) (lf 8043735281518988918842) (lf 12416458889) (lf 12416458889)) (node (lf 105565935583414) (lf 738671708655091732) (lf 105565935583414) (lf 105565935583414)) (lf 53332287299617) (lf 3244337)) (node (node (lf 14966841503) (lf 16442679384) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8560036935707285307424) (lf 48933166964805) (lf 48933166964805)) (lf 9076870068535266164902) (lf 3514795)) (node (node (lf 126456052375714) (lf 134701315194918) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062970472298815628) (lf 108863999901766) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1007699) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (node (lf 102815948431523) (lf 134702523875376) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 114361558040656) (lf 7449747535) (lf 7449747535)) (lf 13651140118577370775602)) (node (node (lf 647199) (lf 1884262) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 666609712141336588) (lf 12550824083) (lf 12550824083)) (lf 134155184283796) (lf 3178761)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 765693306419363860) (lf 35738356162593) (lf 35738356162593)) (lf 123710025212113) (lf 3424565)) (node (node (lf 53330676293663) (lf 1103478674856214536) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453641) (lf 936849888300892192) (lf 44535120453641) (lf 44535120453641)) (lf 8121032807) (lf 3539301))) (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1103509464806129726) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1044949469739221060) (lf 16040845519) (lf 16040845519)) (lf 8121147495)) (node (node (lf 5436088337) (lf 8043735273822407524396) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841255) (lf 8781316788803793485836) (lf 105015642841255) (lf 105015642841255)) (lf 1794139) (lf 3326223)) (node (node (lf 981886983818403986) (lf 125357211287616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9445602264933595545776) (lf 855768595756695574) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15369789635) (lf 3522881)) (node (node (lf 123705863938193) (lf 134702523580428) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147913) (lf 828753601907441700) (lf 128106595147913) (lf 128106595147913)) (lf 15906463915) (lf 3473785))) (node (node (node (lf 145136608681988) (lf 136352327729216) (lf 145136608681988) (lf 145136608681988)) (node (lf 8707655931444491223180) (lf 134705744511064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8265082710607389065360) (lf 1121531563521933496)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 8560054939110678544396) (lf 105016045559979) (lf 105016045559979)) (lf 15101305051) (lf 3375389)) (node (node (lf 88521223348365) (lf 8412724216084984234060) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530236715075) (lf 999903577189629974) (lf 55530236715075) (lf 55530236715075)) (lf 1099005867797004452) (lf 3457357)) (node (node (lf 15235080355) (lf 134701180551190) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 891813892429758502) (lf 14698520779) (lf 14698520779)) (lf 1941733) (lf 105563585773596))) (node (node (node (lf 9887797121271134789636) (lf 125358553464916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4362477613) (lf 792708307113869320) (lf 4362477613) (lf 4362477613)) (lf 1728707) (lf 1153055660864929980)) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244535) (lf 693635708220522516) (lf 35738356244535) (lf 35738356244535)) (lf 123710025195727) (lf 3227943)) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (node (lf 113812943986883) (lf 1044936278955327514) (lf 113812943986883) (lf 113812943986883)) (lf 131407143526599) (lf 3440987)) (node (node (lf 1368103) (lf 1103490771363348516) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 1044931877553242160) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7315529777) (lf 7822257242551085383708)))) (node (node (node (node (lf 548899) (lf 109962706092076) (lf 548899) (lf 548899)) (node (lf 102266125508770) (lf 1103490772168654896) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1044957171689521246) (lf 6375989319) (lf 6375989319)) (lf 2007219)) (node (node (lf 1695889) (lf 100067101294636) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 6124985642184786214924) (lf 169328146415636) (lf 169328146415636)) (lf 14899888326) (lf 3293449)) (node (node (lf 10404369013426501148690) (lf 136351925076026) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691421873) (lf 1044936278552674324) (lf 106115691421873) (lf 106115691421873)) (lf 141302345490593) (lf 3359031)) (node (node (lf 10625612834976808796176) (lf 1103496267042521096) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852101) (lf 855771896036704288) (lf 48933703852101) (lf 48933703852101)) (lf 66527500738633) (lf 3408241))) (node (node (node (lf 4630618117) (lf 112162668904506) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 134705744511044) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448841) (lf 8781587038866296668234) (lf 5436448841) (lf 5436448841)) (lf 2040055)) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311014) (lf 76971719704588) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 12765696389844702937114) (lf 3326229)) (node (node (lf 18143888236557) (lf 116561655005256) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 87966836064278) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15504007331) (lf 3227973)) (node (node (lf 15101075617) (lf 1103509461450686476) (lf 15101075617) (lf 15101075617)) (node (lf 1044949476249747592) (lf 792723700276658212) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 130857723248842) (lf 3219847))) (node (node (node (lf 145140366835721) (lf 123158724870216) (lf 145140366835721) (lf 145140366835721)) (node (lf 3288719403) (lf 5460866824533992112136) (lf 3288719403) (lf 3288719403)) (lf 1008921229187940496) (lf 1007725)) (node (node (lf 12013756563) (lf 112162400469046) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 855785093665898508) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101305045) (lf 3522845)) (node (node (lf 121506572181645) (lf 125358016593996) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 114355115524118) (lf 55531042054213) (lf 55531042054213)) (lf 61029942616135) (lf 3244369)) (node (node (lf 1351717) (lf 134705744510998) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 999900283486847014) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906676909) (lf 119857237147676))) (node (node (node (lf 95118293049477) (lf 123159932829786) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886352044) (lf 101164197281800) (lf 12886352044) (lf 12886352044)) (lf 1744981) (lf 141303889002688)) (node (node (lf 152834129715218) (lf 8412580091001303466042) (lf 152834129715218) (lf 152834129715218)) (node (lf 96111964126363120197550110) (lf 7010456383720266088468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14967070927) (lf 3162411)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 909811793030365210) (lf 15503794375) (lf 15503794375)) (lf 135805726941351) (lf 3244383)) (node (node (lf 1324114369164197927) (lf 1103512761596231716) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 121510062301325) (lf 1044939579503476798) (lf 121510062301325) (lf 121510062301325)) (lf 1657385143260282928) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 125355869110316) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1103512762401538096) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8560226103384309628990) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 7010429357724455305228) (lf 34638307581975) (lf 34638307581975)) (lf 135254830104774) (lf 3244301)) (node (node (lf 102814874558611) (lf 112163071557696) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691323553) (lf 1044916484390289428) (lf 106115691323553) (lf 106115691323553)) (lf 1013431976714698912) (lf 3440955)) (node (node (lf 106113677910173) (lf 1103463281961631756) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166948361) (lf 999887084515262496) (lf 48933166948361) (lf 48933166948361)) (lf 136904835915977) (lf 3539313))) (node (node (node (lf 9463472261) (lf 125356808634426) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 1103509465343000646) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 1071984262045827160) (lf 114912858317001) (lf 114912858317001)) (lf 2023607)) (node (node (lf 14026940553) (lf 123156845821996) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 7010483400919983849484) (lf 16711622839) (lf 16711622839)) (lf 122610245066907) (lf 3277079)) (node (node (lf 1279039888305635340) (lf 8486529204579442917448) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5570601027) (lf 792723697592205334) (lf 5570601027) (lf 5570601027)) (lf 57731139018789) (lf 3227975)) (node (node (lf 2885984291) (lf 1103475377126588436) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8560199067492894195748) (lf 1663051) (lf 1663051)) (lf 130857051963562) (lf 3441021))) (node (node (node (lf 109960827576452) (lf 116561923440716) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 720650709317632008) (lf 3154468903) (lf 3154468903)) (lf 5704933395) (lf 2105565)) (node (node (lf 1946329107) (lf 116560447045686) (lf 1946329107) (lf 1946329107)) (node (lf 12953559227) (lf 101164465717260) (lf 12953559227) (lf 12953559227)) (lf 14832803997) (lf 3277089)) (node (node (lf 8117414157133615939724) (lf 9150593983432754987092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115943859833552900) (lf 720660607338283034) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 108203214782563847118798886) (lf 3424597)) (node (node (lf 10773348923200854310916) (lf 1103472079396962336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551710789) (lf 8560081977201117233194) (lf 59928551710789) (lf 59928551710789)) (lf 7449927727) (lf 136349911810076))) (node (node (node (lf 774704907479523460) (lf 125359358771296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 450611) (lf 74772696825864) (lf 450611) (lf 450611)) (lf 1531272257522516036) (lf 3227907)) (node (node (lf 10805747849) (lf 109963645616186) (lf 10805747849) (lf 10805747849)) (node (lf 106115691405471) (lf 8560009907512451268628) (lf 106115691405471) (lf 106115691405471)) (lf 53332690018385) (lf 3457325)) (node (node (lf 14966595743) (lf 136354743648356) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278210) (lf 738678305724858400) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 9076870068535266394278) (lf 3408225)) (node (node (lf 15436406946) (lf 134701315031078) (lf 15436406946) (lf 15436406946)) (node (lf 1062963875027697804) (lf 114361557975108) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974931) (lf 9150503880653881835548)))) (node (node (node (node (lf 106663500726404) (lf 102266795671606) (lf 106663500726404) (lf 106663500726404)) (node (lf 59926672416781) (lf 16443179096) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 936857579513495620) (lf 14966972619) (lf 14966972619)) (lf 2040053)) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091763) (lf 7674512144379207122956) (lf 105015777091763) (lf 105015777091763)) (lf 66526963769417) (lf 3211535)) (node (node (lf 120409073868947) (lf 9150566950839874437184) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 999880487445659668) (lf 106115288670369) (lf 106115288670369)) (lf 6913040483) (lf 3375425)) (node (node (lf 10805813393) (lf 1103472078054785036) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 936836689329520672) (lf 57729796874249) (lf 57729796874249)) (lf 1117020816129425608) (lf 3375481))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1103509466014089296) (lf 103915460010125) (lf 103915460010125)) (lf 114912724066449) (lf 206716307161176)) (node (node (lf 7674638256168252833928) (lf 136350985551916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576050203) (lf 8560027917512914272268) (lf 34638576050203) (lf 34638576050203)) (lf 999920078253867162) (lf 3195163)) (node (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 96762929217558) (lf 14161600707) (lf 14161600707)) (lf 13134568224772871192612) (lf 3162443)) (node (node (lf 12013838499) (lf 1103492969312894996) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 828759099599880230) (lf 120410416455883) (lf 120410416455883)) (lf 892973) (lf 3383707))) (node (node (node (lf 9887652997286160605188) (lf 136353133035596) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7449468967) (lf 8560009900915381501960) (lf 7449468967) (lf 7449468967)) (lf 14698586323) (lf 2007229)) (node (node (lf 10537312403) (lf 123157516910646) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 999876089398984716) (lf 12953559197) (lf 12953559197)) (lf 12913153249393756454942) (lf 3227941)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347394) (lf 747682206444732442) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 131407277777095) (lf 3277145)) (node (node (lf 125355869642914) (lf 1103473179177041956) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 101166881636400) (lf 44535388872717) (lf 44535388872717)) (lf 7449944145) (lf 6863008536317934354460))) (node (node (node (lf 253969) (lf 126459138850916) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 909801897425715208) (lf 12550856883) (lf 12550856883)) (lf 134155184283858) (lf 3350935)) (node (node (lf 10738630792) (lf 8412670162993851039802) (lf 10738630792) (lf 10738630792)) (node (lf 105565935583390) (lf 8560027921910960783380) (lf 105565935583390) (lf 105565935583390)) (lf 1585320401457315920) (lf 3260721)) (node (node (lf 999903581619609754) (lf 134705744666728) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 57729259987013) (lf 765699903489130528) (lf 57729259987013) (lf 57729259987013)) (lf 9076870067985174806694) (lf 3391845)) (node (node (lf 1400875) (lf 1103509463195516966) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1044943977549987910) (lf 1695823) (lf 1695823)) (lf 1007667) (lf 116558702215196))))) (node (node (node (node (node (lf 548869) (lf 100067101294636) (lf 548869) (lf 548869)) (node (lf 11611234467) (lf 101166881923120) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 1044949475108126800) (lf 5302214727) (lf 5302214727)) (lf 2023669)) (node (node (lf 647215) (lf 2031736) (lf 647215) (lf 647215)) (node (lf 837769598262853778) (lf 5682263784414951669772) (lf 837769598262853778) (lf 837769598262853778)) (lf 14967005383) (lf 3211529)) (node (node (lf 50031738724379) (lf 9150593969139103825978) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 792714902841458708) (lf 175926223028272) (lf 175926223028272)) (lf 123710025212065) (lf 3473717)) (node (node (lf 53328528777233) (lf 134702523547656) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745223) (lf 101165807894560) (lf 57730333745223) (lf 57730333745223)) (lf 7047274569) (lf 3457383))) (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 134703462531140) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 122052099637316) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 5436219409) (lf 8265096202707324796972) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552530086) (lf 738667307118805004) (lf 855785096552530086) (lf 855785096552530086)) (lf 52232909840411) (lf 3178773)) (node (node (lf 981886983952621714) (lf 136352327729216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9445602264933595545760) (lf 84668301131798) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15369789603) (lf 3547567)) (node (node (lf 123708011454621) (lf 1103490769752735756) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035209) (lf 765702102512386084) (lf 128107132035209) (lf 128107132035209)) (lf 16040878251) (lf 3506553))) (node (node (node (lf 1188989885118226436) (lf 1572928) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709976289488486540) (lf 134706147213400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 941365585509941392) (lf 1153058410180968632)) (node (node (lf 10403094675) (lf 7822320307239519846454) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 828759097855049740) (lf 105015911276699) (lf 105015911276699)) (lf 14832853205) (lf 3391773)) (node (node (lf 103914654638221) (lf 9150593979034708475980) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505150531) (lf 1044939574134423574) (lf 55530505150531) (lf 55530505150531)) (lf 1099008066820260004) (lf 3490125)) (node (node (lf 12013887651) (lf 90168208162838) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 909828290939273254) (lf 13893198019) (lf 13893198019)) (lf 1941709) (lf 109961632350236))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 855785093397463048) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1728659) (lf 17249018081)) (node (node (lf 14295408773) (lf 7379562422871689527354) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 720657306387398676) (lf 35738356244511) (lf 35738356244511)) (lf 123710025195679) (lf 3260711)) (node (node (lf 4228112411) (lf 136354072559706) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 855768597501820954) (lf 13490512067) (lf 13490512067)) (lf 131407143526567) (lf 3490139)) (node (node (lf 56628540203047) (lf 1103496268921569316) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531337228) (lf 891817192172601406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7047094321) (lf 102265050841116)))) (node (node (node (node (lf 1161964990027153412) (lf 112161729380396) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1417261) (lf 1103496269726875696) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1071984267011932264) (lf 7449731143) (lf 7449731143)) (lf 2023651)) (node (node (lf 1695903) (lf 8043618180232095678508) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 6272559594774731063308) (lf 20669825044) (lf 20669825044)) (lf 16510599378) (lf 3326217)) (node (node (lf 87421711769747) (lf 9150485886046581620800) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 8560145015501272629268) (lf 106115691389105) (lf 106115691389105)) (lf 123709890896033) (lf 3408183)) (node (node (lf 10625756950164884652048) (lf 134699301928968) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874309) (lf 8191210140623480274976) (lf 57729796874309) (lf 57729796874309)) (lf 8121032777) (lf 3457393))) (node (node (node (lf 2483200005) (lf 116560715481146) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 134706147213380) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 1044949469739286608) (lf 6510223437) (lf 6510223437)) (lf 16712130743)) (node (node (lf 14026940557) (lf 8265123224305089069100) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 7010456379322219577356) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 12765696388194831515674) (lf 3162391)) (node (node (lf 15944730714125) (lf 119860189937736) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 999887084514967574) (lf 1597507) (lf 1597507)) (lf 1859779) (lf 3342661)) (node (node (lf 8265006124671624773776) (lf 1103512759985618956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127556839325832) (lf 8560081973902582349860) (lf 127556839325832) (lf 127556839325832)) (lf 130857723248810) (lf 3375485))) (node (node (node (lf 9731907717) (lf 125357748158536) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 5903588682303826657288) (lf 3288719399) (lf 3288719399)) (lf 1728595) (lf 25502367852)) (node (node (lf 14161240211) (lf 8265096208204882935862) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844155546) (lf 101164465553420) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101305037) (lf 3178785)) (node (node (lf 6936696433977169445004) (lf 136353133035596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 127550328864790) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616103) (lf 3260753)) (node (node (lf 6778298403) (lf 1103469879971020826) (lf 6778298403) (lf 6778298403)) (node (lf 1679437) (lf 1044936279760633894) (lf 1679437) (lf 1679437)) (lf 15906480301) (lf 123155772080156))) (node (node (node (lf 112710479093893) (lf 125358956118106) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879678096) (lf 8560145008904202862600) (lf 11879678096) (lf 11879678096)) (lf 48933972369429) (lf 3162371)) (node (node (lf 152835740327954) (lf 8486367067296275890234) (lf 152835740327954) (lf 152835740327954)) (node (lf 11732417495893667069982) (lf 693635712381304852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 14967070879) (lf 3195179)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (node (lf 13893165251) (lf 999883785980543002) (lf 13893165251) (lf 13893165251)) (lf 131407143297191) (lf 3277151)) (node (node (lf 10847144912193109418018) (lf 1103478676869480486) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306155323533) (lf 1071961177267748926) (lf 130306155323533) (lf 130306155323533)) (lf 1657384043480219696) (lf 7822320292945868685340)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 16443179076) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 999903577189843006) (lf 14966989007) (lf 14966989007)) (lf 1859763)) (node (node (lf 2214731789) (lf 7822320301741961707564) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161687) (lf 666609715228344332) (lf 65425170161687) (lf 65425170161687)) (lf 53332287332425) (lf 3260685)) (node (node (lf 120409073885339) (lf 8412670166292385923136) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744817) (lf 7674755343157132083220) (lf 141300197744817) (lf 141300197744817)) (lf 1153045214564941984) (lf 3277119)) (node (node (lf 123705863954589) (lf 666609718919331852) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259970569) (lf 1044923081460056096) (lf 57729259970569) (lf 57729259970569)) (lf 136904835899593) (lf 3359091))) (node (node (node (lf 10000343173) (lf 136351925076026) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1103512763877933126) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573325) (lf 2039929)) (node (node (lf 11879587985) (lf 9150611975841031946284) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 720652910756888588) (lf 16711688377) (lf 16711688377)) (lf 122610245001371) (lf 3293463)) (node (node (lf 1279038238836817932) (lf 9150611991234194735176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 1044925280483049494) (lf 5033746499) (lf 5033746499)) (lf 59930162274341) (lf 3260743)) (node (node (lf 2886000675) (lf 1103478675661520916) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500821782594) (lf 936838888352776228) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1941613) (lf 3473789))) (node (node (node (lf 1155085) (lf 123158993305676) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 74772696449032) (lf 4228243499) (lf 4228243499)) (lf 6107586627) (lf 2105533)) (node (node (lf 5704425491) (lf 119858981978166) (lf 5704425491) (lf 5704425491)) (node (lf 12685107373) (lf 1044936278015803404) (lf 12685107373) (lf 12685107373)) (lf 14832738461) (lf 3326241)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943860034904068) (lf 720660608680460314) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 131407277777123) (lf 3490133)) (node (node (lf 125905692565667) (lf 1103478676466827296) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1044936280029069354) (lf 42336231399437) (lf 42336231399437)) (lf 1648378493358686254) (lf 1277980))) (node (node (node (lf 918820095555379332) (lf 126458870415456) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 483379) (lf 1044909887320522760) (lf 483379) (lf 483379)) (lf 1531272257522515988) (lf 3252619)) (node (node (lf 12416458901) (lf 7822338323837052616762) (lf 12416458901) (lf 12416458901)) (node (lf 105015911309471) (lf 6493992585651732906004) (lf 105015911309471) (lf 105015911309471)) (lf 53332690018337) (lf 3522861)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 8560027928508030550048) (lf 1646665) (lf 1646665)) (lf 8781695141208057757862) (lf 3440993)) (node (node (lf 126456052375714) (lf 1103490771497566246) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132620) (lf 12348751940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974899) (lf 112160655638556)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 134705745166440) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 108857557303364) (lf 16040714443) (lf 16040714443)) (lf 2007269)) (node (node (lf 3288473609) (lf 8412634126500250615852) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 666609716570521612) (lf 101717107957927) (lf 101717107957927)) (lf 1549291054346960968) (lf 3244303)) (node (node (lf 837756402579759250) (lf 119859653066816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197695665) (lf 1044916484390453268) (lf 141300197695665) (lf 141300197695665)) (lf 6778806339) (lf 3408193)) (node (node (lf 12953329821) (lf 738667312957390860) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 8560226086891635212320) (lf 57730333745161) (lf 57730333745161)) (lf 136355080093896) (lf 3408249))) (node (node (node (lf 11074183301) (lf 119859653066816) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1103512764549021776) (lf 130303739076749) (lf 130303739076749)) (lf 123709085556881) (lf 206716307046488)) (node (node (lf 1204243) (lf 7084387493895012302902) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 828753600296828940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 999920078253801626) (lf 3244315)) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1044931877552914454) (lf 15235342531) (lf 15235342531)) (lf 13134568226422339960868) (lf 3195211)) (node (node (lf 15235063971) (lf 1103496267847827476) (lf 15235063971) (lf 15235063971)) (node (lf 13893214411) (lf 8560081975002093977638) (lf 13893214411) (lf 13893214411)) (lf 7315693645) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 1671244) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7449600047) (lf 738665111585325064) (lf 7449600047) (lf 7449600047)) (lf 14295916739) (lf 1941725)) (node (node (lf 14295408787) (lf 8486529194683838267446) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 1044912086343778316) (lf 12684992669) (lf 12684992669)) (lf 1576312652513787934) (lf 3309861)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (node (lf 1468229558448218178) (lf 765696604954247194) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 131407277777063) (lf 3342681)) (node (node (lf 125355399856260) (lf 1103478676735262756) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551661581) (lf 1044936280431722544) (lf 59928551661581) (lf 59928551661581)) (lf 7449944113) (lf 8412535038512355262492))) (node (node (node (lf 385041) (lf 136354743648356) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 936823495189987336) (lf 12282388643) (lf 12282388643)) (lf 1098999269653364884) (lf 3449251)) (node (node (lf 12349341844) (lf 116560715481146) (lf 12349341844) (lf 12349341844)) (node (lf 105565935550622) (lf 828753600833699860) (lf 105565935550622) (lf 105565935550622)) (lf 1585320401457315872) (lf 3309873)) (node (node (lf 1318945) (lf 1103458883646619656) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 792721501253402656) (lf 40136939708425) (lf 40136939708425)) (lf 1908841) (lf 3424613)) (node (node (lf 10994520702001000833058) (lf 1103512761730449446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5436465227) (lf 1071965575314260038) (lf 5436465227) (lf 5436465227)) (lf 811091) (lf 123155772080156))))) (node (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 1103486374122078256) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 127555697705048) (lf 6375989323) (lf 6375989323)) (lf 2007267)) (node (node (lf 1216014783430770704) (lf 7527091331768779194412) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 20669939748) (lf 5903624713299868942348) (lf 20669939748) (lf 20669939748)) (lf 16577716423) (lf 3227913)) (node (node (lf 10404224882845128286226) (lf 123157785346106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 175926223028256) (lf 792714904183635988) (lf 175926223028256) (lf 175926223028256)) (lf 141302345490641) (lf 3506485)) (node (node (lf 53330676293661) (lf 134699301765128) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 1044936279357980704) (lf 48933166964745) (lf 48933166964745)) (lf 8121032805) (lf 3162479))) (node (node (node (lf 1409392645) (lf 1490998) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 134704133701700) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 127550328864836) (lf 53331750412361) (lf 53331750412361)) (lf 7986798647)) (node (node (lf 9731940489) (lf 8486457131592242069548) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287311026) (lf 765688905285681164) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 12765696389844703002698) (lf 3195157)) (node (node (lf 1286173) (lf 8043699260418551283784) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 999883785980035094) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1892579) (lf 3178821)) (node (node (lf 12953329809) (lf 1103496267310956556) (lf 12953329809) (lf 12953329809)) (node (lf 127557309112518) (lf 8560054952304818077732) (lf 127557309112518) (lf 127557309112518)) (lf 16040681643) (lf 3539321))) (node (node (node (lf 1188989885118226436) (lf 112163608428616) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709974640019669132) (lf 1103509466953613406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1008921229322190992) (lf 1007707)) (node (node (lf 12013707411) (lf 8265042165009354391606) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 792710506137124876) (lf 105015911211163) (lf 105015911211163)) (lf 14832853197) (lf 3440925)) (node (node (lf 121506840682637) (lf 123158993305676) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 122052099473430) (lf 46734412161093) (lf 46734412161093)) (lf 1099008067021611172) (lf 3178833)) (node (node (lf 15235113123) (lf 134701985955862) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 936849888703545382) (lf 14698537163) (lf 14698537163)) (lf 1941677) (lf 112160655638556))) (node (node (node (lf 112710479126669) (lf 136353669906516) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 101164197117960) (lf 106114751766673) (lf 106114751766673)) (lf 14698569923) (lf 17249018049)) (node (node (lf 954848892909928580) (lf 7527136375461634375738) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 81369766215700) (lf 35738356211759) (lf 35738356211759)) (lf 15101321423) (lf 3309863)) (node (node (lf 6375596059) (lf 8486529217773582450784) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 8191210137324945391642) (lf 13893181639) (lf 13893181639)) (lf 127008828350631) (lf 3162463)) (node (node (lf 1324087980348203042) (lf 134701180977188) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 114912724082829) (lf 936853188446388286) (lf 114912724082829) (lf 114912724082829)) (lf 1657385143260479568) (lf 7379562406379015110684)))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 134701986283568) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 936853182003937342) (lf 7449862223) (lf 7449862223)) (lf 2023635)) (node (node (lf 13825720464) (lf 102266124582956) (lf 13825720464) (lf 13825720464)) (node (lf 1499191) (lf 6493920523659648335884) (lf 1499191) (lf 1499191)) (lf 16510501062) (lf 3178765)) (node (node (lf 102815008792731) (lf 109964048269376) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389089) (lf 81369766592532) (lf 106115691389089) (lf 106115691389089)) (lf 141302345375905) (lf 3359035)) (node (node (lf 10625756967207516225552) (lf 1103509461182251016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 8560145022098342395936) (lf 44535120437257) (lf 44535120437257)) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 4630683653) (lf 119859250413626) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059277) (lf 1103496271203270726) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 8560289163674697580624) (lf 6510223433) (lf 6510223433)) (lf 2023655)) (node (node (lf 10805715081) (lf 119858310889516) (lf 10805715081) (lf 10805715081)) (node (lf 12953526455) (lf 693631312992616460) (lf 12953526455) (lf 12953526455)) (lf 122610379350171) (lf 3211543)) (node (node (lf 18143888187405) (lf 9150593976835685220424) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1044923081459761174) (lf 4765294659) (lf 4765294659)) (lf 1859747) (lf 3162439)) (node (node (lf 1335331) (lf 1103472078591655956) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747592) (lf 1044936279626416164) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 130857723052202) (lf 3391869))) (node (node (node (lf 13490004101) (lf 136352864600136) (lf 13490004101) (lf 13490004101)) (node (lf 4228259887) (lf 630578720528236552) (lf 4228259887) (lf 4228259887)) (lf 6107603027) (lf 2105589)) (node (node (lf 945853788618653843) (lf 8412670160794827784246) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 846779546229620890) (lf 909828289194442764) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101304989) (lf 3211553)) (node (node (lf 8117288054694580748428) (lf 8412697198885266473044) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926090784102505085681668) (lf 1044957166320730134) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731273252903) (lf 3342673)) (node (node (lf 6778363941) (lf 738675009538785306) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 1071957877524906022) (lf 44535388921925) (lf 44535388921925)) (lf 1957999) (lf 125354795368476))) (node (node (node (lf 112711552835717) (lf 136354072559706) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352016) (lf 891787497708224520) (lf 12886352016) (lf 12886352016)) (lf 46734814781461) (lf 3187075)) (node (node (lf 152835740385303) (lf 9150449853951027707962) (lf 152835740385303) (lf 152835740385303)) (node (lf 11732412989545260630046) (lf 7010483405318030360596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1008928926708908190) (lf 3260715)) (node (node (lf 10805829787) (lf 9150621013826612281444) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 1044919782925336602) (lf 15503777987) (lf 15503777987)) (lf 135805189808295) (lf 3318163)) (node (node (lf 127005875298467) (lf 134702523793446) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472298815690) (lf 108863999754308) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1007735) (lf 9150485866255372320796)))) (node (node (node (node (lf 1597587) (lf 136350985551916) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 134703463465030) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1044939574134636606) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 3288473613) (lf 8265042159511796252716) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 7305577262904345001996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526963769429) (lf 3326221)) (node (node (lf 120407194820755) (lf 9150539929242110165056) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557171377) (lf 909808494495481876) (lf 106115557171377) (lf 106115557171377)) (lf 1153045214564843680) (lf 3309887)) (node (node (lf 12953329823) (lf 1103466580496564236) (lf 12953329823) (lf 12953329823)) (node (lf 57730333810761) (lf 891800693055733792) (lf 57730333810761) (lf 57730333810761)) (lf 136355080093924) (lf 3391859))) (node (node (node (lf 11074084997) (lf 1523770) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 1103509465611436106) (lf 103915728511117) (lf 103915728511117)) (lf 123709085573321) (lf 1693419988264484952)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 720652912099065868) (lf 136352328261814) (lf 136352328261814)) (lf 120410684874907) (lf 3326231)) (node (node (lf 1279039888305586188) (lf 125357748158536) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6644359235) (lf 101166210138134) (lf 6644359235) (lf 6644359235)) (lf 13134568226422340206660) (lf 3293511)) (node (node (lf 11208532131) (lf 792714906532446228) (lf 11208532131) (lf 11208532131)) (node (lf 1486230763086635074) (lf 8560226089090658467876) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 893029) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 125358016593996) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 693629115311538184) (lf 7449468971) (lf 7449468971)) (lf 6107586579) (lf 2007277)) (node (node (lf 5704491029) (lf 8412724203990356328502) (lf 5704491029) (lf 5704491029)) (node (lf 12685107357) (lf 855760900920426508) (lf 12685107357) (lf 12685107357)) (lf 1826911) (lf 3178789)) (node (node (lf 8117414157133615890572) (lf 8486529211176512684116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 738675007189975066) (lf 1630279) (lf 1630279)) (lf 128108608643271) (lf 3539285)) (node (node (lf 125905692565637) (lf 134700912541728) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 1044928579018358826) (lf 59928551710733) (lf 59928551710733)) (lf 16040911055) (lf 9150359765465805717532))) (node (node (node (lf 918828891648401540) (lf 136354475212896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 417811) (lf 7674737322161552801800) (lf 417811) (lf 417811)) (lf 1531270608053633044) (lf 3260675)) (node (node (lf 12416360585) (lf 112162668904506) (lf 12416360585) (lf 12416360585)) (node (lf 864796144299327646) (lf 738671707312914452) (lf 864796144299327646) (lf 864796144299327646)) (lf 53332689952801) (lf 3211569)) (node (node (lf 14966579355) (lf 16443179131) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 828753601639006240) (lf 44535120453701) (lf 44535120453701)) (lf 9076843046387410583718) (lf 3490145)) (node (node (lf 15436529831) (lf 1103496269055787046) (lf 15436529831) (lf 15436529831)) (node (lf 1062970472097464460) (lf 127555697705028) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1007715) (lf 8412670146501176623132)))) (node (node (node (node (lf 872488965) (lf 112162400469046) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 134706147819630) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 114355115524164) (lf 14966972615) (lf 14966972615)) (lf 2007253)) (node (node (lf 5435957257) (lf 9150503889449974857772) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 8191020978444014092300) (lf 105015777091751) (lf 105015777091751)) (lf 1549304248486494280) (lf 3260687)) (node (node (lf 981871590655615122) (lf 8412724209487914467392) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197630113) (lf 8560289130689348747284) (lf 141300197630113) (lf 141300197630113)) (lf 15504023779) (lf 3440961)) (node (node (lf 15100813469) (lf 1103478675124649996) (lf 15100813469) (lf 15100813469)) (node (lf 128107132035271) (lf 1044923081460219936) (lf 128107132035271) (lf 128107132035271)) (lf 136355080077512) (lf 3424633))) (node (node (node (lf 738671712145571973) (lf 123158187999296) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 6936768500368374268044) (lf 134705073340504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123709085524113) (lf 1153058410315284712)) (node (node (lf 1543675923) (lf 8412553067204515938358) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 747674509863337996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 990912328639266970) (lf 3277083)) (node (node (lf 121506572230805) (lf 9150539935839179931724) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 12348751894) (lf 14161633475) (lf 14161633475)) (lf 1099008067021611234) (lf 3244363)) (node (node (lf 11476983971) (lf 134700107235348) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 855785095410728998) (lf 120410282221763) (lf 120410282221763)) (lf 7315693613) (lf 100066027552796))) (node (node (node (lf 9887797121270329483268) (lf 119860995244116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 828753600028393480) (lf 1450033) (lf 1450033)) (lf 14295916691) (lf 1941693)) (node (node (lf 117108525670547) (lf 125356540198966) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044787617948) (lf 1044912086343942156) (lf 864795044787617948) (lf 864795044787617948)) (lf 1576312102422429726) (lf 3162407)) (node (node (lf 4228128799) (lf 8412724223781565628506) (lf 4228128799) (lf 4228128799)) (node (lf 1468229558850879559) (lf 792718202718519322) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 135805324288199) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 792723702625468452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386436) (lf 8560145030894435418160) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449747505) (lf 100066027552796))) (node (node (node (lf 647185) (lf 1867876) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8560226073697495678984) (lf 12282388627) (lf 12282388627)) (lf 134154714497172) (lf 3482023)) (node (node (lf 12349243528) (lf 8265123232001670463546) (lf 12349243528) (lf 12349243528)) (node (lf 105015844192414) (lf 765693305077186580) (lf 105015844192414) (lf 105015844192414)) (lf 1585320401457250336) (lf 3375413)) (node (node (lf 35736342749213) (lf 1103472077786349576) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852103) (lf 855785095008075808) (lf 48933703852103) (lf 48933703852103)) (lf 7047274597) (lf 3457381)) (node (node (lf 1342097980676988962) (lf 1103478677137915946) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5436465223) (lf 936859785516154954) (lf 5436465223) (lf 5436465223)) (lf 811059) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p25765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36560608129020d364e296801a9b231c14379c78f0de533f604e8cfc829f0fb4283414d829e19840a64d8f8b9a090237bc24f01420c0c13246ed8dee1bb2623c66905b2311a6b7c1651add1c5e2778461097d0ca63b7871686430ca432a83208e831c643a046b98f521ae2682c01503e1333e04b82170052016a34cc0a11a0a13e466786989b1b02fc0744d8b855e09ba6c4c1771ae5361e058826e9b0b05dc2464d83836e077234fc36b091d021e043869f0f121db426d4d81806e014a6bfc41f0af535be0618d6e9afb1a7c0434d0587fa34126bdc0b1002235e61d180529aef02e46bac413011d35ce05c8d71882a023a36fc6df00bd03c607880868d3b0c0c0c540f183e21a7414780f09adf0a4c0744d6d8e5e1a0a3c9c7930e4a1c8c1844d6b8d761cc26b4cd21031d0ee619a83b89973094c65c4d678172023a6b2c7310e7b1eac39e4d63810e1a643d48683008e000c0f04733810e1a6434e87a90f321a0c3998d61808a00141ac4d5f871e10c26adc1651ab5357614986e69ab7030c1498ce09ab3007c02f4d57811609ba6aac09d080a0a526a9c3fd066a35461c1835a9a9b35340434d4f8152023a6a6c69d1a971a1c02346a38d46021a6a4c08904d9351e343874a852b0e2433a4291852a0a446274d4584c621126a1c699010d07860f081e88f2f1ec43cb86029a83008c02146f98d0e1be269fc09b049a1b9a69ec0251a770e540224cc582b20224176830104dd1b9e674876f0dce079c0038003198933a634586b519d11c563c487149a731ac435e4cd3801a021c66986708e571e643954d378372091239cc7190e7134d6186826e8dbf1b7c0434d33807608b4698c1b903b11a6e34d80869a5f34641844d2d836e336a695c09300b60114694c6870d25349e15d81fc884f109c27d4d258482091c055826e9a47034407d47118f621c42690c6b10da1347e044826e9a3b02d41374cfb815608d467d4d1b8356146268cc79f0e3d345e31c8d158c9a1e743d887ae993f112c27e47618f621d82387cc9f0e1d1e7e3d0879e8d431a8404347518f621d42689c27505111a0618286810e1d344613a82869a1f05d417f46a78d4e1eac3424d0d882e023a685c42309dd19ee053867a992f09d464b4d0983fe021c66986ec8dd71ea437546e38f321b8a683c6d10d0f1e643434d05814a021a64bc287192e0afa681c7bb0e1d34061438cff994618e267ec02100851a463d58690989f180c3268c4f0f2933ee01d807299f306d467681ff19ef1b8466fc7ab0dd91b7e34c87a90d1d19ee01980728cf31ce4043867b0d4519be36f86e70cde19e4341873719bd33d634e80868ceb021c34c869d0cde19d4341873319bf337c0234cf3810e0d6c34e8cf18f321cca677c6e70ede1cda676c1b503d133ae19a836099d3010c00080e899cf00dc63246f78f561bda672c411011d338e67180868d631e643584ce38d621e6434e4ce1810e1a74078c6750d6203c237ec6790df9337e002835a8d5b1ea43564cdd8046026c65bc043010e32dc3414cdb853e07c235fc7890d7d330666086de99b3058c0744cd78f521b7a35dc7ab0d751cbe3d4872e99ab021c34e86750e660d62669c7ab0d35334618982fa999f19bc666c6cd0319332e0618cc9810e1a74663c6750d6203aa359c6b30f121b92662c0e90086330e3568cc18f521a0a65fc6cf197b1eac3534cbb8cf21b9a0f0c6e7010e19e435041db83b600440f04cb9836a079a65bc7a90d3132d60db81f08f1b17a433fc67f0f1932ce009801903b11eb63d6864c996302c41364caf8c660abc13e82a6995b187c268847a992f325c3874cab8c3e1902654c1c103861862653c06707f13296082813099471e74380c7b10e0119f63cf867d0e3e0c12650c0b70359326e32684ff19361eba38dcc7100351a06340871a993f1a0438d83068e171eec3854c9d8ea2326e3d887729933061c183447d8c3e116426980e308f9325e3dd86fe98e70a24381c64d18e61c0a3a9c7a10ea51d7e3af87bb0d853256065861899271eec3af4c91834a1462647c6c7191b1e843814457889e115c1a7800d0e4e1ea433647758b8a131c1e183ee88971e7c3d0877488831104045844a9917187429f865d08f532260dd81b9059d321e0dc822b0415143619c850c8c8b19943224c8585aa0b3a641c089011613ba321c62b0c85320616c866298ff18bc1b94c7d8e6a31ee3c486b28abf0dcc2ab855f0c3131e60b984ee98ef14f463ac64d0efa31ce3d087b298e306ec0de8618891718bc245841906e531be315863e98db108c0474c6b899a0fd2634c60d0c261232633c6290c851d9e3d4876691df13341fc489191220b544774c65874a014a631c50918c310542244c5f8162014a62ec31b04dd143e218872f0f521d1a286c41907951246248860f0915141e287850d0cc5140e28385030cc5315e2098c5698b705cc284841509dd316620983a106e5315e1d0844898ab193418287af0f621c72629c4d505ba198a253c4a718a319343af8c4f8f761eb2626c1bf0415312e31c853918931e743bdc7b10ef5087e10f864d0de61e3c3da4c478b9a13343314c458ada07e2621c437087e023a620c0cd023d30fe309860f03e215da61ec6250c7530ee22e845f003530e62dd82630bd930de324827905c60af20fcc1bf03f130d613185bb043d) (q (ReplayFast.packedGroup 6 0xd24424421d8e021dfc10e828c838b07140e386189d5f06dc0f94ead9c960b7403a4eab8172111a754c55106bd3a9e20387789d4b09640b68cf4949b025c0508a4c9d4713cc26e4c25984a13cc27c8b92984b309427b8b909d4302ac11380769d3f05d4163811c9d3b02d474dc171011d3a6605a8e9782e6023a74acbf5071e300a749c2230372082a748c5b71cb53a3e22784a89893161c29e8c490c710cf62318487067a1862746c6250c6d3a2e1e883cf152931561318c549d1319fc3d14dff9bfe0d62743c5b30b8a0f2a742c4a10eba1a32741c0b701522a6a740c3ff070639fe6ff835e9cfb34a402d4e7b8eee1eca6d4c02f1b5139e62868e778b8a16b273ac02500422a52739c47109391a9e1c984710d4e0112738c0bf01862a12353c6a701b1331e19886710d09041e05f812d02c6331c35e81069cdf14a431886189cdb099c16c85cd00d20912376c24b04ca1bb40fe4e6b849606cc10781fe9cd310342a5835a9ccf022c0f9801100a5393e20c8e4e99c7057467180ee9ccb05d416382f69cc70b1c1054e61815601da72fc2f104f60b2272ec4d500e2055a6e5c32b1b96146272dc51b0a713966265847a9caf031408e4e558b2a1e1271dce3b08f5394e22d847a9ca302b42234e4f86720dca726c7950cfe17b2725c0ad00ed39261398709050d391e3aa87b29c8b131422d84809c871d443bd85370bfa11ca720c5b90ced38fe31984929c7b116423f4e3b8c2614fa71cc633054d38de1038c849c6b14842d54325834a0c92719c4c7078612e2718c633091938be3a984749c5b1e7c23a85f30c750f8621685b907c138ae2928523003538a624b847501a2055c1fc817d084a1402713c1151c4b118425d4d1985aa198a0d1cd19060d06560d18195011d388e06b81349c430b841834e1f840e16b23d6c64d0bde18ea160c7ad04ea340c1604e1d840e0b2270dc2750581386668a863a9c2f061c0994e15889e12b2687c2c71a1d370600781d896cf131c25f4b438316370402d4b27807a0772591cb2302c62d0a591cb27164605ac5b34b2782d205940b68b269ba702dc6e94b4382ce05945a14e13866a0e247004e1182e602dc6b84e0f8f5631f40744e0d804e025470587a98f521ab43474e0b825e016a704c61d03b934ee012809d1a75381e29385aa85d7093c18186a106520baa702c4cf02ad380e012837d1c030d6c6ffcd6d008937f601980749bf713ac23084b89bf317341fb451789663102289c5170ca6144a6fbc05b1b8206326fac4610986138425c4df3813200ac1ed805e9b7b170c6de4df1823a048406684b89bdf02e41364ded8046011a2b4c52f1b25158e2b185690c3137ae19e833b0c3137a61498d6f0d66079a18fc76d09b90c6618f83190cc5367e22c847a847308e46cf4de7841a076a6f2c1b11a8233040f34de3817209ba6f0c4010ef1377e1868268862f0c5c3314ddd808a376e694805c9bb317142d84dd7861a0bda666c6ad19993756290853e9b9b0bec17e82d71b99374e28481ac9ba30aec12a86b90dd6373c00382009b9f0aec0b281069b9b09ec16742f385e6023a6e5c1791ae537260bc8c6c995b11646564dc789f210c26e2c32f06b1370e0c6805d1b831a443674dbf884617626dec5210b6136ee35486929b731acc0f54db78d72042215ec275057936d61ed805c98cb02cc6324db38d0636c63568d9c9b5f13e40c64dad8826110a1f5c0ad02960fac03a4d219a4203aa6d5c53303a536a623880d89b4f03ac69c81089b4b0ae417b4da398e2077a301c6030dfd3686197835a829f01d40a781ac9b3f0fb403b4d9d82c6030c0754d9b8a36312a121c421011d08fe121865f047d36360ec81bd0b61357e2db877e9ab71d1c2184d5198f603aa6a1c5c50cc531d663a853a9a7f0ae418082f699f3171c1224cdd8c9a1c8c1834c978086330c66c4c6f874636023ddc44f068e11ca3dcc63305590aae65c86e518f63362152c2a50c220aaa22bccef06b5115622a84568f6f057466e448b891612323dac09f1abd1ec620784de8f5f09646ad47ab880e33aa321c61b0c851ea60ae8d8c8f430574075479982ba34fa3c7c3ff1aa11e261298cf88f0f192464b44ab8c8e12aa15ec649057912b632384ac8953191c25442c18c920b0215fc649057d1e1630d8c6e8efb1e843be477f8f621eba362c7b10d8919ce3cc86728db71e6436d46a98f321aa23bcc7a91a8519b63d4866c8e771ea43c347258f521cea391c7250e451c2639287088deb1c9437a46cb8e4a1b2a3bbc7790eed1d963bc87648eab1de43aa47458ef21d12364c7790d911dc63c787848e871e3c3a1476f8f1e1dfa301c7bb0c051c6638c87708ebb1c643ae474f8e321d3a396c7190e591b763b786dc8edb1e243b6475b8f121d6a369c7890da519c63d586708e531eac39446d98f561b62326c7b90c991ece3db864c8f5f1ebc32647958f6a193233bc7b30c99180e3ca8602801b19dc00646738ce60032338c671001919b6336800c9b330aec0b2825505d533660618cd89b2b056c6ca4cab8c5632aa322c61b0c89319e30d8c6698af02cc62b4c63816e318a2a0c61d0a8118fe30d863e8a7f187429f45478c3a151a2a1c61d0a85151630e85448907187c241447f8c3e11fa23dc61f08f5120630f84808c83186c3204d97806e317a673c0b319cd) (ReplayFast.packedGroup 6 0xa9a2bcc5790f39402e00d82832013119430c50079c861e72802c465019d3a5674a8a6aa007004c0ee500184ce0922225c44b0c793ffe0eb85449ffb32341444ffb82de023a7fccc8d1dad3fde31586189feb1e7431b4ff3830e04c27f8c0c501cd2c6e0b781ac96332bc458c84f7163511d623a8fef8c020a22160c64905813fb668a863c9e6f15fc79b4d4b813e352a782c4cf1e0937de04a8df6999b026c6664dc3812a370a6b0c09f1ac13fae2308e309dfb16dc77e4fe981360632751c4011d453a0604f8e809c1f05ac7074de984b237a27d5c5c71f553e0e0608f829eef00a47bb4f1182ce3c42775c4c71dd53c0630f8f009d5310347544db5813236d2705c0271c15349e12a8d26877310141dc47b182da1ec2695c01f1a553f8e2648fe29f6b0ff47da4f5382ee3d4a7f3c1771f3d3e160138f849e8f13547a34a4d813a2932748c57f1d213c1e0bc82fc9d5b02b47564e278992389a6e9c1731ba508e605682389af302c46bc4d598126356271ac5c31c6912ce0bb84b295d700cc78342b5856a2baa28bc1770a2d0fae01c83ea9fcb154433745fd8bfa12b27f1c11509793f8608a8fdf8976185c1674fdd8c921e527edc61105913f663788c8d0dea0a1c2fd864c9faf005400781dc9fab18542bb4fd38a42150a743ce870b593f4604e866e9f9f185c1544fcd998601127e5c32f06b9380605680788cdf38043374fc988463f1e0bc84ee9f3300f40734eb59f323ad45aa4fc5899612027e1c0b9016a144a49cc58912713f062c485850b1a25ba7dfc84d1273163443e4847869a0d2c42349358afe16242c38938926724d42c18932896703342594fbd814e31b27ddc6b301dd3ee60d8825903cd37f60538dfc9caf05dc72b4fb78a56006a7dac331079e0ed27d9c2ff05fa0b4c1674f158ab63c52666c163199a33627d8c031071a14cc1a84f5388363d4a7d7c5c50a5a0f042d547bd8f7a073c3e74fad8c5e15c27d5c207048134e669c810a9f5316f429b47978a36160431c879d0ef61e5c32585369e37154478d4fa789aa055a7d2c13b00e93e8e22784729b87009c6e14e7b9cf614027d0c157023d3e7e25a811e9f3b1cf41db4f9782ba3e5a5a1c09516853e6e63e83609f3304bc0948ab09f2f02846644f958c1e185c1564f9382ba3e4605f80ea9f1f05ac0754f8d82d603a27c5c26306113e260b48f509f0f131c1fa4f85825e025402e4f83804e04b406c46bd81b21aa435e4dc3825e370a7c0c3d500b93dfe01380951b753df614780ee9ef70a4c3cc4f798c5e124a7bbc21700bd3dd628f853e863b136c38c86b6862f0c7418b4f738362079a7b8c70905192fbe07586b70e321372534c6110925299e5338a6907262fba533c38706f2299a651c63919460a227b7c09d049a3db63bc8cc90d0600040214f6b836a07827b4c383183d33b61298cec9ecf0dfc1bc8a709ecb26241bc89869ec7039c72cc4591cb13d860ae818e9ebf33fc76b4f5d86ea167a7adc5f505113d6628f85409eaf184c306848e9eab167c2ce851f0a893d4e25a84ee9ea309646ae45798e020a322bac5790c1a15d26ddc12f1b753d3e35680e89e9b116426884809e970f0c2d54f49852609646714f478b9a01c41fc4f45866a0ed2665c16319953d0e3ce8f418e020a1a76fcedf0c793cfe0e785bf0a7936ee02e8dbb01b1380600580031c013cf601280451e770d4439486849e731a0c39783589c070cbc7014f379d223cd676c82869e6711842774e5d85ba3972798c70105113cbe7648d129e5b002c1b04f2b8a3e15da794c01103e13586344873507063582793cc590c6637aa792ccc301dd19be33781e89e4709ec790c2d505953c7e197837906b13c760d88f1b84b607a278cc35b010a07a26a5c4311a961d2a78bc72b0e7d3c5621083729e2715847574229845209b2259c4b302493c46252810a9e1f05ac3504f0d896a1432785c16901d13c2626383bb1bf53c1e05380529e0b0b740a98e051cbf0314092475f85a6397a099c75f02653c0e16986629e03116477fc6330c3132063348c809d9717cc2fa8eca9dfb161c77e876f0a7217c42ff863919460a2a77ec7050f460a2c2fa86388a7716dc24a85890696390a237c5fd08de14ea643cc871b793bae1e183f68e87147c77543e58f2a1d0c1f243bd8ca619441de83f49df70b742e6807104893be60e58ed09def297c5e0837d17853bd633387849de7147c778c36b0aed3bbe26b84fe9ddb2f5456a821117b93bae2c8853e989f146c6274ee9835603f2773c1ab06553b9621c85189dc71d542394ee189aa0fd276fc79d0e02344a76ec17d02613b6e14487090f4e18ea76cc76f0e093b5e13982889dab18bc34f4ed38996120a768c7031a213b3e2be85409c5b125c3d986770eaa38b2766c6470c992b96227847495c72b8c541812b15c93b2e23a82891d931c243ab45558aaa1862763c7950cfe179a3c6c78d0f293ade3ca876f0a6d384e2028e1296a3147c30c45eb8f2a19fc2f54aef8c921dfa556caad15673adc577812d15652ab65568b509d8b16e43d94ec384ea31ca760c01f008a34a46ac4ebf8c561902717ce2f0ced3af672384729d77191c3bf4eb98ef61dfc2fb853895d718ac3338640955b2bac0978aac9d6f04a40958a929d6b04b455b4eb3837e07ca758cd3d198603a2424c86310a6))) (q (ReplayFast.packedGroup 6 0x2e965d2820f042e2b025d2cab904222e92880c5230a7d42965f38eff88c23bfa6e0c08921492f865f08b7c9b6b00ac6da48cd802a370219fc33f07952316466849b118943fe0f990e6a1fb2d7c1818b54a0b7107c1b948c992160b8c4714111822212ea463c40920b5231646288c7092e232287dc5c110b943e63188be70c3143de0ae8cc8a1eb209c41b82e3108943ce3199008912b225c24b889497cf09f45f348b1913222c424a88a8a1e311847ef4be784fe006a221c41508852f5e5eb8c1705762dba5bfcbe709f22dfa877c2b7180d43b6319846504fe1862875c15702aa064409250e592564392874cfc90f71439e31982a89dc3344447e48d980e23b82468c8d911a1439649e895d092a25b2871c19f0a2543865f48bdb06062e12816c4cf205923d62dc88f4a1bf031c0648618a04f066c81350dd82e20bea86dc4d51bf143665408d2b15bd3f7e26484b88683118c1a04f7587960cfc2474f05925a16c2255c42909553736032815294d3065404780651e0924b620e85d889270b7410390d9092604542648fdf059a05e46e644ab868e125460f44938a42171c10385ad0b62107425584930bb23dd444244aba1b214842e382070b620b7403884d51ffe3bec1e0824703aa09bc05a801b0226054a249d0d90a42171c10385ad0b6210741d982dd0c3a0f2c19f85450a7e072c2be8a690926133c86e827121b608d42ec826f032a1644702815301a2040c23d8fc309ae24b42558763191a0a2a496d01b125a254286dc2070a42171c2d685b1083a14fc16e8493048a019486d50dd85ba3214164810f05f9436e2ec8591011e06542228e6f89d2144a534c27b1cde1762249c5c70a42081c2d885ad083a0f2c86c833f0a1a124c16e808909de29a2249c5210b8e081c2d685b1083a4354642861105ba43541668dc90925436610385210b8e16c42d6841d21a60b7417990d50599435e2e384cf19014356087808ea1a70b74032826704893bf60e78c4908e23bf2868c62f0ae5433e08a84bea19b022417e50cb839e203a314c19f0a31164e31486650b2618fa864c6651dc910d621e8435011d42ce24b8958890309cc8598480a18f134c2404f359e6a14e27dbc62f0c3214a47db50c585ae045471384ed2131430e23185292075430630a8faca17f324c74750bd8e4a1a3a85dc1fb186942e62c08874a16f0344241406d80da3e9a85ac77d1d2142ce0688c72a163073c40c4f37839e3cda857c5930f0942b63bf871d1f1542ae0718480a01f0d2c7d147938f2617b221dc53b201d0d8e1b18340886710cc21d4f3784e63cda854c42d1c99429e246848f083e13ba852c08d0885428e0468446a143118c1b28340a13f118c30c509d997a1cc22f5c2630bd5426e2e4853ea1330bf416545e984c617a23b8c1b70aed154e3d187710aa53bc63178ef0875f0dac1d7509784e631ca84ac51f0a85424e1578e38a1230dac7d64c5198a23a3a847c5f31d792d4630e8b508f5b1eb438482870bf617d470c4c318b3a14fa60ac4d50b9224c603683f8925724c44aa849b1255236646c8495119124c624b8499126123364668499118d30466168b9f09ee30c2607d08d05912386312862311c1179e21685e6971b42341654b899712304427c8b8c971313d42798b8897c313dc5f04b8b9716303c27b8c14a11b0a04141801a997f066c0ab80a701f51eb63d387ac81b3036465f818ca11717cc2564fef9fde12a2844c5c90e85421e08184aca0cf191c83350858efe420e38e8308a103061c83fd079026d3ff62e485449e83085c1464edb9ffa17bc2fd8eda9e7f312c3ce85ff1e8131260e785870b76312479f8f358bea3cd283ec03900e541ee2bc863ca0f31b1c3658c8d0c9a41de2fd8288a0eb073c40850738c26183c0f7857a993f1854164463b993e18ea838c4c51ca53ff670c86770bea3ff2837c4c508b600f4240467d8cfa18e282cc27b05a13b8e12f90588f033b8c3c0506d839e2022653c4d5194d38b606b8e2ca0c71c24831506b8b7a0d3475e50698c463862833c44f1d7941961a68e42a0c717d41435061892e235a76cced90519417e13d905d8c620aa25a8c63316a1416e05f8f969e873d0c61e4edd8d923b7282cc17d0611410e3119042a0af125c70c5055839e414e13982869fc3132416b8fe09ee33dc43265051a09a25a2827c1cf05193926724864c87c701643d9874507c5413624b904b81ae11d266ec18719b93f6e12f82409d97125c23acecb08e929a671f8a6909120bf47ed50498c0211da823c0ad00e9411602a8248a087160431c50418e0e1c243aa864d0bf211da81fcfef08ed29a681f817514d20b3a81fca69059140f664282c902ea047a7a1c2731e8540ee3178618a073104422450379a260a2413988bea06b023417e50339eaa151a818c0b300a540be0818e1aa02b16dc80a4e29892e38a431e443b8876023a816c61b0cca198a815c463003540a612f83089a5f34bc31d50278322023a714c4d50f3a1e943a887771c514096317857a925b126449650238c923b0a810c4650035180e13986031dad11d631d879d0e021d4423a501f8396151280ec0b70891406e7a1863ca033161c2f450178872144280ac5871fd9404e3ce863c9eb71dfc33b879d191a3d6c31c5011830e04da7bac58f1ee9391e7238476a01f1e2c2f3500d85ea) (q (ReplayFast.packedGroup 6 0x3d728ebd1d70c3e21a28ebc0d9033e475606b87d499ff189467f905281b3034406c80faa0eb41d443951d38bfe0a1a8e8c61d0c36165a8e7c39f0b3d473619382b6a39745a402251c78136011206cc62901b211c451586050c1247241f9c3a3091d0366314861d0c0a186c30480d913b2123c1d1859e81b303648e384f90c521814304848f091a472c57591c9135628ec4e580950166110c05f83cd07e5472e1d183a11475472630e861b0b3d274e30e803703ba06e40ed865b0cae2bac6cb824493871cbc3ac499b8c0a182424740d98c52196432784f10a32472406c89d919ce274a06cc0b32396360457580531336007404a812f01b2270a8e4c6590c9e146427886290c3a186c01691c923962bac2cf89ab012a04bc06c89caa39718a41ba83a5093a1d643568f931395472630e861b13b20e942cf51c78c3e21828e2c36b0b2d470e2db8f349adb35b489f51c187ce02b42088444a32b16fc8ca51bf834a14523afc2070ebd46f612d824d142546ee0d891b9849a07a28dbc72f0e4d46d61cf8a2aa36705a47c851b18b6e146c75b51af813e420a8d6c6590c9e46ae0cc84e90a29068e31281a2a2a3469c302860922a2023a8d3c6050c1205cc24643e58b7a0f92314d1a72356126424b8629234e035c30e85870f9d18a632c864f235a18a430e884b10e61a7c85c51ad81a21814304848f0cb2187432d91ad033e055c07d83a115d546b6425887306d642e28d5c61d0c36220430d861d0d3e213e49c884e8d3f1814304869ea353187430d8880a34f187430d861f10c6161c433513d805e44f2176c32905d946961b88490a34718c415651a1a1a240941b5859ea33f149c2d6519d979a2d041498beaa33703147f34fdb85c630dc18281fb1fb5466686f801aa32b073c79a4e439c863fd22bdc6190af632a48ca5197840632128cac2a303e1464e3238676a23f447c00d519188463a627f1c3c31fc5463e211841b1c0d2f460bb8bd0867f118419f518d836e2c9a37cc6f91a81462e22c911281b302fc0ae80d89e2f0cc41db8f1706a1445601991149c9700ec725451d88b238c2005c2170016001437086910db23bac0e985b70a3a0d1475b51898b92151a8c3c3e70072392a8c2c65b0cb205427f2c25903d53cee2068fe496a7009419883d51e76273255ac21307aa20324e6c093008d1a0661b82e30d01266628880b70a29265e4cc89cd025e265a4ccc12d02522662557caaf025a04a455a4aaf955e04bc5a951838026014a8c0ca9d15da04ac578517f952a2a2c54b840d03620cbc1bc8456a2fb0de423887ec910321ec43e857f110145ee43e81cf102d3a2674485ec90f7161c2c1887a8df71b4c37d5179803e016a8bbcc71164d45d60618108a2e70b6c0a94df182ea0b1c6f85171870e0e2458e516f837e15740f9516d838a082a37cc6f904c945ae369818ea2d31a243ad849ca2cf02240468444a2cb05dc08e4d6982ba35a407451638e5a1a5a6d7c03703ba07642e5853e97170b742e3902c9713028c6d7496f97122e2a4b3c1bf03e1255e4b38957092e25ba8b0c0b922bf0e84029515d8cf20d6c0f0c00b03c1355e6ab85d89b8f0dfc6e344fb881e100c27d51398b8644e279fc3c316cd3cd679f85f11e693cfe79f86389b37188c6cd515b8cca1e128acc52906de15da8abc41b0795455630b861109191da626d81090d761da28a9c465091d39461f38e509857101c200840f18553f461268fd0a2a338442098488a29f05bc05b8ce4a29b05bc08e514b866200c40064cd182e233428a4c13d023d19163228448a22300840608129013604248888044a28f05ac7c8514588163c7a8a1c3ff1e3d450605981791ae144fe202833506b137761c983d51bb9071e10581c70b553fa627a81611fd11a9e01086a6a27b0cbc1bc8471069d1ea63d48f84a27702b420883e700ea004c1e551398a4216b2897d12f0e3910ee21785b7087544de04e8046a26b149c70f513385c644aa898c2d7059544be388912aa25b035c76b512b84ea0afa894d07109dd18ee24b863a9d133a2431c51098c2a1834154429784f20b8c14b4e1d85aa387286dce1f040e327a70fc5c71c3d433e2b681f2a19301c486d50ab899a43227ffc4c9219d134e26990aa9f7b17347ff4fab82f23ef27bbc2d51f553bae04b8f769c1717147754dbb812a382a320c4c3221115062e585408c5b18b433282b30c81053e056814e998b097466242eb82be0baa1f9c0271b750fc61f9865d07e1115e2a884571e35420e1c78025008937fe37286890086000c0f44d619ac20e0c63d87a1001200046ff4f41806e1c6a10ecf410437192c10d821d21053d063bf86770e3a32347a08308a24f099c047512581ae344a891c0b71a19323e6478d128347068c31c500180ca4002890ca5716ca2d6c7a88b24a23f2f9c879511d9c62446e30b8e38a233183c30880ce87eb019c1fa5117a11a006c06d81132009445605380769fbf13247ef51138c66123a888c6bb0d09443e2b586189c0b0b6c0d28e049fbf3f7c25f8dfb221b05dc04748d18c6215da462c8c511a1150629281d50a8123264648924971b006c0898b8ca13f18cc84f510b82e24262884c4e11c49441e0718e449207191c3248902a01318bc80451058caa055a01fc0e1007d440e276808e97a305e41654ba5974a2f4456382131755) (ReplayFast.packedGroup 6 0x2a526f2c169052633d467086e3000e07b236cc55d1542022c04486d9149602cc92a8d61a4862a6a36cc1b3039615b454b855d154202440118389008e1a146b086d9151e083c8f581d29ac302e454d8d6107fe100c54b856d1545358605c8a9b004615246b08e81152d358605a8a870ada2a8c12b87b7150534fe0588a4b016a2a1c05c8a9b012234fc5458d611bca07ca6b0c0910162292c05c8a9b016a2a1c69f8a8b1ac22a5c92b81f29ac302d454380b1149602e454d80911ac1495e04880b1149602e454d80b5150e00640ae808b06e60dd454e8ded09f21a0c34486870d5a1b4c92780ef1ec22a4c1478301219937964c983ff08022a5c5968a9e9a7f05741298de50f6e3d44147840115222a4c54f830d1e0d07f6125820f0df234fc0fe522182d62a0a6ebc993002a032c6eb861921e618bc0fa4dd7802a159491a81f48d331cbc91a8c4503f22a5c2a4855d06be0e2455044b3858e12cc0bc841f011e02444c98699151e02c47498a4b151248845458de5051e375c548522192ce3acc31882a30ace186264aca911a5a2a2234cc2c7096605e44c98699153212d424381250b52325234cd221058e12cc20f8179011e264c54e809107fa35f436984f90d32063c09383011d3e3994007801721f3149c87c52219c9e416c54c8017153a3a7c093869888af02cc22b9257152e104c92d92590a92153462c92211541496e3728c7b01de03ac1498e7123ca2a4a92ccf1d1b022a2292bc25b0aa2495c2ac8a94a4af1cd439b8c7b197603ac00381e888af0dd41d08a97152a0cbc206855908ae1cd40038d509ccf0e8c2b08e6706e54956058808ea4a70a3c66c8a82a4a30ae4093811ca49f095467a4cc1998207aa926c24d1acf359c547524b83ce48ee660804aa423009454a51ed8bca2a826e3d23d01460ff47458a9d1b8e47b43a5516f849609341288a8d151645bc5514ef58bbe2a3a737c20f151931760df81b7047e2a6c1ff820d18ba2a1c0518e6f05b2091c32e81571dea45861868a909deb06fc54681c1035e005454982c92476095408e869b24222a12737c1bf036e361c11f4cb1802206fc0db823f151a35ec8b08a9d15362a4407c8a87150613e40ae8d87150e028c55083011dea063c366830d150e028c5498255110215b43bc881188062a8a36bc1b7151220440df801100a60e8c55081c30a8647ac0478a9500620e8454681af196208340e986d70dd639bc0b8816f1526349c5424e6f95362a7454384f91cde21ca658c1b7037e0044544881100a60e8c55081c30a8647ac6589249951a2a24547823f041e204a408c1bf039602bc05980b1151e08fc0df8a8d041e2a7454d8a8709f2264c5968513102148be205922f153d491e2ef8a9aa48b347418d8a90a48717945475241813e011a62eca91015e317291fc0f9152148f61bf8a9ca47705a45414f299e52014a91cccb5151148de4b39235853e2a42919cce70bba2a82918c0a504b60e0c79d522f87fe450454d522d82ba2a0a6b1c54d1ac548ae54380bb02be37245494d5d9aba2a0a914c3031525489e1c38a9ca44b177c55152239c062a52910c01318c915662a8832f081a0d82161c2c305ba082a2aac5590aa9487e16e806502ad3da690f8f6914e5487e1bb837d14f92c162df85bd11412bfe0e7887295ef2bdc57f820f1609321646f892305c62422449c89311160b8c4474b2d890a121c6544b29965213cc5964c3d987a237a599c8b3092e22aa0c5c09b03152aa616a8c84954b2a94109820f15512a9655282111665487648b80d70fd104462648110a43713541f74b15a4362c541ea8a9aa4370f6c1e78a98a4330aec10052178c3a360a90ac01306e5484e05f8ce0a423337c693520f82ba03ba760c0931d81483601c80e6a4173e743a44d6384b6358a904c0d91485481e7598eaf048d481620787b6a407186c15b8a1ca403332433c91ff80120d62642cc8502ea0b228fec1990a2547ee0cc8514a3f3072c7bb51f7819604728fac1f3055947ce46988fd05c62462836d06d108123ce32488f2a093035c8248c72a3e3061c65251ef88b240ea8c0c0d718e53ad675a918095eb084c1088af498a717346294c558b763152842c649030e42128f6ccf1227d3f563088fd4a3d72a242998a94a3d304ac0c64d6b8a920d82169c2d305991eae3d58d6b1e21459600c801705092d9e00b846716ce459425c51e785aa089c16791e582ea023a1ddc5cd224e10d41dd8c6a8507148400b82070506387c6de8c85083a046c1e551e3840e0b547bb91d7848e02ac03a4ffd8a4a07547fe51a784ee034c144478d8b061e3280ec6590c9e146280cc5b7203118a64c7862914753d761c78a2a8c530e0c51940d98c5203443028609203a036407f83f31439036680e80d90c0a18247ae91a7091e0d9c8eb51e186ce123a7aecf5d203a471630e86050c3618248e2848ea3bf0c3c78351dd813e02745064f5d81b203e47ae86290c36263c4e58a11004202fc04e91dca03b036431491d901f2472480e898ea3af02d4047501d804218a406c861b23ae47647ae89cb017e407451d809f23bb011434186ad236603b4511828f061e0ada80ec6050c121234247841f20393d768eb80d90c5218143048375091e123420f91d901f23d744c78399203a28ea8edc0bf01d9476630e861b0b3e28727aec61d0c36)))) (q (q (ReplayFast.packedGroup 6 0x1d741af8ea9086212842dc8cf5049a1e320bdc17b149648fc54382910d6e2a0c150c0f11516483c1508ce885231ce42958291154205ec52580f115160dd41d08a97152a153c7e5452b82f6292c0448d8105222a848f58a9522ce4624426839115390a460bd8a4b247e2a1c0788a8b132614ac547824d01420a42295c3a5011a02241368de30892311c8b3429182f6292c1d2852b153e1a04148452b950605dc5428179152603c454582931ade1acc295468188161b5c54b452b952603c4545817b1496339c7dc8a88852305646be8c7b150605ec525923f150e03c454582911ce205d47a48a9285230564075417b8d022a4c0b88175150e2a0c738817b18f61e820bdc17b15421a045498179153e2a0c0ba8e7102e22a1c04d8d6305222a5c36b81590d123504544852b1af91b5e207840715461b5c54c452b81e22a2c129824d0a550a463408a9302ea2a140b88a87013605e454f8a831ce203c4545815908163e3c7b78ccb18f62a3c1298689151a35041488a889ac70dd454a80251f9a3e3a340c68115051b5e19c8f148d0303c4545829302b203bc35a8cbb01e22a2c14981591ea23ee465c809d151214ae5468a8f0523088c6f7417b81e22a2c295809b150e05bc0b88a83150a2a4c149817b1bd231ec0018689052114ae36b80f1151605642958a970a9e0e248ae825915260a842b9ccc3009514ae6b18573153214ac54f86d70d0234f669e8a948d0303c45458159011a022434186890d0e1ab435c8ea70da63a94129824d152605c40ba8215150e2a0c54284491ce21294278810b0d02063a6b1c0f1151614ac54f86d706ea012c34186870d5a3a941508a928ae703c454586d702b215cc1ba8a95004a358c5518eb11f1b094c2d38a8c9d63056465b4573867203c4545857d011a393c63f8549152a00941ca80470d06335c6768a8d0a4e169c2b946d7a4ae01fc36b8dcf8d06012a295c0f1151605640bc852a99d30a4c54946d78d5a01fc0788a8b02b20a84295ca931ea22a0a1c2c0a1013a0d76543923f14950a860ac817505422a0a15dc09d1a810a4692b804882f705bc0bd421582ea05ee6748a8281e32a0c10a8aa30522292c15d817b01e10cde91a8a9285a315840f942bb9506056452580f101362a740778c7b0d12012c021839d070e008c5508a971e262a2210ac385052208540be80fa81e32a1c0b88a9302e62a7c0b78a85042a07c41c2828f15463364207825d0d6a03c4194809d0a5508565438171152605bc542808d132a07040db81bf15122a3416882bb204e065c3e08829026e1b2c364864d0e4208544039029047d0a8673880ea85230a4491f808d132603f414e82a1066e1b5c6f583851cce2a8c5508d8b24b50cde91f80fd15060a441478a87241e1abc35a86bb0652124454b829105420a7414f828f247e2a1c0bb8e71066e06fc75983850a92149c5518eb10ae10cde0bb8a8515262a3416882bb1b32373c0c384e910610a460ac808d011226544c981f703e2259c65a8549002206bc0e181c10dae2a345448053152e0dd45418f8d02f205dc5498a851ce20b4415d80eb10361abc35b91ef09da337c39c882d105e349c1ae844f042a0cdc1484f8d83e2023436b84909d63103454a828f247e2a1c7588a9b074a3e6a758c40d065e028c1bb8eb106b62a4c39a817502f231ec7388f8d153d36be01b81dd0a3e36ba662c09b24451ede1368a8e870b07cc2ae8aa1219e2a5c0f8828f0a92056454e8385150603bc35b87391f962a522a1d14509ba1db439a452b998a2a3a0bdc5cf051e02240f8896703ee06dc5468a8904ae05ec2a1852b149505ee1478967151a095c0f881b71512070c00881f70b9e0564046808902f6014c36b8375152e103490080a315360e947d6417b949605ec3db8aa1081a158454b4eb184ba1034671417b82f62a8c525809b15260564758828f196a2a2401181f703e2259c021856d035e2a343418687152e095492786eb08162a7c0bb921915093ac6525809b02b23ac4902ca8900463c940214eb182f62a8c525809b1526481454b83891d62012c54f868302ee384e3568ce999b22a12658ca4b15260c0c127809b196a2a2401186f9041e2a3462281f9152e15242d38e13153105ee92d8a4b013605ec542817719622a7c2078ce9051e32d43db8a8899d32a4c04d815919d20ca466252058ada3aba758c09b02b202241c4840b0e66093c12a8a8f151a0a56111826c82f732c40ac8a4b02f62a5c2a5840d052905ee0be810302f6264c59680c3149648140ac8a4b196a0a3c7588a9481e3030c0ac80f09963292c03e825704ba09445468a93151e06fc0ba8a83150a32c4902ca890046325c6efc28f03e132c665a82f51d25150e0b88179150e481454f452b837e06dc295923f24ce2a5c2b08aa10a8647ac07e8cb11bbe4922933c01100a60dd40df8a8d1546095c2a4840d06be2a0c91f8a8702ba19e405080a3151e2a6c6f1830d01f91b6612b8aa304962a3c36c8d3ea46f499c5499269246e2a32935cd8b12cd499e127825d24cd49a6125825724cf2a3c551926581723432931c9671519362e0588d8b152149861fe8331076d497e1ff874b19e23c7a7cdc0b3247e2a1c0ae8053152a004419781f30a923e6c0774c598742460c62c525d8bb62a6a92dc5dd151d49662f28a9a9b7336e40775257872a) (q (ReplayFast.packedGroup 6 0x3c22b8053011631fc232848c81db2a0c05e801701da0dcc36b8a9b0742292c408808300fe03ac6618d3c90231b5c54d80ed01e2359c07686d7150603c41c2881102ba2a1c741808e8daf03b45418cef153e2c540ae8169150e2a4c74e8a8f0bbe1b5a58acb1514960a4454180bd01d631ec344833a962b005c0768a9d06e60dd454180bd247e0e8c5438aa1152a057427c85db01d62a8c35b8c470e9e1c645478ce9162933be1488a8300fa02f40b5840119912046541807d017a33220f6c2c7151903b6541807d017a0fec20f8413153e2a6c0b582911991000e541807d017a000c1fd841f08262a7c54d816b05223382001c00f1022000c54d80ed2062292a076c1ed151e0e1400b881106e6152403e8a9d01da31ec3448dff15161584550839d009507b60018a9b01e235da001c01710220dcc2a4807d052233bc54f8a9d08ae292c75180ed07322a3c35a8c7b1d1632ec3448a8b008a000c0f64ea381da31ec3448ea299df0a44541807d017a05ac2008ce0902303b463d86891022292c6778a8b1d162a3c1c28d3d15363a8e1c2833a9a7b0e7c69e8aa09d1700540788e8b1d4533be4088a4b01da31ec34486b519760dd403e8ea71d4a2a3c03f8ea2902303b435b874f06ea48fc1d08a8715362a5454e84f9162a33bc5478ea3188e2042752c37500fa3a940234ea7a26e3a9600181e681db2a0c05e80ec9d472a0c03e80bd01e2023c04880b5150e05746704e8b9ade433c5514ddf802a377a6f7c28f03e937a613f90049b733cb478d4d9781e202441488d05811e105c54d47418ace15bc30c46c1953602cc52583890095159600a81f280fb01f42b2833704fe264c12e825515462a342d290f28acb341403e435d8aca443a03eca8b04a62a3412c8a9300fa0b1c00b800f04174234802407d9516093454780f100fa0964549808f04a62a3412d8aa3002a264c10585a504ce43b417b407d95160d7454d824d151e0964549825b154601f405e80f108462a7c36082ff19a20bec1478a87060213dc6b48a828d83096c551841d1532108c54f835d1536094c5468259152602f415c82c7150a129478886c10e823ed454a435d84b62a8c07884172499070e4c98b2d153e070c55181bf151a095c20182910032365c1b983a3152a292c541816b06b9365e20c85b29adf100c2068a9b1a7f35dc54b478f82d21a1c148924f151a1a0c39780090ef209641278a8b151e49ac5258eb30a9215b43c78a9682b305a40748f250522056402240e982d20a440028001004603a454486b70d623abc39c85490f1e2a5c2b68aa30806097467a454389ee058454b83ff0a862a7269ac0f10836495420d8d3515462a5c54a80f1149635bc2a4855115163abc0478a891d662a3469f8a829adf0ffc1488e029a6b2a5c69a8a949ac749145434d3581e2106c92a8a4b07fe0a446df85491c0533be38c8739152a33a48a18a9699d30dd427c829119d22a7c2008161132b10c41e689950a1933a68f6922509f205f4148842504be0e8c52580bb152a420c34486d324563724914818e962b0a442128a99162a0ff42184c47884203c492a49958946136a372c0b11a690c7e91f8a8701721a0454f816101e23434551840f152a339c5448549188e2a2c0d8825b132a2a5c62b84f103d20c7c3724995932a3c6a623c0b9074a361c79482af152126566778558924f458468e478d84ae07fa158c5490f1a2a2c0fb826f04da0b6490385cb0b2e0ac4548478d8a92154436bcdbf15451ace2ee8aa28d0302cc20a852b81e2023a22bc457002614ac5508c650ae7004c6bc8a8f22de48fc54380a106722a6454a8a9b162a0ff454e84f9071610c43a3922d0ef114ae22b833915322a54196852b15362c541fe8a9b071a0a4491f8a87153a13e4218874b0e563ec45448d97248514ae22b80b32305115e20f905b08ae2a2c2b685611546085655085db042a2a6a259c0f104a215ca22bc52b08ae2a6c20f923f150e03c4259824d0ae7495454744b3a0b61524541815d09822a4c1488f6b19962a342598a848a57115c54d923f150e2a0c0ae848520b615240788993010a100c551856309822a4c6e48db9051e0bfc026908c89830a4c7dd8fe488af107c10ac0f10166023a0bdd23f150e2a0c0ae845681e303c40bd8a9b153a0e2c54a4159871e2a52078ca9d01e22a2c0bd8a9b02b2100454f817915262a0c1498173150e05dc738829109f214ac6b4415982f62a6c0ac8215152605d40bc8a831ce22a7c54e80eb0d6e1c64751421582f62a6c148821509822a0a295c08906020c0c1378a8e898303c4545817b15360a4412c8de486bb33d434390828677420c54a4291813e028c1ae42158a920a4454b817b153603c45458215149648fc543833b07462a8454a8a9d0a9a13e45518291152e05ec54d8159098214ac6be87790eda1d1c21883cd0a1a128c27684db153d14ae0788f8d151513060bd8a9b15322c54198920b08610cee91f8a8705222a5c0bd8a9b01e22a2c04683731c9e0cec54c83f11d162a0c7a48a9302ea05e454284c1153e129449342158a5603c4545825903ca2a4c2b982148a572a540128eb085430ddc6e2429195062a740bd8a9b07fe03c45458291150e48fc0b7817114962a14549809f0f5d0a460bd8a9b06fe0ffc0788a8b02b2265405184f905421adc35887390e9e) (ReplayFast.packedGroup 6 0x2a5c22b851310950c7e0bd8a9b153a0e2c2018291247e2a1c541815d06ae371c1978cd5063e12421b0ca9502f62a6c91f8a8707462a5c2a18dc7153e34d454c431f9532106c259417b8d0205ec547831f092105ee1b0857d06222a8c1d280b300a6004c733817a86c345bc1c2857d06222a8c541923f150e1a0454f840f02ba2a5c63280110cf22a542ac832f15160d842a48def19c50c7e20983a5063e48546bc45a1883a49522b5c3ff06ee36822b2caa3083a2a642118a9f247a0cd414883fb037e2a34125922119a9158e1dc84211546070c204c5db1541070e0e182d0858b264c16243b981e2023c0fb80b915360566548828f053e2a0c0ac8a9286bf2a0c0b48d5c82f705ec545435d8a421512188caa106ba0c4407d435d98ca0e940098f150d021242188c0f1224507861c28a8f05222a6c07881e11ae62a7a0f0ca83070a2a3c1488a9b01e235dc54b81e107121cd439c8c7b0d1a3e3c000804883c303c4048829115360e145478d0d154635dc0478a970822078419a8a9884031bac2e780f106222a341008a970ac23c4c5448e6b151e07cc0e18d7715350c4620483111d650cde2e3824886231cbc2a4856119d62a5a100c4090e4a0cd41dc84a30e5e35ac35686eb000603c40fb81f3035e080415c812524a62a12105c72f227d07861c48e6880fb03c46b98a8714962a3c03f808307f601f454581e115260c0c188828f041613c46b4818f0bb20004368856d0aba1a1c54b9171238d082e1478a870606020c1fd80f1132613bc1058a8501de1ad41948d99151a169477f829d15210c465498303149601fc0428cb1196a2a84544855d0df207e4737420b93260c420f0ca87149601f4545899304160784188cf531532101454b856d058b2cb40f941e181e239c454281e1057248d417f420b87f603c421a8dbf0ada15ac54b840515320cfc247407d80fe020c04280f10f323dec548828f15263c1c17f830106220ae403e8e71150a0784278818f1b7e1b4c2a48dfe83c3020c7e484a31a721e8203ec00313260b1403e8a99080a2a5c0f08fc9090a121c25786190b423c0a0f0ce051b7e145c2b1407d9ea638147f3400381e2005c0018a9704162a1403e83fb081610141ff8a9f15322a6c25a83cb086a3d4a03ec20b150a2a0c03e80bd01e21b5c54f81e11546108c047833715363a0c6c48a871f2e2a3a19bc33706ba2a1a19bc003152e0cdc545923d03c22a8c36b8a9f23222a3c91f8a4b1fa215246df435d8dae2a7c3d58a8300fa02f487b41e18dae2a7c3d58a8300fa02f40f090f7150d078636b8a9f03c22a3c541833715161eac03e8003152e154440841e180062a5c19b8a8b0aa21b5c54f87ab150601f40f0815d150e48fc7088a4b24622a6a19bc6d7153e082c54280cd01962a0c03e80bd002a264c3d5833715460d740fa828f19c205a46eb8a92866f1ebc0018a97150602f400a8b1514960e0c2b2854906be1cd463d81f1051e3c2c19b4b15802a07c46c58ef48f5f1b5c54f87ab150603c454d8e11082a2a1c047815d0166292c0018a9700fa489c39947ab81e20244148808f082a2a6a36bc7ab151600543d786d7162a249e2a481f28daf02f454187af02d61b5a3d7c7ab15160a3c00184d704162a1406680151ef207d23d5ca830f5e0a4c3d58a928f5f000c54b87af15461544541816b00fa02f467747ab8f562a3c078828f19d22a42408cde5124e2a4a3d7ca8302d601f405e8d9719911eae541816b00fa02f41c28cc88d8315440f0c67903c20d82105c7af1526359c54780f1070a354404787ab15461b04545810300062a5c5418017001e082c20283ff245e2a647418a4b150e1e6414785a71a79082e3d78a9301e2040c00b800f10220a3c10582fe90232a0c0b18d67151e0e1440847af9ace1ebc5474d678f562a8c5418003152e01f40788d971aa2023c05c8a9b07fe332a6a8c7ab15462a0c0b18003152e01f41fd841d082e1a8c54c8a9b0e720cd491e83589a7b0bfc8468fb28f5f0e143608a8b15061ebc0018a97150603c41fd83ff011e2a6c0598e8314963dec54347ab80062a5c3608a8b0aa22a0c05e80f11a7a35440488291070a2c540478a9b151e0a4c20a841115262a4454f8a99061a36943d54d5180062a5c20686c115161544541816300fa1a843518cbb0e7236e269ec003152e10343608a8b0aa22a0c0b1807d017a0a3c677cce1162b000c54b8a83017a03c40488291011e2a6c20a8411153e383c54c46c182061b0400a8de903e91b0600a86c1246a07c2360c103223200543608aa1162a0a441c28a9b151e07c418f8de304fe0a9c525831b01362a1a58ac6c1154215746ef8003152e2a8c2068a8302c6204605e86d780fa3382360c10300062a5c54180f10afa1b5c6cb881107f60ffc0478a9b1d061b0405c80b3150e1a0c54786ad19b20a3c65848118006040c2be86d71b2e2a0c0b1807d1afa31ec6ef8cd88daf446486085710c26033a076c4131535000e36b8a4b01da1524001828f150601f400b899310222a2c1498a9315222c5403d816b02ba058c54f8a87150a107c18780cb019a399454681b503d2335c341804b06ea157c92b8aa0962b2a0c001881115162a441498a93051e03c458a8a8f19d30c3417e4b1595061b5c52580ed0a9201f405e83851aa237fa408cddf00051b5e076836b002e))) (q (q (ReplayFast.packedGroup 6 0x3b407880b91ade2a6c55183ff0ada2a5a003ca8303da082c0f682150d061cbc3758a8302c62a14003818b15160564547800303fa0a8c1378a9705222a247358a8d037e3a7c73182c3066d0a460768e83036e2a54493856a84df2a0c0b58a9f13260b14242874083fb03b40f682150d061bac5418163150a001c0c58a8b02b22a3c048817b1496000c078826f151a07f464a426f9d3e068473241fd836607f20f6c18b15162a0c076809102f6292c65b800100463384544828f1969062e0038a8301da02440f6818b0d0609bc543815d0ef1062e10a818a84df0c3c54841ed800e2a0c078818b02c605ac5428a9f042a1a0c66b8f07051e0bec65c81ec842b03b4541815d150e079e741809102f60cec525418b82b22a3c541817b1ede292a0acca8301da02d4543815d012205ec7b68a4a800f03b40488a83152605a467a86e30d62056454582930316001c785415982b205ec52581e7004648e20f3ca83152605a40bd8a4b01da024465b418b8526079a0acca93042a2a2c1478a8302d203b4048877919ea1b343588159150605a4076809102f6292c00180f115363a0c05c8a87151e336418182eb150a49440c5415982f60564525421595062a4c0b480ed012205ec7a88a4a83d7088c13541c389ee1372076c0f1011e03b40e18a9703d62a6c21092248417057454341eb8386082c54b41c38386020c10a41c383862a2c0f58a9b04de03b4126817b14960e14913866e84df15442a783111545085607681c3151609341c2821515461034360421583d62a6c07681c3151609340bd8a4b070a0c442a783891aaa2a642d38a8d247633b20f5c1c3151605ec52580ed049a0ffc1c283830cde15249188aa303d62a0c0b58dbf153d0806257811e83d7070c54583ff02f6292c1c180ed049a0e1439941e18046011c34186eb1cd5070e07881c31536339454c81eb03c22a5a0f5c1c304162a6a0f0c1c3153603c40f08d71153d07860bd8a4b244e070c54d80ed070a07845508311154609440bd8a4b0402373a0f0c0ed02f6292c078808f082e2a8c2a58251244235520e1c0ed04be070c9218aa0838703b40e1855d2449070e0e18a9701da097c0788ef503e6159404741c38ac208540e140ed82f6292c54780ed154207ac1378a9b03c22a2c2b0856283c309bc54d8291151e07ac0f080f1063e023c14a83fb083e10845448a9f15463c7412d8cbb05610c7e1378a9b05222a3c0f581e101e22a341298ced1976023c1fd841f153e0ac67878a82852b0a54547426f951e07ac105c4130a5507ae2958a9703c20fec6b1817b198a292a0f0c26f04da082c0f081eb152d095e20f808e83d703c41b3808e83c3082c1ba80ed03c22a2c0f58a9b05220834550817b149615441ff82b11546095c54685a704462a6454480231ada011a12bca9f0522094c0da9161152605b4684420b81da078454581eb153608342a48aa102f6292c2cc853104162a5c2a883831546074c54482230bb210746de41d38362008c92081d30dba1a2a105c0ed154215242cc80f11c9e023c10584211545082e2e78e3483d703c41888aa30aa234fa0f0c54904da09bc16c85c7240d03b60bd8a4b03c215240f58a8b07723abc12b8a89004603b454b854b07122a8c023841d0d06082c54c40ed82f6292c2b180ec83d70784078854d0a9e2a8c1218a9683c307ac55180f103c20c7c54541e186c203c404783fb06e22a5c1bd8a9b082a48dc54f817b14960e2491081e10ce90dee0bd8a4b07122a542b580250e721a34920436182f6292c078836115160ee47578a8904ae0dec54b8d770ac62a6a1bdc17b14960e2401183fb1cfd0d860f58aa301e20c7e047825b02f6292c07883fb04ae0c7c54b8d7724b90c7e1c4866e84af05ec0f08a4a83d703c404780f124ca2a6c0bd8a4b083a2a642108a971aa61ce4346839b052201140bd9211149505ee12b854906c205ec1c08a8e82f70d840f58aa301e234140bd91ec84af05ec550831f04ae2a5c0bd8aa106f62a2c2a781eb154603c41c08a8f0bca34121c0c257152e07ac551817b154248fc54380f124ca16841378a9b011e2a64180829107fe0e042118335153e0d6c0b084f722d61cd21bdc257152e07ac551817b154203c40f98361011e105c54d8c5d0bca1eda1b0c17b15420c7e05880b31ac1095e0bd8aa103d62a8c6238a8f04ae02cc92c425783d62a8c10ac4210a5507ae0bd8aa103d615242a58a9724ba02cc62c41eb842a2a7412b81eb22fe2a220f5c31f1536085454b840d02f62a8454a837b065e0d6c39b8cbb04ae2a2c12d81eb24662a3c5488a8305261b9454942578812085454b840d02f62a8418f8a9b152a0dec197835b0e7202cc91f8a871d662a3412b922d0d460e145478eaf03e60d842a0826c881308540bd85cf000615d42048037036e006c2948fac8813173c0bd82150aea2a8484a836124d6496a1b0c17b15420c7c54d91eb1512085454b840d152a0dec197835b0e62337c0598a8d249206cc136820d0f19085610a841315360c7e0bd8408842b08540bdc17b06c22a8c18f8a97074615cc78a431f863e2a3c8b78a8302f62a6c91f8a8705222a741ff815d06fe48021b0c31f151e05ec923431f86c20c7c551436182f62a6c91f8a8701e2311c2d08a971b8e2a6218fca95247e2a1c0bd8a9b06c22a7427c838b063e) (ReplayFast.packedGroup 6 0x12bc54184e105ba41c42dc8069150a2532543c46107862a2424740698cb60b6416a82dd02f62a0c2768a8708c201a479f8dd30c66395c8fb80fb1e4e123a034c65b05aa0b740bd8a8309da2a1c31984610cbe3cfc1e191f7023a3e1c00a822f00d216bc6e491f49513198432f839f07dd2a1e23085271e7e47dc77f4a85928e1fd4826894095073fac0bd4a798cb61d041564a778b0e21fa4c9c955030e1fea473cc8f0bed15563f288fd209a242a0bdd0710b720b7416a82d914ee1554473817b14f1239e230865b0cbe239c7848521078638cc79f856309da47dc81d455594ee0b5416c82dd0b722a0c2aa44b9932612e22aac4610cb6197c4898f090a420f0c7198f3f190e38d42b18fd309da1552541c2d505ba16e48388661104e197c53b82e3150a29e427684eb08c2196c5414555a3ee1552542ce2502061e1c634901e950714841e18f3f0b56321c2b191f70aaa3f4a53bd0710b720b7416a82d914ed29e64a087f511ee232c06b827305c60a2437f87011a061c7489983070206061c320894694ef16dc4a5892308c225643ff890911be035c79f903702061bfc681913294df198472942ab968246745b18bd505562f32525c5b90b6e252a4e6c62b091d264e230848a92bf1844247493585360be2499c95920a21ffa493c55f091d245e065812291b30374072801a90af257c4b08c4911591bae0ad86ea8bd316ec2f4484d8b7a419233cc0b70cf1212e26690169093056c8884409804a1022423c61f23dd0efe1df8b6690230b6c80047bb880a3d123dbc3cf24c11a9e33486a685430ffc15047af81623ca23d5c0b904d11e8600f89cc8f2f18bc8ac478f882239421afc13906bd1e3616b8b8c8bd716ec2f5476f8c461e5a175c0a105d51cde2668ee4863b0c747c84243848616aa399c0a91f491c6e01e871a8dd702548f44315899a146432883ee840308448bc413f82ee031409f820086170c2c18a86628dcb183c7e74215842a3da41c38f66842b08543728393071629da372cc1b073229ba10ac21518391b8e1d28f468dc30d3424b8e428dbb401c31e46d98a62165a36bc0e508fd1b0675982c88bcf16e42f3426f8cd2133c16d8dcb04dd1ace2678c908d4f133c8df469989321eea340c5cd1a3119e620b8e9a842b08546144675a0de368a337c999088a144223cc0d708f117de06b81308b4b410c577879c84ef131c2e483bf07ed034e20b8448801706c401486e100161a443388ccf1dd609dc2dc80d318e51686317848e8aeb246406b87ea8ae73f7c1e3808f0acb13b408845638bb216aa22bc457154a2a9a2accb7f17d1150e8b28dea851709d4145453b9db23a42178c2f104f638e229bc6251a2d0d762e1835c8a5700ac1a7916300b913ee3ca864d0ede1c2427d45298b7e073c75c44fba3a614e2259c917095f0acc75f445395f62dd455d8b3517662edc1e887a8845b05740c6417b8a42062c2e4835d1c1600ec116817a88a31144229885688af01545528b31042e2ce2229c84908a20d1c4264451908e212221dc40b09ea0d644e1849c88130e4c7f48d07238d0f8e06086a6877300f401d8154870b19dc2fb85368703139c28984130921062616a82070506124c81e4183892a10bc1a585b70b1214ec21d8c771d7a39ec726877309f607340e8845108a606240c1826119a50dee062811e86c300e4823435f818a05bc08f433b807201d2021cfc100850c962e28f4a863f171c10382d5048d0c4613d900c861f17dc625415185ba0542162c46306de123a161c6550cc246aa158c03d006e03fa14ac41b1d2d02ee05d8ac91576083c5614291887223ba137c66905b60c9210acf69071e29e2105c5c107c507f66c8828683db172c2a241eb8b8637520f3c0c31b4d07662e382070b61062e1e18dd882f701cc056877482b3191c62840f18b9a2362076c0c5229103a616d8326817702ec5e98213175902ee10b8211174d0216329910480fb028c6f04043926a24ca003c0ab044e09b2001c003051e062c5458a83000e03b465a8a890db2498a001c18b15162a0c0bd8a4b02b2001c0768091000603c40218a8f01760944125824f00fa2a8c5468a93152e0c440df83890096079c70986828087062c5458007150603b40218a93010a2a3436c8c94810b010c549818b15162a0c0bd8a4b02b203b4048800301e206fc0f38a85192e00740118a8904460762021c0ed01722a6c0c58a8b150605ec5258007010a0204048825d01d22a8c02186830f1e3d3a0f3c2c71d3e398c09284c9243d062e54880ed000e0934547825915260c348668a8302f6292c076809103162a246a086830d5a001c0408f7c8317001c12c8a93049a2a3c186825303d62a320acc00701da02d4547824f1526092c546825115460934545808502f6292c0ac86990d0505660f380ec80fb001c1278a9304962a341288aa3049a2a2c91a8c44800f03b4048817b1496001c0ac818b1d06100403e8a9f15160d7c54891df1525062e0bd80fa82b3001c0418a8301da02440bd8a4b051e0564545818b152a3c94841418b950603b40bd8a4b15363a0c05c8a870f322a3a0acc28f01062a0c076809102f6292c0ac920480fb01f454b840108062a7c551856d0589056603e8a971e262a840db81f302b22a3c2b686b280fb2a0c076817b07fe10342058a9b1d062a8c03e8a9e82b3)) (q (ReplayFast.packedGroup 6 0x43449328b3d09822ef2377c33d0dde2e3a3f3c39f1ea91bbe16e80f7241a0cf45a28a6d16d22b640958ccc867b0b5416c82fa85db198432a851909ce197c176833d1eae1bbc0f68ce701f50bb6176853e8fcb1ad413f85108f0f01a416e86550df6198428a817d0faa09d414487070d92329443847638c66095219ec65b090a0e7c19e855e8df70b5441b46f98b0e3efa377c2dd091e3d5c2328f9903d91b9e00b801301cd1ad607e8101006a039a288c2fb1c71056682d8f568263396416c89190262198432a85111332196c32f82c302b218ac8ad849122aa31a41cf8deb19ca3c542d5415985b20b5416e8069017204c448e86610caa14540be820d02b21ad43738891243a32943638c8d22491b9e24c88e5086f041406b88e682b301a4098865510960562176ce2b03ae151a0acc6550cc2144421b849118d20dac286865f0ac504c626b80b900d20b7416a82d90caa04c417684af0fd623c448e8919124a041424c890f0872244c2dc81588d6b1fa424c87e685db01a416a84d705ba0b6417644b394aa1b42176c8c30fd623c448e89190aea113c08284a91ff21d8a098c4d700d20b7416a82d90cc2195428c817d02610aee89688bc82631fac478891d0aea041409842558a1a3dd2119c4b3123648740bd422f9102165c5eb40b98cc2195405c85190352144427382c3011d08ae3f280d711f908963ef80d711a5063e48e89190aea05ea05cc2d500d20b74161812104562d840c7822505aa01a416e82c3024208ac5ae823305b2083405c828f04aa33441174255964a2d5c0d98b5505f605745b280ef04aa1abc66f81fe81730b54161818f01720b64330865505f208bc28a823b89ce023a117c22b05aa01a416e82c30242063c1128b5d16ca095411b8ab101720b646e980f501f22db45768b251646295c8d98ce5012608ea0c7c2d500d20b7416181210456063c592828f16be13c416c820d16c20aec11786e714ae027437c86ef02d203bc17686b48ddf1e1c41446e781f203dc5aa8aed014202fc6b442bb849e09345b2829f16b508be16a806905ba0b0c090822b031e2c9414786610caa08341178a5701f203dc28a8b5521fa2bb47068b65156244ec7d58800845f0b5403482dd05860484115818f164a0a3c5af82d9013a08bc5b2829f16b61e645aa86e71ba605ac5b6422f85aa01a416e82c3024208ac16c90fd0352374c117418f85aa01a416e82c3024208ac5af84f105b20be45b2824f16c2063c87e81a91ba603d407c8b6d16462bb45928a5719ca3e4404e823b96d61ac42038cf4831f0834127818f16aa03d407c8aed164a295c67e8cc32365063e0af818e84571954330822b23f62664117cd75092108ae481822b15a6142411582dd0caa293c080418f8142099437d818e8457240c2848e5900d20b74377899304562adc578913b045e08ec11b920d17322dec5b98b7d017a2e440d98023198e0aea115c4f109d2240c37782d505b208340ad809b14b22aac6ce86af0d6a1ac463d8cdf19761b44344818f04562b1c112823315822ae40d98a5c84570b5416c82bb06062ae456b822b1a5a0be45608abf051e32e252cc4e909ce02b40474a558d6236724c9c0411a451bbe481850909e2264c52a86ef18f6367452c4a558a12240c36886b11b3a0b7432a8a55149e2aaa377c4f10a12240c4c986ef14b32cac0ad8129031a0284555823716751bbe37780d11206142427484f105ba19540b180fb14b2293c08182d505b2083455b8eb5031a028456382251582297669382fb15ad29660b180d1020613c452c8ab71d6a06340508ac7044a08cc56081b31571296606880fb05ba1954527cdfd0e6e2baa4c9c06914b236743588c7b0da2264c53180f7149e08bc11d8a6103662972531c003045e08ec58181b315f1264e4c98a5902c6030c53780f715e2298c050818c94df0b74527913b047629ec52e914b14e5298e08182dd1d6a44ec11d8b1715f2452c5874993932603dc0018237160d264e527823714c5240e28484f100d20b541068993120604ac0ad86eb1bee1b44013801f0d62367452ccae701ee2952481c9030a12135c5958d9d0d5e31ec35d8691197a1a2453780f714b235643d083cd17220f541be8b990a1a2e5a537cb2b02c6030c02a81031d6a2bc40848f83004e2e44227806307ba0f542534993967e367435886d10dd62e12463c459108e155c2d0480196aa2c945b58b5f118e2dc2098c1310d8e1b0c6468c931fdd05ee7978ae480d3195433080690c8213846fa8511229e1452034c17b05aa0b740348a6f1216197c40087fd120e264c4aa48018aaa19244008e2d10d120063f287fb0c92125c82b8ed11fda41a42f981cb0afa200475e8f590a6624ca541c4610919242e401890b12ba264e3248a82924f025402f417b82f618ac25cc46109c212320bdc2d905aa0b74034817b097219846cf88fd097223c432a866109721f942308993095e249a4c9c0d720f217ec47b89070512061c7f98707208204dc081877707b63bbc25d492781ae19343d991810e121d54139828d2092232c0e5834d06ba40da25cc6550cc2367c25787d504ea19248c0864d18e61c8c2ba899323e60c1a0bdc6550f0a0b5416e817b1e1219841df862b08c2196c25c84ed1e7e47dc49344b988c212e2541c0d71d8505ee3158655150e1e12034c65502f6) (ReplayFast.packedGroup 6 0x89209bc13500d203544378137020a1bea09bc13701ae11ac0c78187026a0b7403480d505aa17dc36386c30d9632343a98c9302f6191c3268555030a0a2a0bdd125120104de288813512ba03560c782d50cc219541068d9f02fe08cc06a813711fa195416c82d5031e19846cf817f046603541068137095e061c08291f3057d04de0c3843701ae113c0c3864702f61c1c38487010d921d54326871d026e17dc57284770612015404b8103092a00ac1ee8ebf00be3b0434986b11b3a060407a80f914a1060657180f714a505ee06b8ed7095e206a06ac23305ba195433081811b3e12bc06a87c90f7e09cc323844f0f8a1f4472a862703061f3a06ac655095e08cc0c7817f05ba198416a81811b3e1f043e487d10f7e09d417184950576189c0bd870d0e3a1dcc14b829901aa0c1418381e51f2e136421342bb86ea19543c284af05ba0b540c087010b3209e43ed82c120a509e6380823b85823442119c06905ba1f2c3308d9f00d2217c0bf818f030e01a432a82d5095e20bc89287010e3a0f5c183417f80d202e416e82d5031e083443586611b3e241c3e68861020a113c06b8437224a05fc37f870719261b243aa8e150952388c23b840707aa00ac49384dd0ece1a3a0c7c0b905b220fc0c7806905b224720c7c18f05b219846cf8918831f113c32382d905ba060416a8655031e1254119827904761f0a13cc8ed11ca12bc72a88bd11d609cc31381828477041421b912509ea42fc37f4233826a0b64492418f85b20b74034820d05aa04d423586610caa063c25782331121063e11d846b031d08ee3f0823b05763b2457241838b6e313a0c0c2d9026a06040c18924830b113c5728e8f1c2a11dc24a84d907a614d40188f168307061405c813500d206040c182d5106a344c38386c9044a04144b242259fe625b20c2c1350302060c06b843f12b906060c180b905b2198432a87130df606040c2822501a2035c24188610cc20b6405c81830e261bec32a8181030a0894068848301ae18bc31f858f020a0cf413c4225820a1c3a0c2c62f0c7e163c0828275030a344c37f870719261b24652883f0c8e13d46398e8f1b3e1bba0c0c6fb03061c4c05c806905ba0b5416c86610caa10d40c0818581a2035c1124181907e04140bd8d130dfe1c1c68186c9225632941708181030a246475f878508b2120c4e688c701ee158448b9120886b1c4c0c186fb020a02e421a870f8e1e323c7f9470f8caa1e1408286470b1e19542578d130dfe323468191330ec6235a21ac1830172198406880d70906218433080d10906060c06b87130df6041432a81870fbe163c25782790e1e10d23efc6550f091e1e2c787848ec716dc33b470f85c61c3c899471380d20b6441e8655030602e403482d5095e1e142c7886b10da16dc417864919ba0f5e1718820830701a416e87cb05ba02e43e682dd026a060c3e942e585ba04d43e941838caa198416c82d505ba1f0c32390af0f0a163c3e082750f8a1f3c2db818318e642dc3e442538c4a328a09ac6611b3e0b9412983d71a261c1c364813500d21d8c8f887128ec70b9409a82dd1d961f22389cecb12a11bbe2db89148dcf10b42f646b581fa1ad400a8465018e3b5487f43d785b204d417286611b3e3b2c48c41358172094c034813507ae041443543d781720b743e6413581720b741eb81350ff90f5e0348870826b0b941298d130dfe09d438386c919261b9c32480b90cc231cc09a80551b3e1bbc1eb8e1512a91bbe17282531a261bfc13a8c9301720b743308d9f150a198432f8dd51bf215f41d9908b19451b9e05c89690b6e094c172902284a702e412982d51061094e16a851105ca1b9c12984971059094e16e82d508ea1f8c0c382528dcf144416a82e505b23b2c474425384a60c24697871d0bea3cc2129cedb0bc2061c76d863d0f4a1ddc12945118cc2367a260c49715c910fe33090b6886b16dc467433d8b6e218a172c2e501ae1984068848310d10bb62be8fd285cb0b743ea42c183960d7215fd12f060d09e632490851da21934160825f03961b2c0fd823f00aa385a129c5e30a0108ee06887e101ae120c4744225890620ea0ffc253036a07fa0f6c2b701f904c620e83ca817302e403482dd05aa0b6433086550262230446a87df020a089468981ed0e0e3b7428a422581a23b4c11241ed89ae09d43ef88d5020a344c37f8c931a0612a415f844f1cb247ca098c13100d20b7437d82790faa21c408291330e263234144912501a23b4c43440b99cb20b743ea80b901cf035c43440b985aa01a416e82c30242195425786fb01720b643c384d701ce119413f80cf0a2203d40f68871020a344c37f8c930952113c43441ed8c92200c172827518e61cdc2dc87f481cf195433080e703da0b0c3c3851901f602cc11d41ed85861e1c27381ec85cb1fec24c87f081cf1e1c27382c301ce07b60d4808e81cf0b0c3c382dd067a039c00882d50caa12bc27386fb0c9218cc03486610cbe146421281ed05da0ab40f98c43086a1d8c70385cf1496242c37c8ec683db0b7432a8f99095e18540f682e514ee2212172c65f0caa12bc16e8f990cc2146416c82d505861e1c3f286330c2e123c3f38615053a039c01a86e7241a01a409086fb051e04c427886ef05ca10fc2608303149a2cbc5bc8f8914b510fe39b843f0a1a090a260d05b0a92))))) (q (q (q (ReplayFast.packedGroup 6 0x70615982af051e336c57580f901ee15b422b8225212a120c0e38651038209a47038229079a0fe4212843f07e1114e22987bd20da2bfc0c390e5173d10fe213845320da16ec21f82630f262b243d48b0888a72dd457d8b350f522aea213c6f9109d0fc6159828f15d603e407b81c90df224e444c41c983920cfc58941c18ca22bac0e0433f95ba2e547068b4885d72d3c5d08ae11c1a2c7a14ecba109f230ba114c419067d071e3048663038e171c62641c78c12198c114856d0ade055c24190950c2e113415c82cb0206145c28a81c7053a08cc11485c50b4636b461590e505d641d45da85e517550bae4b7842716322f840b480bf049e0bac67080a517350a7628a829d0b8a168c6d6845302ca41d214ec515041a439423b41c78a2a120c0e3820d0d02114456d8b471726383458841c7853a16d42e28dad0f661d9425481c6853b439452041c79506114442b8c251841046e021800f002208940e383f10236259c14e874087e315bc32f86550cc218fc3a0829d050a3c0c15b411b838e010c0088cdb01f215bc112811b0ca21d0431f829d0f5e47320e3c5670ada195c2d68aeb0cb603e407b865902ae182c32b80430022336c007856d12ce0abc0e38c4d0596381c7f3848a838f196c32b81c188ae05366c382488237159c2b685ac80872bac07c80f70ade15b422b822500a6022404580b30162010c00a846503e2336c2468be714f2033c3a086570cb2407412483f909de3d4c08d81c709ee036451c8a430bca283a021c0f700a6022c2b680b3044a02c40448aeb01f2159c22b801b038206fc26e8043047e159c2b690951cf20fc43a0865b0cb23e840a684f7132e03643de89e689ef26cc4dd800313722ad44d744dd837e159c2b684d988c23a1a255c0690491115e0db8eaf08ae08946d7447f8c9216e47684477969a2e7c56f8e0d1639115e0db803703e2485c224c633091e3d5c30b844887cb0d341f24437865e10da224d09f223d10fe5978b4506062cf221bc40d19e510d646c847e884f135c21384f51651109e5a584f716550f5e76a846320410f4e7998490852317341484373902e098c421433d8b2a07aa172cf990a890afe32391b08577076420e8e1e855700ec0ee42998b8e14bc10285ac8517011c3d08e7484670b541038cf8845f035c7b842259cce158400c81f284170e0c7e841f581263cea0efc089011a11220e4c813101e0d2c4054159823a367c32e84590c3e16c40e290a111b10476296852f11b1041e0ac8c68808708cc89c85ad064a16d432886570cba197c2e38043023a041a0c0c499092e225a08ec57d0022429400a911508c206043178fb7195231c4140902523420e8c6bd82b51d7e367c02990cd01f203dc63280890a3232fc08e81c9174a3ad43ec41c9857607240ef8aad10f212543fd41df912647cc24a834b044a2abc3fe41c991e642c427d41818b2e166431583f2820f16b432b823308c2010c00890a5064a171c88a86510b660f1c1d9865f0cba16d489c8785022e07dc083808909da47ec08884bb22aa111c08c817502de07240e5888104da41c4193818103ea47cc105849703bd07d660c8bdf0bbe304a0efc20b12d6366c4b4418195be304445987fd00b2251a083d139046611842d983250b5a194432b865d0b8e0f1c0218011214a045c0fb8785222a22040ef837320e2014c04880af01661464245848f096a18447d98181020e03dc6028403179a2d045c38f4917d5041e440810683bf16cc1e381f482cb077c5ce84f31821045e868862f1951010e2d983c70b5a195c11981650086434408b8461009a07c48818e30822f42940f84043846611842d691390b660f1c0b28043022e013c1b9848e822f08cc23085ad227216cc1e381650086197400d8117091e0dcc0fac051011d079601a91988087194432e81e50f0a18bc02186330c2211840fa828b045e12d4245422f8c22118471284ed019e0a6400d4107a1ca08bc58e8adf169a041c5b7428b88c203dc24584b509da3ecc15541e58cba0144027801b022e023a0efc4f51821045e08b84ed1c49059689c81650c5e18ac2cb41658afa0c942d685c7222a19442d983c70cbe197432b85b508c208cc89c861907e641c40f2828b0c823894166844109da123c14c801b214a35e40ef80bd018e055404780af064e0afc15d816515661f520b2c4a302ca224c22b8d9d0d5e1aec0858649039e3b4214cc04d011d079623090710cae18640f2828b896a45520f2c4610516197471281790c82194423086570c320b941f985c70cbe16d4192829903c90b9615184af23410796220857d0b3e0ad40f28037057f0aec85889cf09f50a66320832508c20fcc2e386510cae16d42cf84410c3215f488a82b51d7e12bc2bd80f7126a433463782b905320aee4b48959126e12ac4a54299a16213ec4d889c5020e2672145c3f30b31082e492895d1176200c4a6897300b20d3413189a1041508ce29683c90b6508960018ba515ee2bd41c58b0083cb0be48469098831f0f1c25e84bf1b92184c2d9418598fa36720c1c24b19e906068728c3282ff4104144417b8f76359489f4137826e25242e088b4826f16fc2de889e826b072c68840d5840a14bc0e440b98c923be41ae406981aa0b9405c813500d203540c782d5026e2414330817b1b3e254a0bdc961020a035c89287070d92) (q (ReplayFast.packedGroup 6 0x227621185628b07160c46e43f589aa0f0c1fa85729133191c4b242cf859e22641bd42fd85920bf444cc2c902ea0b3a44bc5bb0b6e22d21fbd03907ed22562e283c10872486a449c4631fed224629b87fc911302cc223487b8116176243ac5bb115521ce8eb824090df161c175486d8872171447743bf877e006a2ffc77d0bfe14e2432c3c11bb1218620d85ae90bf0d941d648579f8e12421e3c3c71bf5213e3248908909716ec2dc85b71139211e4708638907f00d462f48319bd6123a2a2c3c11b790e5e0bb8490871f15141c7839d07220e5c53846e18a4e4024370801a9007149c4234545871e15141c9838b14fd151653a8399184511ee23d865d0a890e3e4018831071a0e3c540483194fa0e546164679865619e4191482f82e20bfa2a6c4cb19010df6533837c8a97152c2a6854f17f9152e5e1854b179d20866028bf707b62b5240dcf050b59202e4058d931e09202e2b485ac9007309c60f839b14e5084e5d18abd04262ee23b8c6130c1e1dc21becbf514d60df45fc44b98c6612e23b9ce2b0ee5200624c904a8ffb418446743858c721e743cf877b07091fee57582488feb12642bd456f95ca03442b742c784e60b1a3f8c01f16850b8e17191330252068a3f5cffd0e191fa68048fb68fcf347421f41f18b2207c23b4d1951111192e049864a820f147c08346318c5e18c2175c49705d50a2616c82888403024c100430f8bde0c3a0e1c40103851ace33486b28aab0b542aa459589d247f20e0c59503810efe26383be8c9700ac6ee416782ce1da22b9c4610ae50c3e325830e80fb058403e41c382c2070a3f2c39b1eb91f8e2e391e28fc302dc8a847df8c923b420c0c8b1112a060424d88a48fb706942678e05018a45ca0bcc17905fd1f3e11a8e608e6f19a468d45418cd206ac39b41f18a8207c43e744bd9a22414c45f411982321f6c25e861717a11f6e08c84be8e831d0485990b910e51f4646d849711a51dc63b88c3e8f9f18bc779417f84e6035c1a6817e8f9b3d0c41344738bf211ca3b1c7631e551f1601d803d02ad1ef62c1871d8e3a21d21d7c3af0b06220a3ddd0fb10310ebe1d785c30a3e15f429f47af8c3a148487647a985ea0a923c9c64911f9036e06d80fa8f033704650477397ce3c02291c57d220214fc30985250869041e29181068ecb022c04681ac8ec7115c1d647538b7a1dfa360c27b0d821ee23a0c58121721c7624b88648e2f3acc75782408acb11842b2471381fa040401a90308e1f0bd4047470d89a211ec268845d11b2120a33ac24105560912318c613090a15c2273c58b10fd116e22d8674875f161c31a88810c6a18c4213857d06d6124427484e7011e310c02883ae8e0f16ec85646fb8b72464a318c63110e519d630f86748c631bec31a842710f618c42be836b08fa12444318f571d9623442b880d103de108c1eb9027009e03ea37dc635084e24cc31a88810df30dac8c546ef85aa436a370c4631f6d168e26a85a28a33133428c46c380e213540a940e98cd2069407446418cd23b9a137c1a504de1a9a2b7c4d50add18060cf80fc8baf175c04744ad81a238f2099c133095917de08791268be717cc2fb83d1079e2b322fbcbf107b62b3a2f9cad117fe0f545f945e981a23974771843e8b670b7403890ea848f0b7412345a98396396a2d1c0711cba3d1c864914f02a90bae1a682eb0be217cc3c08fa88af721347fa456f85ba01c486481550766421a2b3c47118e5091e2e68071048d08a616a82288aab081c64f81d88aa716a416742c781ae328a0c5c18b058e3cfa28bc4230e2d062e2e283c3031616bc2938dbe8a2338cc7f186130a2114563c585e88a23131c1e1818b1be212f227dc5690c3113de2e38662894f191c25344dd853e259a0fac25b03e91366197834e8957185c4af448b8c8e345a229ccd70d0644da129c27304a510fe16e80710b9a09221f8c2dd0b9640b219fc07b00890bae2de86e0858716f468b42b38a36154a144c1a11b9909b610482ce8453081c71b82cd04f63c1a112d16d0b61079682082890bf6180472341c78b2a18fc32886531c750706306860f1915045e1e88d58817700d40294043817602c46c3826d00a600d40218371224e065c07e40bb81760a3c57580430ada115c1129095022e071c05780f302e2319c213808f07f6104c20f8c0d17ba2c2c5a081c11816094405f816b19c1071e05d81ef0086159c2b78457044a42540e381e518ce07262138a1c838f010c07e41c183822b440528ac48383025c04c8bd8822f045c2b78567008602ec0f78e390c16079407e414d8b8e12aa08dcad5025e2e1a08bc0bb008602bc1b88e97223902ee08d80430f5e02ec2b689670ace08940f8801100a602bc0a684d9022d0536327865b0655046e0f8822508ae425402180bb18ce109c901856d12ce159c2b784d9195102ee0458f288087010c00881f10236010c0088cdb01f203dc14782af05660534575856d08ae089484a8d87084e08fc05d84771c7a1214175833f08e2203a0a6c11b00860134575856d029a197c3308e07083208a404783f90586077a0a6c2b3055e0a3c08d80430022013457580f901ee115c1129095038219740e3814d03910bae00182eb161a2c845748af3081e097404a8ce28393109c71e81c8838f15b432e9095041a381c11484271c7a0f347d384cd08a5) (ReplayFast.packedGroup 6 0x23a133c89d0b55042e2c3810a823301c42e284d5087e378c1fc410b853211f414c811900e2382c133810b023216dc17f42678532046431a80e9056e14c40bc8a1d0cd6314a0bcc071041a0f342cf83750dc62b4c7608a6a82330a6408c847d0b8a0a642db810b05b624ac2b2843307e904662db829904ce0b1c08c817884cf16dc13342ff853201c42e28d171e6a072c18f85f90c92191c03882dd11f238a447f42db9a2e191c8ca88a3092e22b20bcce190c924654447411985ae05e4309811884cf18f43ce91950c6d03a62c3829908fa03a20bac59f0b2e0da41d440e985320674074410b8c4a1552074c10b122e173414c807109aa45cc0ba860701d2343c1858efa834b19f438d41758532042c48b807109aa45cc16d853101d205d46878e6d048e0bfc3e281dd0376246a074c2990216245c03884d522e6173407486350a62099c08781a5117e24aa133c2990216135448b807101d239748b980c50a620c5c19082670ae6049408081770922315c7a343179cba01c426a9173018a17341928267062e15cc30486051b0a04920d2c0711cba08341808127034a167c3718375077629ac6958ad287771734038820d09aa049c1928317131a34ac4d443259df610fc1028b26834b301c07b8b9f182e2b7c540815f0fe101b6070806c82f30f0c7ff411989aa0f0c1928fe3022a046428b40e98532042c33484d500e206948b987db0b061a9c0bb8179024a0eec074466982160a6433486b30872214424c86c5a32a22aa334c299021618d4298866905b613546a185410d7f167c521410b8216037a33ec01920050826104878c8bcf076c06f4555995a1f4220ec2d5040e3ddc18f81c700de42346079035083913fe2db84fe8413082460742c78c4a155214cc58705320b8c2db84d1058d160e2e684cd1902182c30384808aab465444544ff8efe3ae40e7888c89971c946ad418b878607642aa8613031512061038e1d057639b417943458b9e07ec73b42fd840e0bf2174c34b11a10b9e323887085c7161c006810b8396470a006c05906ba00344a5405985ce0ba42dc8059075e042a02cc2e300b22474006835d01be1ffc642884f19ba25a202cc2e3001a0d743ff88b700b225a40c3907f01a239144b186470e0d0ba617385b91da60344006835d0b660ba4323907112c50ba676980d1099611642408c730b0609c440142e78b720d740068a770ffe1b9c4ac42e386ba037c006892285bf01a416f42c7a16e16ca006c00d10b9074606b828d0a6a40fa0bfc2e104be19f2006c00d0b7a0ebc2d980d11c7a16f41d78385069a21a2085c4ad0b65015e251850c801b161c006881f0c4a1f1c31c879d0e02015c8ca912d101a214c48e8aef1055015e006881f0c4a037c41c86390f3a1c443e3835d10963d7c163891d05c620aa006c5870b7a015c79a81cd03a20e142d9834d068a034408588270a6e191c324800d10d23914769886a82171f243df8e450a6e191c3e5405781be207406f87c30b7a465429b817f1012192441d891d1051003631286390f4e1c8c3d287770f4619fc3ce87010d8a469c0c38c99001a19cc17482e70d7e042c70b805707b633d42f3840f09fd0e161c285f10bde3ada0bfc5bd02fd160e1d785828c8306ac4768713107e1cdc33086408dcf035c2d9cf5b0bde17ec65145a58c36224a2d1c2dd0b45071e2968864838307040e3415982b238f22a6c5910ec5144626a85b28317062c288420b87fe082a0c7c08b031d059626b816483c302740f0441d8156479a1f0c8911fd90b1e2de87c710a60b1c40f40df86ba29dc42e891507c2242c2a685a505b216dc20e864910f23b147ee87450cfe037a20ec90b0a9a107441b45a590ba21a417588788a9b0f8448a85b70dce153441b86490b4a21e447285371106126c41386f910a11b9e485875f123a0a622a6c7d510d2413443c43e1922a242c2a683e10dce435c2db883710ba1924434834d202a036447446e787c2242c2a689150b6e20dc32482750faa460443443e192161534377875f0533209c3ea82c710d1037e2e386e70bce097c2e782490532015403583e118760ecc2d590c701be15a220ec5c71eee0c7c408806b083a0bcc15d86150ad2044c71b46efa1ae182c30386ee923b1f8c71e46ef8b8e20447bb831f0576479c20e454d8c3e15322fbced50b2d1076103855505a61bbc20e85f69237171c1038e1f1552175c40d454d8b8e153248bd195103124561ae887e92170d7453b890a921f161c409490b86ba242a29ec34d0a79242e40c919510fd241643c8903892e21a2480c81920aa21fa31bc6370efd11ce24c834708e511963198465214d00fe035803e91e71e4c3bf48af88b210d231bc647115d11ce239879d0c6e17bc84744738ea211ca478c1ef055923b615781ab0d690b9686f82e4907f06ac774883f02010bc615782f091d70c4c1524397872e0492163c625058d23a67ad904120ed239e2c8909491cb3fb446ec649106d235e29b88d288e711cc3bf48d59d663492468c4991f45231e2de85bf110d0c760b5831c9183022485148bf88660fe22abc5571ead07fe65c8cf703fd22f6554811e8f9f00ec3e748bb83f60ecc6de488d8c8e19244464889874e0eb42088888916315f40f542cf840e0b3a452d0b50ced227e12f90448ff322a449f80590ff11f8e3f18039063d))) (q (ReplayFast.packedGroup 6 0x111a2e9c9c3093d15ce198834e8a5736745ac450f866a101479c87a0849703cc5bb421185422f0a043c0870e4d060e1ed852a815734a46f9408b81862cda03ec35f094612d47da8bc4803f2f0400f8abd01562eec3eb8182803f2f04125808b00fa007c5bb8e991776143c52f87cb0bd22f1c3d08ec10d0608443928bb90bbe2f3c2d387b71789007e5e0850f14be2f2400f87cb238e1a343a786850d2217a45e384f900fa02241ed8db50ae63e143e1450f979201f43e585e9178e024404480a7015e2af45bb84f917820f6c2878127025e04ac57e8b590ebe0dec265cbc509460ff42658fb48a1f029c55e85e9178e2f041ed8bc9015e2ddc27c87cb012236d434a86970da61d3c21880831711060e0538a5f17861f2c0488025008a1a0c2f48bc7010f1cbc150407d8bd22f1c5e5807d09e62f22040c5e5179901f65e580811786021c55e807d16ee02bc0c187791789060e0578a5f016a2eec0c185e9178e10043e58091049610c43a486910d863562125c5e90f7e2f1a03ec5e9178e10043e58091049601f43a3424b830617a45e384010f96143c52f80b11776092c5dc85d30e9633c42d3913f1789174e3e585e9178e024421883d10b4e2f12287c5e9178e10043e580910a1e1d2c3e8450f8f961a1c3d04183979e1e345dd80b1016a060c2f48bc708021f2c04885d30a1e2f020c1ca5f16ee17a45e387cb00fa1a0c3d0408781022f0c5e58087178a029c52f85e9178e2f042b987490e7a1eda043c0a916ee05840558bbb0bd22f1c2008091010e1a1c0c185df0cc5021e0548b7702c202ac5dd85e9178e100404885df179e169c5dc81830ece33c4043476781522ddc0538a5f0f9600148e340878f9617a45e3840106b102063ed8bcb010e1f9c5e2808114be02c45dd82510496198e3318bce81031f9c5e280810bd22f1c20087cb01221fc4341868d0ece1d3c4ca47f18f961e823f3c5e9178e10043f387490e7a17a45e387b717811f9e3e585e9178e024421883cf1781021e04387db957a02ac5dd87d78bd22f1c2ef85e5179e2f342ad887a810f17a45e38bcb08021f2c0488b3702d6021a3a3c7470fa310c43dfc3db17811de652f801f0bd22f1c20087cb07a2352a043c779010e1d1c2518431079a0f443df47cb8bd22f1c5e487c787162f023e2cbbb0bbe2f3a3e1cafd0ebe2f123dfc50d17891e5e39287b68f1b17a42ef8bc68ebf049c0958b59018a3e7a361c2110cc7169c5dc45e9816602dc08043bd89ea2f2a18bcf5316b109de4e0866283430ebc8ca415582aa07ec8174195822a081c3af419384ea18f476f901b0bd21e9a066c2dd062e187406685210342437c0c9819509aa0b746a1862b0cd50336249827705ba13540ca861d1a86064c066866a832b135430e82dd1a8601c42e58507077a0652066c2dd09aa01c40aa861d0a421b0c06680cb1fed1b0e0c986d90fcd064e16e8193062f397436180c503430d7418b86d8832706840c990c919ca3d1a240c49309011d8e89286ff1926340c70a88bb1c35180e22780d70c051b2e0c387230d960c2444f90108ebf08a47f045e983961c8c2f447378b961c6e10383f68e2712448ad8f150c56118c2464707896a455a377d0bd00b9033e3098615019d0ace31182b320851b9e0958ad48dc7076c8bd89e88a8b19348318d16890314847de861d05aa062c1038e1f03b21514846892d1c6e120455482fd188243e20e8c7510e0207443bf45158a521452288c5111081183e30b860f11e11b660eb81d500351b161268f728d670f6c353c3770d261cac678832f0ad60d442a486d8801706c400591b88cd3123c2488461190519061d78f3483eb2efc5328be5159607d45f646378b6e2292318ce370c2a0762300cc39186a072c7674487890e1214638423d80763ab4725823d0a0517e611181da8a1f0f6c287856a8b073acc40d457387fa0f3c3da45658d5a1cbc20591ff1f1d15568858f208a33108c6bf45179786102c5e5451184c6204a27fc1870a01139668e824884ef005c03882770a21138e6a7824889b3027479e443fa3160d9446c4433882e158a1e2c26f07890fde290881a87eb1ffc06b8958878b396432043c18afa220410484268777035c43343699152035c3eb43638c92223a192c3f708810c861e28362862f0f0486442ff84f6387216dc94d069a2572163ced507ae07bc3724291a36e1362104c36b1daa1244230911b1f9218c20e3c173214d042e037829081e33f5c7cc406781d2171414c86350a62042c03382dd01e210e42cf85872406141c72e8de3064903c608c80f10786171417f807105ba13540cf90e31fae07740a981bb02ee04947838e1c80cf019c0bcc47d0531019e085806708720b6c0bc406782160a6431a853121c6019c7d781c7112a108c2ec89670b3e1e5a033c29901d2042c871819f0a32195403680670412161c163430b8a4e175c84842ff89aa24c2163c2c70c7213fc3ce42db90a212642c586c482f303a414c82db0c6a14c415b817914ee301a16dc29908fa03a408586350a620b6c21c859f0b0e43ba16dc10b0532171431a853105b60f0444a8c6b10a2167c575838e85b70a64074810b033e1464289865500da019c1358635056e161c31e879d0ea208240cf82f90c022fa487080d123e62b9441e42099e0e0822033c5c50786138c2728c6b00ce) (q (ReplayFast.packedGroup 6 0x157a02ec03900be13c40c091af1a8e1ed201ccbc900be017455e807f178200e45e3814316ee04f45ac815b09e2049c051818d0da21a1c8d78a5f0daa1d3c67886cd0716144c041821100fa143421883cf1789020e01c8bc700ba2af40a18b77027a2d640ad805f09e2049c051818d0d9e1aec2519175166d01f620183fd179e01f45e2407f978200e45e3805d157a050c5bb813d16b2056c02f84f1024e028c0c686d10d0e46bc52f86d50e9e1b341e68bc90a260c541c5843108062f3c03ecfab0b4e2efc6e88bb880732f0402e8abd02862ddc09e8b5902b6017c09384f10072297c012809b031a1b44343804507262f2201cc05d157a04f45ac8149024e017c00f803908260e8459b8445018613c44f783e707da2f142818bcb094a101c0b3403980ba2af40a4805f13de2f0c01c83ed0a06124201ccbc1065e2f2402e8abd02862ddc09e8b5902b6052401c812700be007c4f7807700fa08e411a8ea10a062e8c5dc8bcb006206cc8a28731011619c203ec20d09e2007c4f78bbb014206343688cf10db645145e5823d082a140c5d18445046200c41d28bb9179a06cc6d5405d9782017404980950496297a02ecbc9166e017c137802b024e01fc39a869500fa36d402e8bc3178e0f341ea8bc50a1a128c0418b5902c6079a041c413024e007c786813917962ddc2048697088901fe093805f09e231ec3698d9d045a2d6409c8b7680fb0cbc1bc802b09e2450c8a28359227e2f1c5e58083081a2f142848bcf16ee37dc10687ab0d862eea02fc14f06ea01f45e081df00be049c10983cd07ce2af4015829114be0e845e18b3700fe0174349868f0d6215946ce8317179501fe0a7807d06ea017c0938213079a077c1f38abd178200ac1488a5f07422f0c5e48b3700fe025478f8b770e6a04e463d852a85231e840498dda842701f42f481de80bf077c03e801f00be0f9c19d405f80fa077c5e0814f06ea2af41488a5f074a0e845e68bc301e62ddc04a82a1174614cc1978abd0056104400f8447079a0d44393872b0e5e1a4c734805f179e169c10942a18522297c00f814f00fa0e841d28bcd006a077c20889ef088e190c7ab909b078222047ea87710fd10a4655e8291018a2d640a783750f421a0c3568522852301f40ef8411029e0a447cc8375157a1e843428691003e2e8c22383cd1d823bac1068bbb1a92023a0efcbc5178201f40a78375003e2cdc150839f074a2f245e18a5f004a077c287913f157a1cd439c833b18f61a341e68d9d238e05ec5ac8b77094605bc07642a1978a2f040a78375179a2f241508039006a00f455e8a5f174614cc5a942a1966e2f145e0807d029e0dd415083a1178644fc39887350d2231ec6ce8b5905c6049c09c813d16ee2af401580951f010b8e0a7837500fa0e845e1913f0e6a31ec6ce8b59178203cc5bb815d241e03ac147800105c60f341ea8dfd15790b8e0a78375227e1cd43ad87310e522f04198817b06a2128c14c837b094205dc1de42a1966e2f145e0814f06ea0a4452f802503be012434186ad1b3a198a024c04914bd077e5e08025029e0dd4093864b157a050c09e8b7716b236cc8e341c38e5e1ab41ac800901d501f65e08bc9178e053c1ba807d17960a845bb8b37080213cc0e180a30eda1c643a686d50862077c11642a1978e01f45e58401179213cc59b82a102d62d641af84a309b603cc3b58a5f0d0e46ba150cbc7166e367463d8689235e09c60798a5e80fb09c45bb80f304e22ddc59b8bc714be46bc34186ad0e4a01f42954271966e2f1c5e484f90146053c1ba82a1030209c45ac80c502ee3f9c265811e84e32f1c0a7827114be2f2427c8375052236740c286b717861d741d1836b09421ef45e642a182ba2f1c5e4812717121b3c3488db5157a04f42598b5884e305f4020c0410201077e0938180830b06141504181803e0f341ed833b1579053e0a781810b3e109c5e6418181a20a440a78bc913e2077c13885bb030109c610685b5029e15cc2988bc11792297c1c990330b723b0455e8271046a1b645dd832d09b109c60a7849f020e30c20efcc73212e09c487388c4829f053c31a8bc91782007c75f866718c22f1c1c5857314be46bc34186890d5a1d6c25084f916ee2cdc0b98d9d035a04e45ac414f8c6a007c75f862b0ca2194c32a8667029e02ee05d8a5e829f2f2c5e48bc1003e27bc01283930e8e2ddc17184f3178e0c940ef80390286053a171cbc917962f0401283930e8e2ddc2508759166e2a0c35682e28e8f13d474291c68cc73fc45ac449f818e27bc28f900885230a4452f8663178e2f2459b87c708d62f0483891af0d061ab43a384f9093d1d1e8b491ae85230a442b9c01f0175127e5bb82e39b3a0d7c5ac429188b2134c33182e3093e2f0c6568375178e11ac00f833b157a0a445e045239b3a2cda148c2a100560f6c148449f995a0dd45e3846b003e0e8c52f8bc120e211f401291af0a1a0cec3428bc50be61ca42b942e386ea2f243318bc708d6007c5e680e3195a190c19d8abd074e0d9446c849f0eb61a243d08a5f01e641c46cf8b770cba13e429182e2893f27bc24e849f09e600342438bca85c737f428685f3128a0b8c4a14663995a11043318bc506ea2f04198846b1b3e0fac55e802b07aa0d3c393872d0e5e1a3489f87a117861a5e1d08a5e8cc732b42f4c01f0822) (ReplayFast.packedGroup 6 0xec5e58bc900562bf400f807507ce2f1c5e0838b09e611c424e802b15fa1d64022c6ad013500e601d8bcb002e2d640138abd17920ecc52f804500fa02745e38bbb07ce03143e78bc3070e01dc093803880ef00ac57e800d178211c42e99144807700ac07f8077004e2af45e083e7178e0f345e4802b15fa00ec0438bc2807701dc0138abd007601bc038802b15fa2f245e08471005e0f9c5e3838b1e9a0fa41e6808b002e2d64060833900f22e8c03d8da90fda1aac1d1872d179a14cc1aa407b978e01ec1d18d791e2a1f1203dc02b15fa2e8c5e48bc108e23d345e685470a6623ec0828775129d01e603b8027157a00ec03883e7178e007c67d8c6f01022eea01dc02b15fa2f240138abd00ee2f04238802f07ce2f1c1c58f4d079a005c5ac80c1003e00ec03981271b521aac39683550a62076c0158027157a01dc7a68bc1003e2bf400b8b5901820f341f38bc7007601cc0938bc91b5200bc1c584710d561cb41a7833306aa1a9435c84d707662e8c29a84a70212058c59b403b80562bf45e48471005e0e2c019803b14be2e8c8d786850e52432c1aa4077883600ac57e801716b203040138abd1792007c5e080bb00f201dc88a81270026297c6d483e307961a9403d84a31b6d02ee0158afd1782106c00b8b59004e2af45e4801f0176004c01983cb14be128c1c98849052a2dda05dc017004e2af400f807501062ddc0a3802b003e0a540a8408b979200ac57e80bb011611c45e040bb80562bf40178bc081170ae40158afd002e2d640458b77003e0a52043c0872279022e06081290d7a365200bc01f002e2f2c20d910c802f005c5e38027157a2f240158afd09e6022c061813b16ee0584051818d01761b42061c08b004e2af41d98017178e01f45e4802b15fa37f45e08f4d08e21f22045c027157a0ecc00b8bc700fa2f24279840100562bf40938dfd079a2f041c5808b08621d2c05dc6b10137451c59b408b802e2f1c5e48027157a049c1d9807d1bfa2f041c5802b15fa00bc1e6867b09e6100408180a3014a2eec1138cfb166e2ee45d181b3063a1154099407d94be027c0224017804e2af41d9801f13de0f9c00b8bcb00fa12c404581271bfa380452f8045013a026c5dd8b770b8e0c6411b85071635022e03e84b713de007c0138abd002e2f2c1f38bc9011604440b78dfd16ee297c2048bc080fb27bc00f8027157a005c5e583e708222f240158afd227614341e5813b17822f0c1968b7708e20de421d401787ce12d40bb87072276005c009852d0282049403b85c71c3e140c685402780fa009c02ec02b01fd009e5e4802b15fa2f042388027166e453c5ac805d1f05009e0138bc1083201540158afd13de2f1c06183db024e04b45ac816f166e010405d8bcb1e1a12d443684ee80830ce420c8c7f00823f9c541811e8083393c00a800f01961b82013cbc117862f240138b3700562bf406380410193318c5e5402797920dd40208425074a2f045e68b3717860cbc0158afd02fa007c4f880c7179605cc0138fcb18da152a013c471004e1cc439a87290eb60d3c24e83dd1935031e8a38c7d228901065e18bc900562bf45e380c3025a2d6459b80c701922f2c2798040819312d420d8c78818f00ac57e801f09e2010414a8bca80830ffc0b58040818b2f240158afd07ce143472291c1073e0e845e08bcd03d6297c238809d17761f3c5d1853310c501165e48bc500562bf452f8021018a2f1c1cc84f3008a1a243ad8e73178103165e48a5f003e10440628447082200ac57e8021003e0f341f38abd17820e4c148812f025a2ddc7fd8b58818b297c2788bc900562bf40108bc1072611c48e540c3978e2f04061838b1791030e5e38bc100562bf45e480099b6a1a4c354809908e236a40048182817700ac57e801f02d63e443578ffb0d223e145bb408b803e3392041c17d00fb00ac07e405f9b5201766d886a48093028434e4041817e2fba01cc02b15fa03045e09145213a36a2015cb37178200e40628b59008200ac52f80251b660122015c02b178600e402e807d07462f3402f8041018a2d645e484f11b3a1adc3ae84a103d629da03ec02b1786017c0798513018e005c007801513de1b8482d405d807201040158bc307422142020c0c9018e005c0158bc317822f244f7837507160e4403e403997822f2400f803906ea0e4c05d40398072017c02e804114be00d47b1405d80ba2d645e4805f09e2367435b8c7b0eba1a2424e846b04e200e43d0920d157901765e080831796022c0798a5f01862f1c200805c818700ac5e1801f08263fea045c08300562f0c02f801f0a26040401a915e810700ac5e1801f083e443203fc025238d00ae02f8e59166e00ac00f803900fe2af483e85cd06ae2f0402f89ef09221384274806901da140c5ac8185178d01fe1ab803900be13c403f8bc7166e124427084e90a120dec5bb808b16b100ae59b8083178a101400f803906762af45e083d500560cbc5e4837900be13c46e2817b0e621cd4251872918f61d6c1a88d9d09422d6414c80c506f61ea40914083803e00e419d8abd00fe2f1c1ab805f09e22cdc04185170a122ddc045919b16b1022e25986ea810700e45e48bc106f2017c2788dc50e6a31ec3ad8d9d09422d6400680c51f3101fe5e48bc106f200e402f84f107fe060404c925f086101f65e38bcd0826)))) (q (q (ReplayFast.packedGroup 6 0x107c20a8bfb0012301202fc053006a2c2c5fb812700c62d8c0608c0700be2d02031c12700a600d45858bf71b022ebc00e8aeb15aa091c5fd8009180a088c2088c0b18020f5412586931f0a018c7758b87041a2f740ce8268849733c48a28c0680132fdc029803516162bac56a83770012301a123c3fb17ee2b5420c84131802301441083311b6a1a3c39283b68447105488641f581a20202010c021072d043e2b481d8818701940358071032a043c08982070186047440541b38b1606ca0efcc370f120a5a0bcc1f502f2077c46d886f11a5077e2de81a503e22554455858703be14dc67f825f23f21e4a0f8c5bd069a07c20fac06710b907c62c38384834b068407480670b0e16fc6a2887903be21720c1c635006503ce0888e3d034a03cc068818308fa08e472c878101ca03d483881f1053224dc0fa8e950be6126c4a141a584720adc0d241f1913225cc471894d0b7a425a0d2c1a51c7a060c23e811104723964072907103e207d41118247088217ca123c7f31222061c4a24223a0e2039423e800d03f304740ee41f58a1a0df42488c8300a507c649b8299125e1fbc0c3890c834b11f40888239034a24dc14c893c834b044472c844117062e041c58b84830738f423e833b01120d846fe811108b2396483890a70c5e21442cd838e826334dc1244111a0e232b4088811d803204c2088ce3d00d2367c088811d0ca619748388e59047222bc1b28183034a07c41ae83f7044607d407a8857064d069672c8cad06ca38f422c8111023a428444482b50bed04468388cad08b204440988434822338f408e81a5048e072c6cf86531956034422c8e5920e211f4656823900d20d9485088890afa044407983a5091e184431082cf05f2092c464855910ed044672c8cad06ca38f408e90a1111215f40c181a5048e072c6cf86531956037406884590dae08e4034861f07520fac4608eab19f208cc17b85a722ca200c27d81f90c42092c4648110849715e431c42479b3e194c6558e3d01ba197422c8e590dae11f4656823900d2187c1ae87e310e6047410288af050a430c1b290a10b2e22220d2ce3d01ba367c32e84590dae11f4656823900d203dc76a811d034a0d743f18873040a22bc142885f0b4a165a0d2ce3d01ba116411c861f056e18ac19e81a48263171c29782050261091600d908d232d01d603a801a847308e413e827f047a091400d83392315091611e823904fa09fc2e3861500360d041b6836f0ac508f60728e3c826316b409885b0847338f408e8f00846f23543dc41678c660dac0b3423586ce454c815848e84631acc6f941bb836e0aaa03ac1bb037222f4644407380e601d40348d8e805700ac2ec41f58b960b6439b83f71d260cac4178322822304440fa422188be117436c835c843f344c48342138c9a31d438491d28423344448341e785ba13da0efc42d215217bc74441cd8bea070e1d786388367126436e41898a42426a042c65109ca02120c2c6470c0501260af80488043003c010407d85ba01f20c1c45d064101fe1c9807e80ef02dc03b418188c620c20b5c57f057d059e2a688e682cb0abc6034163842e0864840415b8906194c3c24155a17644e205dc27b017606220a7c28d03961b2a0a4c02308a61b120a3c5bb1135022e38782fe81071d443b0808280b316f40458058825f051c2df81cf04c60884381828d025e42b20a3c1cf0b7e3f620a1d0d30cba0a220a0c0bb06b904ee1a483848127024c73e828a82730f3402c4133899a1a02094c2f101d1049606b81e482472d8c3738b8682232fa45f2838714c904262e0867681ff04143b140ed8e1e4162065c805039e208a064c0d913cd03162758e268187175c89a40bb8a4207640ea81d705060f2400d409b855e0f12045c1cb0c81021e21e8ca68107113c2b7408189aa0b740388155048d01f60358244806701ec43f8033238600ba03dd0b110fd01e67a683f480bb09ac5d5403b899a133c0064033805e0ebc15b890f04d6161c2888a050b0e0ebc41185bb0c9a1c24480402f902e09ac1b981db22f62ea415b89df112e193410f87df10861c8c37a870903f620d462a8f8b04420a3413d82e1025e0b2416b87d2805b059414e8c108057108420b83a680430054224401f82ee033c00d401780ba2f2400f8bc7002e2f140158afd178200bc198838b079e11c41a787970e4d007e59b8bc9178200841d0801f1b022e8c01d802b15fa02fc00b8bc5066200bc0418b77006619c4357802c8067005c5e2833107aa00ac57e8471005e00cc0e68352806700ac57e808316ee1c9c356802da28e0322010cbc3002e2f1419a8405006601ec00b8bc517862cdc0198079227e0dd419a8405004200ac57e80bf003e476c6ce91b3051e2d645df8d81174600b41db873f0ce606cc6878bb880f3005c5e28335080a3e743984021966e2f0c00b8bc500562bf452f80211dee01e489f407b9f3a1aba019c02b15fa2cdc00b8bc5178610141e68bc107aa2af40198a5f1dee00bc6e280798e6a1ce463d868d067e3e42019c02b15fa02fc00b8bc5080a020c5bb80331bfa1ccc0938b591792058c1bc8da903861a9203bc509088501161ea8dc280772bac55e403988323fea013c37707fe3e3c35b87391b89005e5e08027024e005c5ac803b179600ac57e80c1179236a402286a4804f009c55e80390066) (q (ReplayFast.packedGroup 6 0x4b6090812d0759057e33a81da825b186c30e85970d3e04868e488510236263c05180948237187430d842680e328540e580070c3a186c0ed8a03130a00940388a1d0b3e165c1cf83750a92285c89b86830e5e3f2a084c40d1c05037e1268cc1226d01c64bb80071406083430e861b0c3e34ec34285dd0bc21a4450f80df02120ebc43e8867069a08bc42d8d590fa601c44d14109800e280c2f0861b0c3a109c4bb861f021210e408d82db10f9046e30e8a7682131874305865b0c361f7c084817905fa20ca084ce491049037e003865b0c9e19e2051c39d072628aa04aca29072a290a030c02500462782017c9c913ae28e44fc8a21146226fc14980a304b20ffc9094029917e037a003c061005e00a400386050c160aa418691a280c300bc00380610ac2046a046c31b062638e2030c02f00520abc003861d0c36182450e8ed5084d016e30e86070c3615f47788426805f00a401780e902f500be30d88848053001c6f18d870c123b5430d861d10a2167c2138a3b1eba263a003c61d0c36165c30e861b110200bc50e831b13b20c34511815f0c3601844ba86070cae0264106805b011a176440d856314923acc003817513f626ac4f485510052025451983390ba2097404686df0d460f3438c83cb094613b43d88a4680b700bc0308099041a287418d89d9061a288c0af86590c0e182c32d8657224e0fec40d8e1d078e3acc003817513f626ac09689e904b200a404a81210d362744348812b00b5026630e861b0dc500be30d861d1102480c68f8061005e181c30586571aae160c70f82fb0f7101860b791a902121e8c33f879d0c0e195c40d81c3000e26ac75989fb12f6097c2db90190bda073404c840304b614a40e8875300c21a3c39d85d4839b187c4ad41c382de18744b8416f82de05ee30e887e82eb18742fc416f8b0225ec31186070c3e195c40d825f0cb205bc821879d058616dc7448941084a14a41fc8227115505be2c0816f069a28aa0b7c58102de1e74084416f8b02195c30386231036097c32c816f044e16dc744842507f221720b7c77b0c3a01ec74841679476263c7ae885082c30454438406b80ca01ac17f827b0e1e38dc15d81130ad105561608cfe817316e405c4097812e085c1324153850209b20a3c17907c104e60e582108137126404d410b8b6e042a096c1531cbe055a091c44b09f9042e68a803e821300fc42340d585aa1d947fd81ad0aaa0bd416540c7910a126c3e640b1814a10043504091a2022364292853e809b00fc3ce82e70efd00fe01f8e59007e08e41d7804d00ee22cc1ae85bb03960112026c0b1007e08e41d7863d0936013437c8090809b02c401f8239038617bc656835d02ce24a40e5804d113502c601f823908b2187c1d7863d0386188c31088b912d6069424d897112760d7471e8c71087d026e24d8954807f026c0e186230bea17bc2f883af0c7a031c38e895b093224ec058897101aa013c08581d7007e0032058c5b7016103561ae861d03aa11241b287af0db1031e1d7863d018e21a424c8850818f0dac06384632225031e063809b02120dac0e186210956454c091801b03de0352091c04f007e042c006411b8c12444a084c1cb075e470c43f809b0b961d0a063c3af120a18f204dc1c30c460ebc31e809b12b622e477e89710183017c1ae409b81360ebc31e8635018216d443a8499028e1d0c01940c1875e026c02281cb0c6a0d7401940b18ace3ada04dc2af01360ebc31e81c30c46188431a90e50e3a0dac1048ed502ce12448a9846108c6446c3728fc703de105400d804f02e902be2318339222501360268108812324dc0d2889a80ef25a40d288b280c718d44ab81a5114d017e0e585bb00a70ebc022404d991a1e7c0e68286808b15142f785fb1a01010e30e82e48083179450c40359a8a206200bc42d0b7617ac3ca835d0b9e1bcc0e58154802711841b384eb091100260fe8c34800b16ec0c390ac80032bac56a80090112024405980b1015e30145ee8035009a005c0098b871682057460384f915aa2874000812702460dec02084a318020ff41e880050d9e1a6c1308f60800b1cf434883b5000a249a000c15d1bee08b40008d20802f002402680af170e02c45758ad51616005c6dd86930d623e4c5a0403597f600240598c05180e0dfc428401797ba2b54009c20d042e3bb46988bae8013014c01a8bf716160024605801317f6301c0638b40802700246058053006a00740078d8115d6004c5fb8b0b180e11c456a8a1d002e2d048a386af0e7a32f47c18b6302de047c02084a318020f5419884070769005e5fb8b0b180e11c456a8b870236058427a8dc31bee01141e6882102720834600850d0826191472287f88027014c01a805f002d00260298035001e2bac00980630012005e81380fc80272c2c5fb8ad5024e046c096817316c6301c08f8fe7094630041ea801317f60de40bd401382e6095a004c053006a2c2c5fb8d81175e0074009801100122fec82d88af1682301c84a8043017e11c46d487f7002e1fb435281b1068619b2004c053006a2c2c5fb801d001e00445758ad5065e00246028077170e02540608b6302ee047c7f384a3180210141ea86ef076903065758ad500a600445fb8035161600246028077170e018c6c080c1180e11c41bc86451efe04e43f7407780ee301c386917c80c7) (ReplayFast.packedGroup 6 0x12c1ba89390b3e28ea011c00723ba011c4288657000e196c30e81db0cea06bc2a4804b0d06335c8dc8022808f187430d83750b3e1f9201ec01d0cae001c32d861d0062076c33a81af005615240128029131626042f285df00c246e2011c54913e646bc341872f0ad60dac4fa401d804634cc01481b91c1200f400e861d03b6083401580250c36011c02d898b12fa261c2f285df1be60f6c4c789910d4e156c4c4405b8cae19641fc85490c3a186c30f805b13ee269c51389bd08a20dd406f8093051e049c1dd829907e9016e2a485e50bbe016c51589f3145a082c2ad8a2480b715248d786830d0a1cbc348856b1be626ac4d6855b1349011e0038a0d1306267c50480ab235d008e0158025000e00c4011805b1421008e003803113ba00944f681b11306008c01491dd141a186c01585490c3a167c1ba8ded0d06335c0f491bd0ab63a045054031804a00ac2a480290062011c4c589810bca177c8dd8061931e2644374855b0e7226242b58986808f00ac30d80250062152401480070c3a477402389f70bca177c4fd89fd0b3e156c1ba89f51bda1a0c397856b13e5011e015861b0062008c2a480290c3a46ec66b8683226e0dd449c859f147646bc51540318a920094014897f13b6279410585e50bbe278c4f4855b13d500ae0128029000e187430d861f0b2e22044c78a1112f628ec4fd91dd049a177c2f18a4902ce0dd401585a7146e00c44f481491bda0a3c34592030dfa0c04132820d0132179c2a08146806318740ed8d33041a26ac3d08d29022d00ae30d861d1102165c51d8007142209348ee8a01005606d401881cb008e25d443e8e910f061c24030828f249501860038a1124060c0468886ec808f186c30e8597110228040158cff03fd00c601580071422187432d861b0cae27a412081d322f60524019828f01d1009601480070c3a196c30d865703c600942cb88811d66284451d802b006227a4120917b102a204c2ef82b28063001c30e865b0cae06dc0af402b8c3a08340ed8007142227a41078a00804b0094023802b005215842b68a3b0bbe2922012c047005600a4012898f0aba26442ef898a804b011c0158029004a28bc519855d0bbe28d2012c02b005200942ae86290061009602385490052187430386050c3615c42cf837500c201c451680250ad61ce4346913680e3177c0234061800e477451e8109144d011e01585490052001c32d8657142228344c185610aba027c5058a130706011c03082411406137450389c704ba05a421b8a0880c3001c014802b142215845058a0d008e02744ee4047800e187430d92170376076c504801d133e0834118402b800e00ac4c18029141a0e6c428857d0bb6284c2b683aa805715f4014802b0bba179451e856d145e0e24018c3ab10a100ae01485e5131500a601880290afa0eb41b5802a8063046c014402ba35200a630286090052104c0ba402980c201c430e861b0052290c4f3839f0242165a014c16f00c200ac0388097008e00c4014809506ea03ac341872f19ae02b41ba80070256282c4f68a09065e028a095c375237604b47e589f2805301c4030802b02de025c023803106ea00a40df8cdb012a03ac341872f142e3f2c50a40eb800e471c89b89d4812b02dc74d402986ea001c32d8657048203ac341809506ea471c00386590c3a186c32b913713aa05c46a7917b005200ca075c0070cb6195c120872f013a02b61ba89e31f96278204ec61d00f5011e04b816f00c20dd40158071000e0e7c50889e90062027402386830d0a1ab466b8691237627ec05681e1140102b64f480071422196c32b81bf01d602dc05689d9049226ac7318ccf02562742075d1e5139636744e8409780c20dd4038817b006205bc1cf89e9000e284404e80470d161bf42a4802b0cb2196c327865701b209dc0758007142202740e189fb049a052414792030602099404b820d230e26aa0e1c1f70fc20a7c080417b80c20eb42a491d082eb1054244416f8c3618744c785970d3e018630e861b0b3e01844c7412d800e282c8dd89f4812b001c89b89dc8057025434f802a82430dd42a48007148626345078a31004602745148047065e1a0c3978cd706b61034522855d13f2028e0d88f18812b025430e861b0d7e21447b2885107260e1c51240958056025430e861b239d02564c78a4306d6028c428407f81b209da015c07f23a2263c015843900c321440518a4280570184038864f00fe47445238a2302da263c4f48023000e2844127809d0cb2290c0908a33082619bc051802b012904861c3840b1a9901fe03880070cb6195c03f82490f1e03aa04ac007131e28444f48a23148e292404e8023049e05b42078d4c80ff01c430e861b0b2e187403d89e880c3384400391d11422263c038809d144628ac018861d0cb6193c30d89d9064e018434586fd0dee08340194061808e01fc04a403180c2261c018897e81d7181c32b84330b5501c6038861d0c362204038812106d615f41d640bd8a9e25d2038c12106ea01c400386590cb6193c32b812d073e46d44c78a11004a05bc13b91370d061a1434586910dfa001c508861d231a27ec126809d017a0c046f38264817b1ab40038a11139618748c689fb01ea27643cc828f013a3e24511815d0c3e03ac6ce80bd13a23e6409e8e65024e26ac1008a0082df0484096839f2411))) (q (q (ReplayFast.packedGroup 6 0x72c10c894b010222da014c19b075e05f409184d70052118487884c91c7e00e425d40b19232255406c8959075e048c01f87a50eee14043d387230f3a0a3c1838309049e05b4058832905de19240c98753128103664ac81a51155018601f879f033e11f40be865f0cc20b5c034814500c206941b1867701be22cc01f87a50eee036206fc1a51665018601f879f109e19dc4ac8061007e1e943bb896901b3140421283f91095034e4ac849712d1033e1a3885081970d9c24840c98192087484040c98436404436386c9191a1c841468163061101f60898207021e07642d7807d0a4e355a061c1150992081c0ca82d30286063c17940bf85aa349205ec21507522142010cd111a26072c0fa400380060082059c0030a8502b600181e68157000c24340a7800613da051c0030301027e0018224813b000c8054099800645da04bc0031e81025600190ec8127000c84f408b80063bfa041c003190101fe00181c480f3000c30c402f9ee2425c065402d8c6a0abc0278051005a01e4248807f00660d742e18d31119a363420d802f1fce03b203fc5c705fe081c0458dc910c101e601f879d0e0201e441b8d110396245203cc03f0f3a01d646e8d5e805b0abc07c80f71c7a0144027863507460e840f5802d0a26107c019808b03d62374085887e805b07ac1d7802d03b601d483a84972196218a03acbb115f62dd45db847109f22552016c02d05fe0d9c387402d800607ac01f879d0e020ebc319836500d601c47a38be7003e13ec242802d043e47544aa401f800600548768465003e31a2038c003023a07e400d800d21da033c086846480d718cc1b391031505018624b887880b701a4025c70f0d81011e2638870800f016c025804710a2018400380d1008e016c428807110a2162c129400782f20a640cf84cf0b1601ac72e8151020601c431286390f3a1c443a89133000e01e41748871032a23da003c6250b1616dc47e80071e6901c646985b7069606ca035c58b00d61da403384990b16231c2398071202501ae0338b0500d601d203cc58b0fe901d62c586250c721e7429488a080e314a4443406b8b1604ea030c047053201848838851008e012c48c849900d6162c033857b122501ae31288c280c32144023858b009621c402d891909320ba43aa87a51d1a230a02dc0470532038c0238ed302f1011e023800b8016237a023c47d00962144023800b0fba200446740479246060c2e382dd00b632140238c3d0f3a1e9c38087110e4612f418281cb04be09040fd82bd1211016e02d8499119e18942c6800719fd016e61e879d12b21d440ca88710d32020c4a5404b81d221fa023c49912b101060c58140807b1614428403180d60c7a003c1cb1eee05fc003402f84f61c3c86a9130805710ac42840298b6e0132013c5310305009616a8074804722c40aa401d800604ca005ca77051e33fc0e5800d04a6034414c8078800f081c2e382d5059a107418f80c30019000e005801d0c0a18241f9801d004603dc001800b0c3a181c30d800721222202011c0290017187430d91c9084e009400e80f7000f001c32c865b0c9e195c03f40078c3a186c003800b084e290a005d1c9000f000c5228007141e007400583a50bbe28e2005c003148a001c50785dd1485000e3048605091a007401186570cb6002c30e81db006e382407b80070262029c07c8457000618143058dc9055a00f2005c02b01b200c4005802b01a2000c011801d000e187432d861b0cae279c52183a5074628e45188a2922f6092405380f913ae27240ae80bf004e28fc6e4802f0aba1c5a018c00b00460074003861d0cb6186c32b857d008e012c4f3803122f609044b384dd01f20abc02088428097036401540478056000c00e83a101b2001c50785e5147100c64fc8a430c0e181430d8a310aee02f2015c003003a181430483f30016008c00e86590c3a196c327861b0cae03dc4d7827710fa14cc4dc4003803a001c32d865700561fec001402b93a60072001c01d15d6007401180f70056002c32c865b02ae00c400180c90016187430d917a8007001c4d789b5042e000a018c8510c3a186c30f88b511520da41a589b88057008c07c801c8017008c00e80f9006200ac068800b007a008c157801d00a2108c30f8dc9011e05dc8c2857501b201060038a21141e0c0c4eb403d803a0144003865b0c9e186c020400b8c3a2144273802b01b20074003861d0c36283c4bc8a430b362bac4e985490aba26a44f3800b13f100ae011801d0cb2187432d864f0c36195c015885101ee16342cf82768057008c0158031003a001c32d864f0c36014401e83af0083372419381ec807b008c015801d0cb2181432d864f0cae18241f9827680631814304848c805703dc00e4023804600a68e28a1d0c3a186c34f8880804700a400e802b143a00c450c803d142e008c50d403d943221441bb8a14806302cc069402b90a228541c88a1a805300a450c802b10a200c41c68a1480634764015c01d005628741d1899a8057001c5018041005300948d68c42804b187430d859f0c3618740e44023803a0e8c50a838b10a100760128029000e187430d802b0a920074011898313fe27b48ee8ced19ae1a0c02583751272167c50840238c3600740158549004a00a4003861d0cb6195c01881db0cea06bc01e91dd004627dc8dc8cd70d06) (ReplayFast.packedGroup 6 0x46008801304f6001c2db803f0f3a1d843bd83af0b8e04a471b80310186040c03e81cb10e20ecc2fe8538802716dc01f88f30f3900460058058801f08e4003400b80ce00fc3ce800b039601d400385cd040e04a405f400b80ce00fc3ce83af061e357a003c02701d216dc003803f0f3a0bc45778806800f009c0d080e8800716f429e4001801e002c4288003000e0ebc14786350066167c575820d01e6000404d80f708ed003e00580070882214431a859f071d002e00180070c6618d401980f3001603ec00780e100220b141b58ed507ae2f9c248907308c207bc8744011800618d40198007075e03cc00580fb001e038406d8011024e03443358069041a0dd42cb8013002a029c0a590d880270384319827b0026028c09e8244802b00fc3ce8701075e087c24b85b31a2623d2009c0690c6609ec36082f50146006c1d683b1040635dc11f40118c6a00cc33e8b27037a2f9c045811c801f03c4006400b8c6a000c1d7803301e6002c1068007051e03dc01680110b2e003c5cf8b1d169a37f47068ade8023013c31982c51daa1184038400f824e18d400183af006603cc005802d01ee0a3c2cb8b9f163a2d348ed86b10da2003c60b80491b0e2f8a007c63500060ebc01980f30016165c027805101ee001c319829b0146003c1d3806b00e1003e62b91410921002e14780fd0d6a040409380e11b0e0b1c2cb8b41170e301c5ee815d01de028435886d1171206340248c0509ea2fac8a08c0a800f18d4019863300060e0425c8255000e16542749167092231a41b5804d0b6a158a003ce5900d2000c1c084b90c66003c0058651000e004413d80a3011e019490f80e1222e080c09880bf1bc649547e180ab01790046001863309723964003838114d1001e003800c801f00ec26780079fae19f408f8f9901f6115c01b80971f2a091417d40038c6a000c0d580070a161414019800b80d2029a003c003033206a42488c69000e171c1218419011d001e00181ab0305000e00a8013001618cc1d78007001e000c82f82f1062207bc3b281ad010200443344003801e0054009800b0c66007c0d381970032000c82e910922aa146474d40038626065c00a801300160ebc151802102ca2cfc5ed85570ac21574045849117f2000c6048c5b16c209442068c03014a332a010c1ef0c66026c0408851234a0dc420a8235009e0ea200cc3af212632bc152911d0956006420f8080803f003c00a8013001618cc1d790dd054e0a9488d827d1daa214404d8019895600461688c06801f0054009800b000e18d407c80f5055e006401986330eca0b7c01f87a50eee1e74380817d001e2a0c26b81731d32353c040833709fa04e2007c633001e185c0e39154801f4374319801f001e45340088871075e468c01081ad02e612441b582d110a2026c58e8b6f045604143ea4021816e19a41b582d1071e214200fc633058a2f9c00f91a303de006a00cc00b055e060c005827b000e0abc00c80d4802b002c003802900721d9400a805b003302a405a8232802b00540f98039000e43740058765005201a4009803f0f4a1ddc3ce870102fa3e5471884d702e63a646a78337039608440108ee0802b001c01c80290016004400a801904fa012c0de81b701161ee401290dc8097002c13e800700721d940148069001a173411b81711d3a138a01cc0290016001c15781a70072004413e90e7011a3acc6c18073029900e600582af0052001c01c82b1055e01a400685cd00de07cc47582488073002c157803904fe43fa01cc19700160bc431980070036118c0ee800d077e429a014c0130016001c01484d71fd621c4499803f0f3a1d440d280770fb222ac06b84c08053004c005803f0f4a1ddc3ce877b02fa00a403b84fd0042018c8658e90805300fc3d2877710f2218c010c49709f9004e0058633000e08e428e845902e6429c22d8cad0019002e00382990015001e010819d0026067c0bc847d033606440be80290c2a183429388e10072321402580071232247c31d84d71505012e0cf8191214d00e60ce8013033e064486290a68053409c0ce86350026067c0bc847d033606440be8923000e321415d80328043067431a8013033e11f40cd8191006605f40bc86170052248c003c00702f20c1c38f879f187a1ff401081a280530b8470e8c84804315f41858740802706740cf847d033606440be803f0f3a01840108029092e004c3c98d5f12b1004e23e89190136214401c81a5002602040254013807e1e9c391879d0ec218cc8f080cb0026113426b88710952040c05888aa807311f44ac4021807e1e743a8847d033e25548138021018a034c438836710a2126401c402181b2067c23e8955007e1e74388870100410366813819f007e1e741b880d3120e2bbc2da918f2349034e813819f08fa25540ce817d018a21c422780d309ae124201cd00f0071034e01f87a70e461e743b084a90206248403b80b19c423c8a040c09b10a23b541b583d28043241c10f864904ea0204069847108da037c3a9876f00422162040c19f120e11f44aa803f0f3a1c4438083af0072069442688b30042251a01cc19f12d200a60be819f08fa0674058803f0f4e1c8c3d287770f3a1d4438887010f3e0ebc147850102461004014892308ea0c2418380d1014a093c0b686a31afa1c6438a84df05de464c7d18d1107b2)) (q (ReplayFast.packedGroup 6 0x211419e85cb00162174240800f106d001600680150c56000c06b812708d6211400388791032006c01a826b000a21fc4db85c30a42010a001c015001a1f5400488450032000c32a806905ae206462a84af21e9000e00487d5003200440018493019a20dc05c885c800721fc2db86770efa000c0e58f7108de01340094003802a00242db80a7000e21e408c885d085a0d341f281e500aa000a008c8190b7619dc646801710fe01ec008804b209d005e00a800d108a001c43c85bb0efe1e2c32686f5067a170c2908017008a180442e83450bd5006600680150c56191c46e802305ae058401b803f0062054c04e822907720d7400a81db00f600d413589de802721fc2db8e2f20d6034442e85a3002300540ed807b006a0172004c01100121f52008c015001a194c00890af1106035c330865d000e21e44228e5510fe14ec2db80272162072c42e86cb1d9a011a008c01501ae198432e800710f22114020800b10ba011c3238ae500221d5c40c8709029d002e02080cf002611e464e84fe8013001c43c84d50052217400485b90091002600684d510ba00a432990af1caa220c027887e800f002c43f800910ba0064323802511ba001c0164019801a002442e800b10fe16f4332802d099e02b403d8019003e084a00cc00d0016199443f800910ba00b426780ad00f6164c31b88828017003419e8001001a0054004885d019e19943c38883007a00ac2dc884500320ecc1ef87450f2230e440c800b0f65006600685210b8619943c38e3504ce1c4a004c015001a006433285c500121e1c0108425110600f43168827108a0d740e590530e0a19fc61c881907e200743f587d5106e003c4344021899a23bc1f78aeb1c9e02f2004c015001a21fc31688270032171442280210b6e00bc40c8f370012220a017c00d0c5a209c1398665171600743ea88dd2302000200cc5c5001a006419e887e803300342668593110632b443484392156146c316819f104e0fbc3ea8019007100b63ea8001004f16f41a6812480370054422853103b62064858803504d6277c0974001800221a200ac2b50019003e00780ff008d003e2908fbd224a03fc37f80391a0616c40fd82051c36040c018803b005a006a003c0230066058401f4001801a38f472c8459001e168422c862b091a0ad40038001001e0dbc46c837101ca134c04c807f225201a40448d1f00e60cda007c015000e18ac2cc800e8003367c06880070002009c2688647109600ba007c00f0c7d00563158cad08b2123c6cf802700ae0562007c6531b3d001e00387870b1e1944048815a800f367c0e0862b08b2000471e848d091e041c09f801520b6393c23d86311965000611e8e3d01ba003c000810708b218cc00382390ee6367c057865d013d003e0008e3d231603741b287728003367c32984af047200046cf84d10472003c0138647095a3dc2024c0cf0091013e1a6816a809b3dc4025c471042500de30986150aa600ea018c031006e00ea024c04120cd0116217885080831254428403f897621c201dc4bf10e100e61e18870806f0f24438403389c221c2018c46710e100b62348870805313244384027898a21c2012c4c310e1008e23088708013073c28a85cf233e07ec61a80090bfe1bc2010c58910a1007e1a488508033189c0c240158166416a009c42910a100460c380c8800300048bd400f800204da006c0011109001e13d8078800703440424001800e000440c80c10005000600180010b9600340f585910e350036000800d00060d740e584930c6a2144063823900210006000800f10fd004600687d5209a21a2007c011001e004c00a8019075e0bb40e587cc803318f413c879c802b00343e0904d1059004e00888b106ba072c256907a8023003424d885100220d7445881cb008a32b408887ba8023240c006400f801a11f4481800f019a2374458863d1fda1e7438085bb06ba04d4403400f86ba072c006847d001e125c416847f10a5003e1ae81cb001e0ebc3d685b91e86207a007c63d0f3a1c046888836801b00340018007007e1e74380800f0476241a007c007001e08e465684b90f760132007c00f000e00fc3ce870100060b04146400f801e039c3ea400d802232b4008800f001a072c0018007007e1e74380879f050e0a342fd80d11c8221547e28e45044221c43dd8eba8023003c3ea8003001e001c009800d01760042009c00309020d74008c007007e1e7438081cb00be0a3406b880e801f000443f800f019a001c01f879f002221c437d885c802321e425c8006801f003c1ae87bb0396014c003400f90f2003c21c8c15211217241ae8d3107ed003e0038879001e09ec16b85c90022147c5a880950126067c03683810036183c043870e802318d42ce8188801f2374003803f0f3e19dc2dd8818800f001c001400b85ce010446e40078046209a001c87f0003000423e8299001e00062c38003000203a400589130b6e000c0008299000e171c16e800b041a232c31286390f3a1e6c3d3877b0e221c2c391801111ee077c2d48fda8023232c31280c3091621c2001c0010532001c2de8003018621c432381f10b0e235a001c1f1106e161c00086490b7a235a000c0010026004401f879d075e002c09488f70252001c2e3877b05d6000c48381cb0076020a000c00b0a620002009c64902150046008800b1281) (ReplayFast.packedGroup 1 0x8015108a001c43c80090006035c002800b10fe16dc013902320f2217441b90110b9a01541fc80151bc608ca005c015001a0014001800710f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25765 : (runProg 6 (evenMask 217) (s25765,get4 s25765 0) p25765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h84 h87 h90 h98 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5050 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1049 u5 5) u53 53),Z6486,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨(R u7 Z1986 7),(R Z7757 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z5185 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R Z6879 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2187 u98 98),Z3341⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),Z5564,(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨Z1606,Z7113,Z1606,Z1606⟩,(R (R Z2480 u46 46) u64 64),Z3564⟩,⟨⟨Z762,Z5978,Z762,Z762⟩,⟨Z1824,(R (R Z7445 u28 28) u98 98),Z1824,Z1824⟩,Z2668,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5094 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),(R Z6586 u108 108),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),(R Z7809 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018⟩,⟨⟨(R u7 Z342 7),(R (R Z5267 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,Z6899,Z1376,Z1376⟩,(R (R Z2267 u12 12) u43 43),Z3388⟩,⟨⟨(R Z649 u69 69),(R (R Z5637 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1653,Z7172,Z1653,Z1653⟩,(R u121 (R u117 Z2538 117) 121),Z3618⟩,⟨⟨Z798,Z6059,Z798,Z798⟩,⟨Z1851,Z7486,Z1851,Z1851⟩,(R u117 Z2746 117),Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z5121 u20 20) u84 84),Z141,Z141⟩,⟨Z1124,(R Z6691 u108 108),Z1124,Z1124⟩,(R Z2077 u120 120),(R Z3120 u108 108)⟩,⟨⟨(R u1 Z392 1),(R (R Z5430 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R Z6978 u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2347 u125 125),Z3449⟩,⟨⟨Z686,(R (R Z5716 u63 63) u127 127),Z686,Z686⟩,⟨(R Z1706 u98 98),(R (R Z7255 u28 28) u75 75),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2608,Z3670⟩,⟨⟨(R u65 Z851 65),Z6162,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R (R Z7589 u28 28) u98 98),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2792 62),(R (R Z4907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z5150 u20 20) u84 84),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u56 Z1191 56),(R Z6825 u108 108),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3209 126)⟩,⟨⟨(R u76 Z477 76),(R (R Z5502 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,Z7034,Z1553,Z1553⟩,(R u107 Z2428 107),Z3500⟩,⟨⟨(R u7 Z714 7),Z5821,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z7358 u28 28) u108 108),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2649,Z3735⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6370 u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1948 u46 46),(R Z7723 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u56 Z2891 56),Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5060 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R Z6502 u98 98),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),(R (R Z7765 u28 28) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z320 71),Z5212,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6887,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R u107 Z2236 107) u108 108),Z3355⟩,⟨⟨(R Z621 u5 5),(R (R Z5576 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7126,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2489,Z3570⟩,⟨⟨Z778,Z6002,Z778,Z778⟩,⟨Z1828,Z7456,Z1828,Z1828⟩,(R u56 Z2678 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5102 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R (R Z6614 u98 98) u108 108),Z1106,Z1106⟩,⟨Z2041,(R Z7823 u108 108),Z2041,Z2041⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),Z5275,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1391 u75 75),(R Z6906 u75 75),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R Z2318 u46 46),Z3415⟩,⟨⟨Z653,(R (R Z5662 u63 63) u127 127),Z653,Z653⟩,⟨Z1657,(R Z7197 u75 75),Z1657,Z1657⟩,(R u121 Z2547 121),Z3633⟩,⟨⟨(R u76 Z802 76),(R Z6086 u108 108),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z7512 u28 28),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u117 Z2764 117),Z3866⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5128 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1128,Z6710,Z1128,Z1128⟩,(R Z2081 u120 120),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z422 65),Z5452,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),Z6990,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2384 126),Z3456⟩,⟨⟨Z695,Z5741,Z695,Z695⟩,⟨Z1724,(R (R Z7270 u75 75) u98 98),Z1724,Z1724⟩,Z2613,Z3690⟩,⟨⟨Z859,(R (R Z6218 u75 75) u108 108),Z859,Z859⟩,⟨(R u117 Z1914 117),(R (R Z7593 u28 28) u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z2815 126),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨Z289,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),Z289,Z289⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6841 u28 28),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u121 Z2128 121),(R u126 Z3306 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5511,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1559,(R Z7051 u75 75),Z1559,Z1559⟩,(R u107 Z2434 107),Z3506⟩,⟨⟨(R u7 Z722 7),(R (R Z5842 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z7368,Z1797,Z1797⟩,Z2656,Z3752⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6394,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1960,(R (R Z7737 u28 28) u108 108),Z1960,Z1960⟩,(R (R u56 Z2900 56) u64 64),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5066 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z6526,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z7788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z334,Z5245,Z334,Z334⟩,⟨Z1353,(R Z6891 u28 28),Z1353,Z1353⟩,(R (R u107 (R Z2240 u75 75) 107) u108 108),Z3373⟩,⟨⟨Z629,Z5606,Z629,Z629⟩,⟨Z1639,(R Z7149 u98 98),Z1639,Z1639⟩,(R Z2501 u108 108),Z3591⟩,⟨⟨(R u76 Z785 76),Z6026,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1832,(R (R Z7464 u98 98) u108 108),Z1832,Z1832⟩,Z2695,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5108 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R Z6638 u108 108),Z1112,Z1112⟩,⟨Z2052,(R Z7849 u108 108),Z2052,Z2052⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),Z5296,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R Z6928 u108 108),Z1427,Z1427⟩,Z2330,Z3425⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5692 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z7203 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2560,Z3644⟩,⟨⟨(R u1 Z814 1),Z6115,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z7544 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R (R u117 Z2770 117) u125 125),Z3875⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1139 7),(R Z6731 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2091 57),(R u126 Z3201 126)⟩,⟨⟨Z440,Z5471,Z440,Z440⟩,⟨(R Z1499 u125 125),(R Z6996 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2391 126),Z3471⟩,⟨⟨Z701,(R (R Z5767 u63 63) u127 127),Z701,Z701⟩,⟨Z1735,Z7298,Z1735,Z1735⟩,Z2632,Z3708⟩,⟨⟨(R u26 Z884 26),Z6286,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1928,(R Z7639 u108 108),Z1928,Z1928⟩,(R u56 Z2831 56),(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),Z293,Z293⟩,⟨Z1235,(R Z6858 u98 98),Z1235,Z1235⟩,Z2151,Z3319⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z5520 u63 63) u127 127),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1580,(R Z7078 u108 108),Z1580,Z1580⟩,Z2454,Z3530⟩,⟨⟨(R u71 Z739 71),(R (R Z5856 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1808 107),(R Z7394 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2660,Z3757⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6411 u28 28),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1972 u98 98),(R (R Z7742 u28 28) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u57 Z2939 57),(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,(R Z6550 u28 28),Z1089,Z1089⟩,⟨(R u71 Z2016 71),Z7796,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z338 7),Z5256,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z6895,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2256,Z3382⟩,⟨⟨Z641,(R (R Z5616 u63 63) u127 127),Z641,Z641⟩,⟨Z1646,(R Z7163 u108 108),Z1646,Z1646⟩,(R Z2506 u108 108),Z3613⟩,⟨⟨(R u76 Z791 76),Z6042,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1836,(R Z7475 u108 108),Z1836,Z1836⟩,(R (R Z2715 u84 84) u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5116 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R Z6674 u108 108),Z1118,Z1118⟩,Z2067,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5306 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z6955 u108 108),Z1447,Z1447⟩,(R Z2342 u125 125),Z3441⟩,⟨⟨Z679,Z5700,Z679,Z679⟩,⟨(R u65 Z1698 65),(R Z7227 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2582 u58 58),Z3651⟩,⟨⟨(R u65 Z843 65),(R Z6138 u98 98),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1897 u5 5) u53 53),(R Z7568 u28 28),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u62 (R u56 Z2786 56) 62),Z3879⟩⟩,⟨⟨⟨Z267,(R (R Z5143 u20 20) u84 84),Z267,Z267⟩,⟨(R u7 Z1146 7),(R Z6789 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3205 126)⟩,⟨⟨(R Z462 u12 12),Z5492,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),Z7007,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2403,Z3489⟩,⟨⟨Z705,(R (R Z5778 u63 63) u127 127),Z705,Z705⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7322 u28 28),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2644,Z3725⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6342,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1936,(R Z7692 u28 28),Z1936,Z1936⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1248 57),(R Z6865 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2162 u46 46) u58 58),Z3326⟩,⟨⟨(R u76 Z589 76),Z5543,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z7091 u108 108),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,Z2472,Z3547⟩,⟨⟨(R u71 Z751 71),(R Z5939 u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z7421,Z1820,Z1820⟩,Z2664,Z3763⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6434 u108 108),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1976 u98 98),(R (R Z7750 u28 28) u108 108),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u57 Z2943 57),Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5056 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1054,(R Z6494 u28 28),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R (R Z7759 u28 28) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R Z6884 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2188 u98 98) u108 108),Z3351⟩,⟨⟨Z599,(R (R Z5565 u63 63) u127 127),Z599,Z599⟩,⟨Z1614,(R Z7114 u108 108),Z1614,Z1614⟩,Z2482,Z3566⟩,⟨⟨Z768,Z5986,Z768,Z768⟩,⟨Z1825,(R Z7448 u28 28),Z1825,Z1825⟩,(R u56 Z2671 56),Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5096 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z6594,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z7810 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),Z5269,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1378,Z6900,Z1378,Z1378⟩,Z2295,Z3390⟩,⟨⟨(R Z650 u69 69),(R (R Z5642 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1654,(R Z7179 u75 75),Z1654,Z1654⟩,(R u121 Z2541 121),Z3619⟩,⟨⟨Z799,(R Z6062 u28 28),Z799,Z799⟩,⟨Z1854,(R Z7491 u28 28),Z1854,Z1854⟩,(R u117 Z2755 117),Z3862⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5125 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1125,(R Z6694 u108 108),Z1125,Z1125⟩,Z2078,(R Z3121 u108 108)⟩,⟨⟨(R u1 Z398 1),(R (R Z5442 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,Z6980,Z1475,Z1475⟩,(R u126 Z2377 126),Z3451⟩,⟨⟨Z689,Z5732,Z689,Z689⟩,⟨Z1715,(R Z7262 u75 75),Z1715,Z1715⟩,(R Z2610 u98 98),Z3675⟩,⟨⟨(R u65 Z853 65),(R Z6178 u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),(R Z7590 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z5151 u20 20) u84 84),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u56 Z1197 56),(R Z6835 u108 108),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u76 Z479 76),(R (R Z5508 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1554,(R Z7037 u75 75),Z1554,Z1554⟩,Z2429,Z3501⟩,⟨⟨(R u7 Z716 7),(R (R Z5827 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1792,(R Z7360 u28 28),Z1792,Z1792⟩,Z2651,Z3737⟩,⟨⟨Z917,Z6374,Z917,Z917⟩,⟨(R Z1949 u46 46),(R Z7728 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u56 Z2894 56),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5061 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6506,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),(R Z7766 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5221 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6888,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R u107 (R Z2237 u75 75) 107) u108 108),Z3357⟩,⟨⟨(R Z625 u5 5),(R (R Z5586 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1634,(R Z7135 u28 28),Z1634,Z1634⟩,Z2490,Z3572⟩,⟨⟨(R Z779 u12 12),Z6010,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1829,(R Z7457 u108 108),Z1829,Z1829⟩,Z2680,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5104 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z6622 u98 98),Z1107,Z1107⟩,⟨(R u56 Z2042 56),Z7836,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5276 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1392 u75 75),(R (R Z6913 u75 75) u108 108),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R Z2319 u46 46),Z3420⟩,⟨⟨Z654,(R (R Z5671 u63 63) u127 127),Z654,Z654⟩,⟨Z1658,(R (R Z7198 u75 75) u108 108),Z1658,Z1658⟩,(R u121 Z2548 121),Z3635⟩,⟨⟨(R u76 Z803 76),Z6094,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1867 u98 98),(R Z7518 u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R u117 Z2766 117) u125 125),Z3868⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5131 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z1132 7),Z6713,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2082 u120 120),(R u62 Z3181 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z5463 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),(R Z6992 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2386 126),Z3458⟩,⟨⟨Z696,(R (R Z5742 u63 63) u127 127),Z696,Z696⟩,⟨Z1726,(R (R Z7283 u75 75) u108 108),Z1726,Z1726⟩,Z2619,Z3691⟩,⟨⟨Z864,(R Z6226 u75 75),Z864,Z864⟩,⟨(R Z1919 u69 69),(R Z7594 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2816 126),(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5165 u20 20) u84 84),Z290,Z290⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z6844 u28 28) u108 108),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2136,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z5515,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1574,Z7059,Z1574,Z1574⟩,(R u107 Z2438 107),Z3517⟩,⟨⟨(R u7 Z723 7),(R (R Z5846 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),(R Z7384 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2657,Z3753⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6398,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1965,(R Z7739 u28 28),Z1965,Z1965⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5067 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6530,Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z7789,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5246 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z6892,Z1358,Z1358⟩,(R u107 (R Z2241 u75 75) 107),Z3375⟩,⟨⟨Z631,(R (R Z5607 u63 63) u127 127),Z631,Z631⟩,⟨Z1640,(R Z7150 u98 98),Z1640,Z1640⟩,(R Z2502 u108 108),Z3593⟩,⟨⟨Z787,Z6030,Z787,Z787⟩,⟨Z1833,(R Z7465 u98 98),Z1833,Z1833⟩,Z2700,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5109 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z6646,Z1113,Z1113⟩,⟨Z2057,(R Z7851 u108 108),Z2057,Z2057⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5297 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u76 Z1430 76),Z6937,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2334,Z3427⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5693,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1668 1),(R Z7204 u75 75),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2576,Z3645⟩,⟨⟨(R u1 Z817 1),Z6122,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z7555,Z1871,Z1871⟩,(R (R u117 Z2771 117) u125 125),Z3876⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5138 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1141 7),(R Z6749 u75 75),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2093 57),(R u126 Z3202 126)⟩,⟨⟨(R u26 Z446 26),(R (R Z5472 u63 63) u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1530 126),(R (R Z6997 u28 28) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2393 126),Z3472⟩,⟨⟨Z702,Z5772,Z702,Z702⟩,⟨Z1737,(R Z7299 u98 98),Z1737,Z1737⟩,Z2635,Z3710⟩,⟨⟨(R Z887 u20 20),Z6294,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1930,Z7641,Z1930,Z1930⟩,(R u56 Z2832 56),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5172 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z6859 u98 98) u108 108),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z2157 u46 46) u58 58),Z3321⟩,⟨⟨(R u76 Z583 76),(R (R Z5531 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1582,Z7080,Z1582,Z1582⟩,Z2459,Z3531⟩,⟨⟨(R u71 Z740 71),(R (R Z5862 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u67 67),(R Z7407 u108 108),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2661,Z3759⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6418 u98 98),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1973 u98 98),(R (R Z7743 u28 28) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u57 Z2940 57),Z5010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5088 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1092,(R (R Z6554 u28 28) u108 108),Z1092,Z1092⟩,⟨(R u71 Z2018 71),(R Z7798 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5257 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1368,Z6896,Z1368,Z1368⟩,Z2259,Z3384⟩,⟨⟨Z644,Z5630,Z644,Z644⟩,⟨Z1649,(R Z7167 u108 108),Z1649,Z1649⟩,(R u57 Z2509 57),Z3614⟩,⟨⟨(R u76 Z795 76),Z6046,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1837,(R Z7479 u108 108),Z1837,Z1837⟩,(R Z2716 u84 84),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5117 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z6682,Z1119,Z1119⟩,Z2069,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z386,(R (R Z5312 u63 63) u127 127),Z386,Z386⟩,⟨Z1461,Z6957,Z1461,Z1461⟩,(R Z2344 u125 125),Z3443⟩,⟨⟨Z680,(R (R Z5701 u63 63) u127 127),Z680,Z680⟩,⟨(R u65 Z1700 65),(R (R Z7244 u75 75) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2585 u58 58),Z3661⟩,⟨⟨(R u65 Z845 65),Z6146,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z7578 u28 28),Z1899,Z1899⟩,(R u62 (R u56 Z2787 56) 62),Z3881⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5146 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1148 7),Z6791,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2115 121),(R u126 Z3206 126)⟩,⟨⟨(R u76 Z467 76),(R (R Z5493 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),(R Z7013 u98 98),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2423 u43 43),Z3491⟩,⟨⟨(R u7 Z707 7),(R (R Z5782 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u3 3),(R Z7328 u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2645,Z3729⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6350,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R (R Z7693 u28 28) u108 108),Z1937,Z1937⟩,(R u56 Z2884 56),Z4952⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5178 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),(R Z6870 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2183 u98 98) u108 108),Z3328⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),Z5545,(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨(R (R Z1603 u87 87) u127 127),Z7093,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R (R Z2475 u46 46) u64 64),Z3548⟩,⟨⟨(R Z754 u75 75),Z5947,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1821,(R Z7430 u108 108),Z1821,Z1821⟩,Z2665,Z3776⟩,⟨⟨Z1023,Z6442,Z1023,Z1023⟩,⟨Z1977,(R Z7752 u28 28),Z1977,Z1977⟩,(R u57 Z2944 57),(R (R Z5020 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5058 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1056 117),(R Z6495 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R Z7761 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1282 u90 90),Z6885,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u107 Z2226 107),Z3352⟩,⟨⟨Z609,Z5570,Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7120 u98 98),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2484,Z3568⟩,⟨⟨Z773,(R Z5990 u28 28),Z773,Z773⟩,⟨Z1826,(R (R Z7449 u28 28) u108 108),Z1826,Z1826⟩,(R u56 Z2672 56),Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5100 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1104,(R Z6602 u98 98),Z1104,Z1104⟩,⟨Z2030,(R (R Z7812 u98 98) u108 108),Z2030,Z2030⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),Z5270,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1388 u75 75),(R Z6903 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2310,Z3412⟩,⟨⟨(R Z651 u69 69),(R (R Z5652 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1655,(R (R Z7184 u75 75) u108 108),Z1655,Z1655⟩,(R u121 Z2542 121),Z3620⟩,⟨⟨Z800,Z6074,Z800,Z800⟩,⟨Z1863,(R Z7508 u108 108),Z1863,Z1863⟩,(R u117 Z2758 117),Z3863⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1126,(R Z6698 u108 108),Z1126,Z1126⟩,(R Z2079 u120 120),(R Z3123 u108 108)⟩,⟨⟨(R u65 Z418 65),Z5444,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z6982 u28 28),Z1485,Z1485⟩,(R u126 Z2380 126),Z3452⟩,⟨⟨Z692,Z5736,Z692,Z692⟩,⟨Z1718,(R Z7263 u75 75),Z1718,Z1718⟩,(R Z2611 u98 98),Z3677⟩,⟨⟨(R u65 Z854 65),(R Z6179 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1909 117),(R Z7591 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z5152 u20 20) u84 84),Z287,Z287⟩,⟨(R Z1203 u20 20),(R Z6839 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z481 76),Z5509,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1556,(R Z7038 u75 75),Z1556,Z1556⟩,Z2431,Z3503⟩,⟨⟨(R u7 Z719 7),(R (R Z5837 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1793 107),(R Z7366 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2652,Z3739⟩,⟨⟨Z935,Z6382,Z935,Z935⟩,⟨(R Z1950 u46 46),(R Z7734 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u56 Z2897 56),(R (R Z4978 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5062 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,Z6514,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z7768 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z331 71),Z5227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6889,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R u107 (R Z2238 u75 75) 107) u108 108),Z3359⟩,⟨⟨Z626,Z5596,Z626,Z626⟩,⟨Z1637,Z7143,Z1637,Z1637⟩,Z2495,Z3574⟩,⟨⟨(R Z780 u12 12),(R Z6014 u108 108),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1830,Z7458,Z1830,Z1830⟩,(R u56 Z2683 56),Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5105 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z6626 u98 98),Z1108,Z1108⟩,⟨(R u56 Z2044 56),(R Z7844 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z364 71),Z5285,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1393 u75 75),Z6923,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R Z2320 u46 46),Z3422⟩,⟨⟨Z657,(R (R Z5686 u63 63) u127 127),Z657,Z657⟩,⟨Z1659,(R Z7199 u75 75),Z1659,Z1659⟩,(R u121 (R u117 Z2550 117) 121),Z3641⟩,⟨⟨Z808,Z6098,Z808,Z808⟩,⟨(R (R Z1868 u98 98) u108 108),Z7520,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R (R u117 Z2767 117) u125 125),Z3873⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5132 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1135 7),Z6716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2083,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5466,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u125 125),(R (R Z6993 u28 28) u98 98),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2388 126),Z3469⟩,⟨⟨Z699,(R (R Z5752 u63 63) u127 127),Z699,Z699⟩,⟨Z1729,(R (R Z7288 u75 75) u108 108),Z1729,Z1729⟩,Z2620,Z3692⟩,⟨⟨(R u26 Z873 26),Z6234,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1924,(R Z7595 u28 28),Z1924,Z1924⟩,(R u126 Z2818 126),(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z5166 u20 20) u84 84),Z291,Z291⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z6854,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2140,Z3317⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z5516,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨(R Z1578 u63 63),(R Z7064 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u107 Z2440 107),Z3519⟩,⟨⟨(R u7 Z725 7),(R (R Z5852 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1802 107),(R Z7392 u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2658,Z3754⟩,⟨⟨(R Z943 u3 3),Z6406,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1966,(R Z7740 u28 28),Z1966,Z1966⟩,(R (R u56 Z2904 56) u64 64),Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5068 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,(R (R Z6538 u28 28) u98 98),Z1083,Z1083⟩,⟨(R u71 Z2012 71),(R Z7791 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z336 7),Z5248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1360,(R Z6893 u98 98),Z1360,Z1360⟩,Z2253,Z3376⟩,⟨⟨Z635,Z5611,Z635,Z635⟩,⟨Z1641,Z7158,Z1641,Z1641⟩,(R Z2503 u108 108),Z3610⟩,⟨⟨Z788,Z6031,Z788,Z788⟩,⟨Z1834,(R Z7466 u98 98),Z1834,Z1834⟩,Z2706,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5113 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z6650,Z1114,Z1114⟩,Z2058,Z3071⟩,⟨⟨(R u71 Z368 71),Z5301,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u76 Z1439 76),(R Z6938 u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2336,Z3428⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5696,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z7213 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2579,Z3647⟩,⟨⟨(R u1 Z823 1),Z6126,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u5 5),(R Z7557 u108 108),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2772,Z3877⟩⟩,⟨⟨⟨Z247,(R (R Z5141 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z6760 u75 75) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2100 57),(R u126 Z3203 126)⟩,⟨⟨(R u26 Z450 26),(R (R Z5487 u63 63) u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1535 126),(R Z6999 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2394 126),Z3475⟩,⟨⟨Z703,(R (R Z5773 u63 63) u127 127),Z703,Z703⟩,⟨Z1738,(R Z7303 u108 108),Z1738,Z1738⟩,Z2640,Z3713⟩,⟨⟨Z897,Z6306,Z897,Z897⟩,⟨Z1931,(R Z7650 u28 28),Z1931,Z1931⟩,(R (R Z2851 u53 53) u63 63),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5173 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6861 u98 98),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z2159 u46 46) u58 58),Z3322⟩,⟨⟨(R u76 Z584 76),Z5532,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1591,Z7084,Z1591,Z1591⟩,Z2461,Z3534⟩,⟨⟨(R u71 Z745 71),(R (R Z5868 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z7409,Z1818,Z1818⟩,Z2662,Z3760⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6422,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1974,(R (R (R Z7744 u28 28) u98 98) u108 108),Z1974,Z1974⟩,(R u57 Z2941 57),(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5089 u20 20) u84 84),Z35,Z35⟩,⟨Z1095,(R Z6562 u28 28),Z1095,Z1095⟩,⟨(R u71 Z2019 71),(R (R Z7799 u98 98) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z340 7),Z5262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R Z6897 u108 108),Z1369,Z1369⟩,(R (R Z2264 u12 12) u43 43),Z3385⟩,⟨⟨(R Z646 u69 69),(R (R Z5631 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1650,(R Z7168 u108 108),Z1650,Z1650⟩,(R u57 Z2515 57),Z3615⟩,⟨⟨(R u76 Z796 76),Z6047,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1838,Z7481,Z1838,Z1838⟩,(R (R Z2717 u84 84) u120 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5119 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,Z6686,Z1121,Z1121⟩,Z2071,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z387,Z5418,Z387,Z387⟩,⟨(R Z1469 u30 30),(R Z6961 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2345 u125 125),Z3445⟩,⟨⟨Z683,(R (R Z5707 u63 63) u127 127),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z7246 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2586 u58 58),Z3663⟩,⟨⟨(R u65 Z847 65),Z6150,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1900 117),Z7586,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 Z2789 62),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1149 7),(R Z6802 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2117 121),(R u126 Z3207 126)⟩,⟨⟨(R u76 Z470 76),Z5494,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1546 126),(R Z7014 u98 98),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2426 u43 43) u63 63),Z3495⟩,⟨⟨(R u7 Z710 7),(R (R Z5788 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z7339 u108 108),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,Z2646,Z3732⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6358,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1943,(R Z7695 u28 28),Z1943,Z1943⟩,(R u56 Z2885 56),Z4960⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5181 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R Z6874 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2185 u108 108),Z3333⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R Z5550 u63 63) u127 127),(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z7097 u28 28),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R (R Z2477 u46 46) u64 64),Z3550⟩,⟨⟨Z758,Z5954,Z758,Z758⟩,⟨Z1822,(R Z7440 u108 108),Z1822,Z1822⟩,Z2666,Z3778⟩,⟨⟨(R Z1044 u5 5),Z6446,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1981 7),(R Z7753 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2945 57),(R (R Z5041 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5059 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),Z6498,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),(R (R Z7764 u28 28) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5211,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6886,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u107 Z2232 107),Z3353⟩,⟨⟨(R Z620 u5 5),(R (R Z5571 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7124 u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2488,Z3569⟩,⟨⟨Z774,(R Z5998 u98 98),Z774,Z774⟩,⟨Z1827,(R Z7451 u28 28),Z1827,Z1827⟩,(R u56 Z2677 56),Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z6610 u98 98),Z1105,Z1105⟩,⟨Z2035,(R (R Z7813 u98 98) u108 108),Z2035,Z2035⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z361 71),Z5272,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1390 u75 75),(R Z6905 u75 75),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R Z2316 u46 46),Z3413⟩,⟨⟨Z652,Z5655,Z652,Z652⟩,⟨Z1656,(R Z7185 u75 75),Z1656,Z1656⟩,(R u121 (R u117 Z2544 117) 121),Z3632⟩,⟨⟨(R u76 Z801 76),Z6082,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1865 u98 98) u108 108),Z7510,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u117 Z2761 117),Z3864⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5127 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1127,Z6702,Z1127,Z1127⟩,(R Z2080 u120 120),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z421 65),Z5447,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z6988 u108 108),Z1487,Z1487⟩,(R u126 Z2382 126),Z3454⟩,⟨⟨Z693,(R (R Z5737 u63 63) u127 127),Z693,Z693⟩,⟨Z1723,(R (R Z7269 u75 75) u98 98),Z1723,Z1723⟩,(R Z2612 u98 98),Z3689⟩,⟨⟨(R u65 Z856 65),(R Z6190 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),(R Z7592 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨Z288,(R (R Z5155 u20 20) u84 84),Z288,Z288⟩,⟨Z1222,(R (R Z6840 u28 28) u98 98),Z1222,Z1222⟩,(R u121 Z2126 121),(R u126 Z3303 126)⟩,⟨⟨(R Z491 u90 90),Z5510,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1558,(R (R Z7049 u75 75) u108 108),Z1558,Z1558⟩,(R u107 Z2432 107),Z3505⟩,⟨⟨(R u7 Z720 7),Z5838,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),Z7367,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2655,Z3750⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6386 u108 108),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1954,(R Z7736 u28 28),Z1954,Z1954⟩,(R (R u56 Z2899 56) u64 64),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5063 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z6518 u108 108),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z7787 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5234 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1341,Z6890,Z1341,Z1341⟩,(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3372⟩,⟨⟨Z628,(R (R Z5597 u63 63) u127 127),Z628,Z628⟩,⟨Z1638,(R (R Z7148 u98 98) u108 108),Z1638,Z1638⟩,Z2500,Z3589⟩,⟨⟨(R Z783 u12 12),Z6022,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,Z7459,Z1831,Z1831⟩,Z2694,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5107 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z6634,Z1110,Z1110⟩,⟨(R u56 Z2047 56),Z7846,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5291 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u76 Z1426 76),(R Z6924 u98 98),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2325,Z3424⟩,⟨⟨Z663,Z5691,Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z7200 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3642⟩,⟨⟨Z811,Z6114,Z811,Z811⟩,⟨(R Z1869 u108 108),(R Z7529 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R u117 Z2769 117) u125 125),Z3874⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5136 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1137 7),(R Z6727 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2089 57),(R u126 Z3200 126)⟩,⟨⟨(R Z436 u75 75),Z5467,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1498 u125 125),(R Z6995 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2390 126),Z3470⟩,⟨⟨Z700,Z5762,Z700,Z700⟩,⟨Z1734,(R Z7290 u75 75),Z1734,Z1734⟩,Z2623,Z3696⟩,⟨⟨(R u26 Z882 26),Z6239,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1925,(R Z7596 u28 28),Z1925,Z1925⟩,Z2825,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5170 u20 20) u84 84),Z292,Z292⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z6856 u98 98),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2145,Z3318⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z5519,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨(R Z1579 u63 63),Z7073,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2451 u127 127),Z3522⟩,⟨⟨(R u71 Z733 71),Z5855,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1805 107),(R Z7393 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2659,Z3756⟩,⟨⟨Z958,(R Z6410 u28 28),Z958,Z958⟩,⟨(R Z1971 u98 98),(R (R Z7741 u28 28) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u57 Z2938 57),Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5071 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z6542 u28 28),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z7792 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z337 7),Z5251,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z6894,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2254,Z3380⟩,⟨⟨Z638,Z5615,Z638,Z638⟩,⟨Z1643,(R Z7159 u108 108),Z1643,Z1643⟩,(R Z2505 u108 108),Z3611⟩,⟨⟨(R u76 Z790 76),Z6038,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1835,(R Z7470 u108 108),Z1835,Z1835⟩,(R (R Z2714 u84 84) u120 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,Z6666,Z1116,Z1116⟩,Z2061,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z5302 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6942 u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2339,Z3430⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5697 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R (R Z7217 u28 28) u75 75),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2581 u58 58),Z3649⟩,⟨⟨(R u65 Z840 65),Z6127,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1894 u5 5) u53 53),Z7559,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R u62 (R u56 Z2783 56) 62),Z3878⟩⟩,⟨⟨⟨Z262,(R (R Z5142 u20 20) u84 84),Z262,Z262⟩,⟨(R u7 Z1145 7),(R Z6775 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2102 57),(R u126 Z3204 126)⟩,⟨⟨(R u26 Z459 26),Z5488,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1536 126),(R Z7005 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2401,Z3488⟩,⟨⟨Z704,Z5774,Z704,Z704⟩,⟨Z1765,(R Z7316 u108 108),Z1765,Z1765⟩,Z2642,Z3715⟩,⟨⟨Z909,(R Z6334 u108 108),Z909,Z909⟩,⟨Z1934,(R Z7683 u108 108),Z1934,Z1934⟩,(R u117 Z2863 117),Z4935⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5176 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6864,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R Z2161 u46 46) u58 58),Z3323⟩,⟨⟨(R u76 Z586 76),(R (R Z5541 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1600 u87 87),(R Z7087 u98 98),(R Z1600 u87 87),(R Z1600 u87 87)⟩,Z2463,Z3546⟩,⟨⟨(R u71 Z746 71),(R Z5915 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z7413 u28 28),Z1819,Z1819⟩,Z2663,Z3762⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6430,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1975 u98 98),(R (R Z7746 u28 28) u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u57 Z2942 57),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5091 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R Z6566 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),(R (R Z7808 u98 98) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z341 7),Z5266,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,Z6898,Z1372,Z1372⟩,(R (R Z2266 u12 12) u43 43),Z3386⟩,⟨⟨(R Z647 u69 69),Z5632,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1652,Z7170,Z1652,Z1652⟩,(R u121 Z2535 121),Z3616⟩,⟨⟨(R u76 Z797 76),Z6058,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1850,(R Z7484 u108 108),Z1850,Z1850⟩,(R (R Z2718 u84 84) u120 120),Z3860⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5120 u20 20) u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1123,(R Z6690 u108 108),Z1123,Z1123⟩,Z2074,(R Z3118 u108 108)⟩,⟨⟨(R u1 Z389 1),Z5425,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R Z6967 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2346 u125 125),Z3446⟩,⟨⟨Z685,Z5715,Z685,Z685⟩,⟨(R u65 Z1703 65),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2607 u98 98),Z3665⟩,⟨⟨(R u65 Z849 65),(R Z6154 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z7588 u28 28),Z1902,Z1902⟩,(R u62 Z2790 62),(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5149 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1182,(R Z6808 u28 28),Z1182,Z1182⟩,(R u121 Z2119 121),(R u126 Z3208 126)⟩,⟨⟨Z473,(R (R Z5498 u63 63) u127 127),Z473,Z473⟩,⟨(R Z1547 u90 90),(R Z7032 u108 108),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z2427 u43 43) u63 63),Z3498⟩,⟨⟨(R u7 Z713 7),Z5817,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7349 u108 108),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2647,Z3733⟩,⟨⟨(R Z915 u90 90),Z6359,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1945 u46 46),Z7703,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u56 Z2888 56),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z6876,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2186 u98 98) u108 108),Z3335⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),Z5559,(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z7110 u98 98),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R (R Z2478 u46 46) u64 64),Z3563⟩,⟨⟨Z761,Z5974,Z761,Z761⟩,⟨Z1823,(R Z7444 u28 28),Z1823,Z1823⟩,(R u56 Z2667 56),Z3780⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z6450,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨(R u7 Z1984 7),(R Z7754 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2946 57),(R (R Z5046 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25765 ok25765)
