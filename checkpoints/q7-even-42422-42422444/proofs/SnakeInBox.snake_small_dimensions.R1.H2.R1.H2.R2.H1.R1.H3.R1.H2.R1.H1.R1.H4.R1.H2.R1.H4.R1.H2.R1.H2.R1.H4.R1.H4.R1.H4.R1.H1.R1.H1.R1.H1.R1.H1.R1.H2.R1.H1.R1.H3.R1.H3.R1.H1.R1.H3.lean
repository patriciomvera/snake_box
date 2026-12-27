import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 8560181044298291658772) (lf 90117)) (node (lf 8191210140627843104918) (lf 1144034161180262490) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 7527172396562072010796) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 999887086058979360) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9740205143286557491204) (lf 3359091) (lf 7453340374375221149722) (lf 9740205143286557491204)) (node (lf 10994466657705893576714) (lf 1117002666804314136) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 6711590964) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 5903624711100845686792) (lf 958547) (lf 958547))) (node (node (lf 2214731785) (lf 981870486713761803) (lf 118759605223466) (lf 2214731785)) (node (lf 106114751766673) (lf 8043681221830785957916) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1144024264971288648) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 5903624713299868942348) (lf 2007261) (lf 2007261))) (node (node (lf 87421711769747) (lf 9328951348) (lf 87421711769747) (lf 87421711769747)) (node (lf 864795044787617948) (lf 123158187999296) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202699612319) (lf 1117019159478976612) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 909828289194442764) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3260747) (lf 7231844335302459260950) (lf 1597573)) (node (lf 123705863938193) (lf 837755296490422296) (lf 123705863938193) (lf 123705863938193)) (node (lf 918844288368394372) (lf 8265123224305089069100) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16644907238) (lf 1103490771497566246) (lf 16644907238) (lf 16644907238))) (node (node (lf 1663115) (lf 3473789) (lf 999900283084193824) (lf 1663115)) (node (lf 11068532859376786292748) (lf 1144037459110920216) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1495254455082893324) (lf 8043645209526441345082) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023651) (lf 7305586267904576503816) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 12885426187) (lf 118760544862278) (lf 1812127763)) (node (lf 29140480991253) (lf 981870487385358364) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034163400) (lf 1035940071327039564) (lf 15034163400) (lf 15034163400)) (node (lf 140203773386943) (lf 6272568601973985820684) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236557) (lf 102261292744715) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 13691027532) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179297) (lf 1103509461182251016) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 828744804740546580) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 118759605059606) (lf 4630585349)) (node (lf 3422904355) (lf 14630469656) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 1116994970222805044) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757540335786) (lf 134705745166440) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7527046280383705464964) (lf 1138712) (lf 7231916400593078714404) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 774704901304713244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1144016568389910586) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 8560009900915381501960) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 15436144742) (lf 1044953873959944260) (lf 46731190542357)) (node (lf 16577454247) (lf 123156845821996) (lf 16577454247) (lf 16577454247)) (node (lf 122610245066907) (lf 1035947767908483156) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 6272613637970259607564) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 109960223162440) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421881) (lf 123159932829786) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 720657312494387220) (lf 1859747) (lf 1859747)) (node (lf 3260715) (lf 828750302298767380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 7305631313796454940698) (lf 13221798021)) (node (lf 94569074278532) (lf 119852807651352) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 1117002666804314164) (lf 15638012103) (lf 15638012103)) (node (lf 13503584176538181550126) (lf 127557845344360) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 136347495104523) (lf 118759605190694) (lf 1433745)) (node (lf 11879702695) (lf 1008892084880834588) (lf 11879702695) (lf 11879702695)) (node (lf 15101190345) (lf 8265123235300205346880) (lf 15101190345) (lf 15101190345)) (node (lf 141303956054201) (lf 118759604944904) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777031044749778950) (lf 94564711235595) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105016045559963) (lf 17046683700) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 139646433263702) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 6494019602851450667020) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 136347495596043) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 900814488306352172) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777123) (lf 720658411603361814) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522869) (lf 828759098391920660) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 8560289130689348747284) (lf 548871)) (node (lf 53328528777241) (lf 1144037459715145824) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 918828887621337132) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 134702523777060) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900799099506311300) (lf 3408249) (lf 8191264180520473935898) (lf 900799099506311300)) (node (lf 12550774955) (lf 119852807913496) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500754599946) (lf 119853479051316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 7231790284410349322248) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 882806693846089776) (lf 10805715085)) (node (lf 864788446912544912) (lf 8043699236229295472668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685304852) (lf 1117002666804428872) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1810621) (lf 6493920523659648335884) (lf 1810621) (lf 1810621))) (node (node (lf 120407060603027) (lf 139647037456436) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 112163608428616) (lf 69823350956079) (lf 69823350956079)) (node (lf 9371954918371161129118) (lf 16443179131) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 7453367388276404027404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3440973) (lf 8560009908611962896406) (lf 1597575)) (node (lf 1008894837821505680) (lf 981870486713761816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112163609419908) (lf 9150593961442522431532) (lf 112163609419908) (lf 112163609419908)) (node (lf 16644907208) (lf 1103478677137915946) (lf 16644907208) (lf 16644907208))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 7305793446681575456800) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 94568469331996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738507) (lf 900822185827434554) (lf 14832738507) (lf 14832738507)) (node (lf 1859763) (lf 8559964864919107715080) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1106004) (lf 127557845844072) (lf 14161191059)) (node (lf 12819308723) (lf 9150593952646429409308) (lf 12819308723) (lf 12819308723)) (node (lf 136354476007624) (lf 1117004865827684428) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153061708313116862) (lf 972859992279531532) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1279039888305635340) (lf 1144016568389681163) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17114325179) (lf 14630469716) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 1103472078054785036) (lf 15101304993) (lf 15101304993)) (node (lf 3277089) (lf 8191029990041315360788) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 972881983183503382) (lf 2483200005)) (node (lf 15235063971) (lf 16643981336) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 105558753935412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893005) (lf 1103509465208782916) (lf 893005) (lf 893005))) (node (node (lf 253969) (lf 102258473893899) (lf 891813892295540772) (lf 253969)) (node (lf 1433647) (lf 774704903452196892) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 9371927876426256826426) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 972867688592605192) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 16643981323) (lf 1044957173837004894) (lf 46732801122309)) (node (lf 1107989974287270038) (lf 139649520484396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 999920078253867162) (lf 126450683117652) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 972865489837752332) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 981896874993221643) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 139652607492186) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076773038304280644) (lf 1103478675661520916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 972865490374623252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3424613) (lf 6272640667264605274138) (lf 319495)) (node (lf 1324083581831888902) (lf 136347495333912) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 128106595147913) (lf 981896874993221684) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718415) (lf 5460866824533992112136) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695883) (lf 10470121500) (lf 972885282792177702) (lf 1695883)) (node (lf 12819226795) (lf 7379535384781250838556) (lf 12819226795) (lf 12819226795)) (node (lf 15101141137) (lf 1008911876358930496) (lf 15101141137) (lf 15101141137)) (node (lf 9445854497302812229816) (lf 972881982243979272) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143619768341) (lf 102263641554996) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816351084699) (lf 12482936890) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938767) (lf 8486511200076538052698) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 119855827861590) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 981879282806980652) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 134702523662358) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 882806691967041556) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7010456384819777716246) (lf 286739)) (node (lf 53330676293657) (lf 139646433263627) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 94563772039212) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 134704671260708) (lf 8121032807) (lf 8121032807))) (node (node (lf 1138699) (lf 3506553) (lf 972867690203217952) (lf 1138699)) (node (lf 1417261) (lf 119852807929880) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 123152013983796) (lf 14698520779) (lf 14698520779)) (node (lf 811091) (lf 8559955857719852957704) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 11543085067) (lf 972885283463266352) (lf 11879456905)) (node (lf 3959857203) (lf 981870486714220572) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 8486484168583169130568) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902529118) (lf 7305577262904345001996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073868947) (lf 918836583665713163) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 123158724870216) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 23623114846) (lf 1103469878763061256) (lf 23623114846) (lf 23623114846)) (node (lf 3277083) (lf 972888579582279692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3375445) (lf 7231862349700968775702) (lf 1335443)) (node (lf 1008911880453062800) (lf 11543085080) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630151028807) (lf 864793387331960884) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906463915) (lf 1103489672657010736) (lf 15906463915) (lf 15906463915))) (node (node (lf 112710479126669) (lf 3506559) (lf 1044953871544025120) (lf 112710479126669)) (node (lf 97318390243469) (lf 109961632350236) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 9371864826031473524794) (lf 15906480325) (lf 15906480325)) (node (lf 958565) (lf 7453178234893030866952) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 704523) (lf 972885284402790462) (lf 12013756563)) (node (lf 12819308695) (lf 11543150636) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002650) (lf 1117004865827799116) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067201) (lf 828747003226963980) (lf 17249067201) (lf 17249067201))) (node (node (lf 88521223397517) (lf 105558888153099) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325151) (lf 16643981396) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005191840) (lf 1103490769752735756) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211559) (lf 7231817312605183361044) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 972886381230080022) (lf 10000343173)) (node (lf 12013887651) (lf 918828887084204056) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 1144019866924613684) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 1103509465343000646) (lf 7315497005) (lf 7315497005))) (node (node (lf 253963) (lf 112155286503435) (lf 1044953871812460580) (lf 253963)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 900825484228100160) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 828755799051681800) (lf 2023655) (lf 2023655))) (node (node (lf 10470203538) (lf 17046790270) (lf 10470203538) (lf 10470203538)) (node (lf 16711688377) (lf 13690830900) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 119853479051350) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 972867688861040652) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939724) (lf 1117004865827602443) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 15435874404) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304034852) (lf 1103486372243030036) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 6493992585651732906004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3260783) (lf 828755800259641370) (lf 1368199)) (node (lf 10847144907794593103878) (lf 102261292744728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906181) (lf 1144026463994478644) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712428351662) (lf 6051162634893771505672) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433759) (lf 837755296490422283) (lf 1044953871946678310) (lf 1433759)) (node (lf 16040583343) (lf 837755299309240348) (lf 16040583343) (lf 16040583343)) (node (lf 123159128408208) (lf 9372062987713613070400) (lf 123159128408208) (lf 123159128408208)) (node (lf 1007675) (lf 8560172030501967134728) (lf 1007675) (lf 1007675))) (node (node (lf 1261025489527685140) (lf 109960223064116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846779546229620890) (lf 12483067962) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105785658228184424664121374) (lf 1144034160576069722) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293455) (lf 8781415867995595816972) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 136348502523990) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 7527109346167288709164) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 134704671146006) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244351) (lf 7305766418486741418004) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 6125039690877872898070) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 1144050654123114616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 1144008871808499756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1103512761596231716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 3375485) (lf 972874287273082912) (lf 614411)) (node (lf 26941055082509) (lf 1008926169741606936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 139646433263668) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 6124994647185017716744) (lf 2023669) (lf 2023669))) (node (node (lf 1450129) (lf 1138740) (lf 8560181059691454447664) (lf 1450129)) (node (lf 1466531) (lf 981870486714236956) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 1117002666804543560) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358887615) (lf 8559955859918876213260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8043618171440365453450) (lf 102263641784378) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200686117051) (lf 139651399532616) (lf 140200686117051) (lf 140200686117051)) (node (lf 23623114784) (lf 1103490769484300296) (lf 23623114784) (lf 23623114784)) (node (lf 3391773) (lf 1044953870201847820) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3490133) (lf 972874286601994262) (lf 1089541)) (node (lf 6644080675) (lf 13422362648) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 102260353220660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 1103503966308384816) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552835717) (lf 85770966892568) (lf 828755800930730020) (lf 112711552835717)) (node (lf 103915460010125) (lf 119857237147676) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1116994970223018042) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 7231844327605877866504) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 819207) (lf 1044953873557291070) (lf 29138736029715)) (node (lf 16577405079) (lf 112161729380396) (lf 16577405079) (lf 16577405079)) (node (lf 122610379350227) (lf 6711590996) (lf 122610379350227) (lf 122610379350227)) (node (lf 1157564758855778496) (lf 7453178237092054122508) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 103914386186389) (lf 105559827677195) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 819286) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 1103509461450686476) (lf 1892579) (lf 1892579)) (node (lf 3326247) (lf 6051252713483388846100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 8560289131788860375062) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 94564711235608) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1477237857281687560) (lf 981894675969933364) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1957999) (lf 1103503968053215306) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 119852807421963) (lf 855785095410728998) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 918820090991247388) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 105559827841088) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 8560081958509419560968) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1237015) (lf 918828887084204043) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 15033172020) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 1035951066443415638) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 7305658327697637818380) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 119852807913483) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 139653412798566) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 118757188919316) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 7305658332095684329492) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 8781415875692177211418) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 918844280247222296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 6711574580) (lf 14564270217) (lf 14564270217)) (node (lf 202317522370664) (lf 7453115184498247565320) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1187857) (lf 85770967351324) (lf 8560081977201117233194) (lf 1187857)) (node (lf 4362477615) (lf 864776897073512476) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 981894675970031688) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 1044953869933412360) (lf 2105581) (lf 2105581))) (node (node (lf 85231410240267290920763402) (lf 9060401204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 112163071557696) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195679) (lf 1117015860944076896) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 972874285930905612) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 9150422824656682041388) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1103472079396962336) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375425) (lf 8191237155624174780436) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 972888580119150612) (lf 155653)) (node (lf 1318945) (lf 1144034160575987723) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 900814489111822380) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 1103509462792863776) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9740205143287027277830) (lf 3391859) (lf 7453376403172240179226) (lf 9740205143287027277830)) (node (lf 10994520702000933650442) (lf 1144024264971190296) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 126450683002932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 6124985639985762959368) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 972885283060613162) (lf 3288473609)) (node (lf 864788446912544912) (lf 900805694092541980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119860928987282) (lf 981894675970048072) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 6051198665889813790732) (lf 2007229) (lf 2007229))) (node (node (lf 102815008792731) (lf 136348502523956) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 12885721152) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479630) (lf 1144040757645852772) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326231) (lf 7305766414088694906892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3342667) (lf 7305631311597431685142) (lf 1138823)) (node (lf 123708011454621) (lf 864776894657298456) (lf 123708011454621) (lf 123708011454621)) (node (lf 918844288368394372) (lf 981879283478380588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638249672) (lf 134704671277094) (lf 15638249672) (lf 15638249672))) (node (node (lf 1155085) (lf 3506557) (lf 1044936279357980704) (lf 1155085)) (node (lf 11068532857727317475340) (lf 126450683117592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124496039062568972) (lf 864793389747929146) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023635) (lf 7453160220494521352200) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 12886040640) (lf 999907981276201030) (lf 10134659219)) (node (lf 1387172460461703204) (lf 8486484144393913319452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16644833497) (lf 1117004865827668044) (lf 16644833497) (lf 16644833497)) (node (lf 1153061708850118878) (lf 6493929530858903093260) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 15944730714125) (lf 1116994971229945914) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 126457528238156) (lf 140200686117023) (lf 140200686117023)) (node (lf 17248821471) (lf 666609718516678668) (lf 17248821471) (lf 17248821471)) (node (lf 3178785) (lf 7231799298206673846292) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 999900282413105174) (lf 1409392645)) (node (lf 11208532131) (lf 15033171992) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1144016568389681204) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857051963562) (lf 1103509464806129726) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7527046286980976582794) (lf 94560952975371) (lf 972874287541518372) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 7084324429206577840156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 981886980059775034) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 6272631650169745866760) (lf 8523800663) (lf 8523800663))) (node (node (lf 29138736029701) (lf 15435874315) (lf 1071975471724216388) (lf 29138736029701)) (node (lf 16577257623) (lf 11543543852) (lf 16577257623) (lf 16577257623)) (node (lf 122610245001371) (lf 1117012562409111636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7231844329804901122060) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638221) (lf 109960223178824) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 14630551642) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 1103472078591655956) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309867) (lf 7010483405318030360596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3309923) (lf 7453205266386399789082) (lf 1105927)) (node (lf 11074289796) (lf 123151745187864) (lf 11074289796) (lf 11074289796)) (node (lf 13490512009) (lf 1144024264971190324) (lf 13490512009) (lf 13490512009)) (node (lf 17114718439) (lf 134706148081774) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695889) (lf 139647037456408) (lf 999900283486847014) (lf 1695889)) (node (lf 12819243183) (lf 85768618278940) (lf 12819243183) (lf 12819243183)) (node (lf 15101173961) (lf 981890278594658368) (lf 15101173961) (lf 15101173961)) (node (lf 136904835801273) (lf 999900281473581064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777031044682629126) (lf 1116987273641295883) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 1144040757645852758) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 828755799320117260) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 136348770959444) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 918828887084269612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608643271) (lf 1103469879702585366) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 7305703368091958116372) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 5903651740395191353366) (lf 155659)) (node (lf 53328528777233) (lf 1144037459110920203) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734143692867) (lf 918828888695078956) (lf 46734143692867) (lf 46734143692867)) (node (lf 1908841) (lf 1103486373316771876) (lf 1908841) (lf 1908841))) (node (node (lf 900799099506311300) (lf 3424633) (lf 8560199061995336056858) (lf 900799099506311300)) (node (lf 12550791339) (lf 6711574552) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1035947767908483124) (lf 13893214411) (lf 13893214411)) (node (lf 1007715) (lf 7305577260705321746440) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 1144000076319801372) (lf 891813893100847152) (lf 11879456909)) (node (lf 105564995960976) (lf 918820092602056732) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308434414017740820) (lf 1144024264971305032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153055660864929980) (lf 828743704692031500) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120409073885339) (lf 139646432870411) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 13422461000) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1144037465621381278) (lf 1103458883646619656) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162395) (lf 7453376395475658784780) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3457357) (lf 6272631657866327261206) (lf 1204363)) (node (lf 1008911880453079196) (lf 85768618082328) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 1116987273641754668) (lf 1630279) (lf 1630279)) (node (lf 16040960227) (lf 909820591472197674) (lf 16040960227) (lf 16040960227))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 8560172043696106668064) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 10469408796) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980237) (lf 918836584202731578) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 5903651732698609958920) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 688139) (lf 130856380727406) (lf 10403111059)) (node (lf 12416606375) (lf 1035913683048103964) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 981896875664425036) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 8559964867118130970636) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1279038238836817932) (lf 918839882200645643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 15033172052) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821465) (lf 1103475376589717516) (lf 17248821465) (lf 17248821465)) (node (lf 3195173) (lf 8559964871516177481748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 7305793441184017317910) (lf 4630683653)) (node (lf 11476983971) (lf 17046683672) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 981890277923356724) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 892973) (lf 134704671539270) (lf 892973) (lf 892973))) (node (node (lf 385041) (lf 105562176487448) (lf 1044936279626416164) (lf 385041)) (node (lf 3288719403) (lf 8043555121041219354652) (lf 3288719403) (lf 3288719403)) (node (lf 1695943) (lf 1116994970223149114) (lf 1695943) (lf 1695943)) (node (lf 2040055) (lf 828753600028393480) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 16644137080) (lf 1071984269159415912) (lf 83418980732527781374738436)) (node (lf 1107986675349635222) (lf 12482723892) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 999920078253801626) (lf 136347495727188) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3449251) (lf 6272631652368769122316) (lf 3449251) (lf 3449251))) (node (node (lf 6936696433977169445004) (lf 1008918473160097803) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691323553) (lf 15033204832) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 792714906532446228) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506477) (lf 8191075026037589147668) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3457381) (lf 828753601236353050) (lf 581639)) (node (lf 10847144907794593103878) (lf 139646432870424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 1008918473160097844) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 5534653800828964536328) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302663) (lf 774704900767711243) (lf 8191237165519779430438) (lf 1302663)) (node (lf 16040452267) (lf 7527109337371195686940) (lf 16040452267) (lf 16040452267)) (node (lf 123159128408264) (lf 9150593972437638709312) (lf 123159128408264) (lf 123159128408264)) (node (lf 9187586568371679461560) (lf 8560145008904202862600) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 13745439023113) (lf 102258474123275) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844221098) (lf 12482953274) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451415) (lf 9150593986731289870426) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 972870987395973132) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 119852807929867) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 94564711301164) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 1103489670912180246) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 891813891221798932) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 7305604289999667413014) (lf 548883)) (node (lf 53330676293649) (lf 1117019160485757030) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 981879282807242796) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 1103503965503078436) (lf 7047274569) (lf 7047274569))) (node (node (lf 106507) (lf 3539321) (lf 828753601639006240) (lf 106507)) (node (lf 26941055131685) (lf 123151745466392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 1035951066443415604) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 5682272789415183171592) (lf 811059) (lf 811059))) (node (node (lf 1187977) (lf 11543863340) (lf 8191237171017337569328) (lf 1187977)) (node (lf 3557187619) (lf 85768618541084) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 9150566955237920948296) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529086) (lf 7453151215494289850380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6862900449933387776138) (lf 102263641767994) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 13422592072) (lf 12953575611) (lf 12953575611)) (node (lf 193520556818464) (lf 1103472077786349576) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293467) (lf 8191264172823892541452) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3391829) (lf 972867689532129302) (lf 1597587)) (node (lf 1335331) (lf 426008) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 900822184887795764) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878283) (lf 134704671359024) (lf 16040878283) (lf 16040878283))) (node (node (lf 112711552868493) (lf 3539327) (lf 8560289137286418513952) (lf 112711552868493)) (node (lf 130304007577765) (lf 112160655638556) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758931085) (lf 102260353433658) (lf 13758931085) (lf 13758931085)) (node (lf 958549) (lf 6051252706886319079432) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 1138774) (lf 8191237178713918963774) (lf 14161240211)) (node (lf 16577454265) (lf 102266124582956) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844702937114) (lf 1144026463994675276) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249018081) (lf 7010456379322219577356) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638235) (lf 981890277923356683) (lf 103914654638235) (lf 103914654638235)) (node (lf 9371810785588751483038) (lf 17046683732) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 909804098797781004) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 7305604288900155785236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8191246163922941165590) (lf 11074084997)) (node (lf 15235113123) (lf 94563637493784) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 918844280247222324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941709) (lf 1103512763877933126) (lf 1941709) (lf 1941709))) (node (node (lf 385035) (lf 9060384792) (lf 8560289139485441769508) (lf 385035)) (node (lf 3154468903) (lf 837755296490618908) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 918839882737614912) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 972870987127537672) (lf 2039929) (lf 2039929))) (node (node (lf 10000416900) (lf 94561490010123) (lf 10000416900) (lf 10000416900)) (node (lf 16644571321) (lf 688180) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1035947767908483158) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 1144026463994478603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 16643981412) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 1103489670777962516) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 828752501322055700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3285391) (lf 7010528444612839030810) (lf 1630343)) (node (lf 11745419427) (lf 105558753935384) (lf 11745419427) (lf 11745419427)) (node (lf 119310502109321) (lf 5772050484) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976881) (lf 6272523563778688778248) (lf 7449976881) (lf 7449976881))) (node (node (lf 1695903) (lf 864776894657298443) (lf 8560289140584953397286) (lf 1695903)) (node (lf 8781505959783715651750) (lf 9150422815860589019164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159128375440) (lf 918844280918343752) (lf 123159128375440) (lf 123159128375440)) (node (lf 1007725) (lf 972886380290555912) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 112155286732811) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 136351925076026) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 9371981937213971415130) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 828759097855049740) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 136347495612427) (lf 14966595743) (lf 14966595743)) (node (lf 97322144410151951708749891) (lf 837764094328520748) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526567) (lf 1103509462121775126) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277119) (lf 972881983049285652) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 6493974572352735019030) (lf 1138821)) (node (lf 106113677910173) (lf 10469212184) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342723) (lf 94564711579692) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032777) (lf 101166210785318) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155211) (lf 3391869) (lf 855785095008075808) (lf 1155211)) (node (lf 59926672416781) (lf 119853479051288) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 1117019159478976564) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007267) (lf 6493929528659879837704) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 12482723851) (lf 1044953872617766960) (lf 1204243)) (node (lf 1466515) (lf 85768618557468) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 9150620998433449492552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310388959) (lf 8781316788803793485836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043618172539877081226) (lf 102260353220619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 13690896460) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212121) (lf 134704671031304) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440925) (lf 8781695091172493295628) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3539285) (lf 855785094336987158) (lf 872488965)) (node (lf 2886000675) (lf 13690830872) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 981886979388424244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857723248842) (lf 1103509463866605616) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 112711552966797) (lf 85763786211339) (lf 972870989006585892) (lf 112711552966797)) (node (lf 130303739076749) (lf 123155772080156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1144016568389894202) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 7305631303900850290696) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465171) (lf 1106020) (lf 972886384317087812) (lf 29139004465171)) (node (lf 12819259559) (lf 11543412780) (lf 12819259559) (lf 12819259559)) (node (lf 122610379350219) (lf 126450683002964) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 972862191302819852) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 1116998268757737483) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 15435874390) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1103464382010146836) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 6125039689778361270292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 6272613645666841002010) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 1116987273641295896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 1008916274136809524) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 1103509465611436106) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187979) (lf 9060515864) (lf 882806693175001126) (lf 1187979)) (node (lf 7449468967) (lf 85767544537116) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 981890277923536960) (lf 16040845519) (lf 16040845519)) (node (lf 206716307144808) (lf 855785093397463048) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 47830836387863) (lf 94563637493771) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751532957909018) (lf 819252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832738461) (lf 1117015860944044118) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 7453232280287582666764) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 123151745449995) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695649) (lf 139654620758136) (lf 141300197695649) (lf 141300197695649)) (node (lf 56631493189671) (lf 1103503964429336596) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424565) (lf 6494019607249497178132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 7453277323980437848090) (lf 9739988966106397196292)) (node (lf 1400875) (lf 109956800512024) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 126450682986548) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260479536) (lf 972854494452875272) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1140957193) (lf 85767544340491) (lf 882806693443436586) (lf 1140957193)) (node (lf 4362477613) (lf 7527172387765978988572) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 1008916274136907848) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 8560289124092278980616) (lf 2105565) (lf 2105565))) (node (node (lf 85232590831888008332066826) (lf 5771788299) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 12885590080) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862863) (lf 1144037459110953056) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 8560081960708442816524) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8043645201829859950636) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 134702523744288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 8560172037099036901396) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 999917874464931860) (lf 286725)) (node (lf 53328528793629) (lf 123152013983755) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 900814489246040108) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 1103475378200330276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 110510650499205) (lf 3252619) (lf 972886381498515482) (lf 110510650499205)) (node (lf 11745468587) (lf 112155958018072) (lf 11745468587) (lf 11745468587)) (node (lf 12175202411205714526218) (lf 136347495612468) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974947) (lf 6493920521460625080328) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 85768618082315) (lf 972886382572257322) (lf 3288604689)) (node (lf 105564995961004) (lf 8486403079600620503068) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734814781461) (lf 109957874368584) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 6124985642184786214924) (lf 1941725) (lf 1941725))) (node (node (lf 120407194837147) (lf 136347495333899) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244527) (lf 136352327729216) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 1144050653250650212) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408153) (lf 7453340366678639755276) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204359) (lf 3375437) (lf 972865490508840982) (lf 1204359)) (node (lf 123708011454609) (lf 900805692213133336) (lf 123708011454609) (lf 123708011454609)) (node (lf 109964384813188) (lf 9150566939844758159404) (lf 109964384813188) (lf 109964384813188)) (node (lf 136355080093896) (lf 1103509463195516966) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 3539325) (lf 972881983854592032) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 136347495727128) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1495254455082844172) (lf 9150449853951027707962) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2023603) (lf 972859992011096072) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 13422878792) (lf 1071965575314260038) (lf 10403094675)) (node (lf 1387172460461703188) (lf 9150566931048665137180) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16644776136) (lf 1144026463994544204) (lf 16644776136) (lf 16644776136)) (node (lf 1153061708850118846) (lf 7010438364923710062604) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 18143888187405) (lf 1116994970222805003) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 136353133035596) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 1103463281961631756) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 7305586274501646270484) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1044936278686892054) (lf 2483134469)) (node (lf 11476967587) (lf 819224) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 900825483422728244) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941613) (lf 1103490773510832196) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 9060122648) (lf 8560081973902582349860) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 8486484160886587736122) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 6493992579054663139336) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 15436177510) (lf 999917877820375110) (lf 46732801155093)) (node (lf 855785096216887446) (lf 126455380754476) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 120410684874907) (lf 123152013983828) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 7305631306099873546252) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 1117002667811340360) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421857) (lf 126458467762266) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139018789) (lf 1103473178103300116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 7231844334202947633172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3375461) (lf 972865490777276442) (lf 73735)) (node (lf 94569074278532) (lf 6711312408) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 112155823800372) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911055) (lf 1103509466953613406) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 10470088732) (lf 1044936279760633894) (lf 1302667)) (node (lf 16040468655) (lf 1116978477548339228) (lf 16040468655) (lf 16040468655)) (node (lf 13758963857) (lf 8486484164185122619456) (lf 13758963857) (lf 13758963857)) (node (lf 9445854497302812360920) (lf 1044936277747367944) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671546515) (lf 1116987274916986924) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 109963645616186) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1144050653250650198) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 7010528436916257636364) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 139647037456468) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 94563637559340) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643239) (lf 720658412006014998) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 972874286467776532) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 6272586621870053474326) (lf 286731)) (node (lf 53330676293661) (lf 136347495727115) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 9150503889449974857772) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047274597) (lf 1103489671851704356) (lf 7047274597) (lf 7047274597))) (node (node (lf 109960357789828) (lf 3449251) (lf 1044953871141371930) (lf 109960357789828)) (node (lf 12550758563) (lf 136347495596056) (lf 12550758563) (lf 12550758563)) (node (lf 120410282221763) (lf 1117012562409111604) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 972858892499451912) (lf 1007699) (lf 1007699))) (node (node (lf 1187981) (lf 1144000075715018763) (lf 118759605272624) (lf 1187981)) (node (lf 105564995944592) (lf 9371864809538799108124) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531287650685190164) (lf 8265123239698251857992) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 864793392096739386) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732696719620923932718) (lf 13422477384) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1144036915530023070) (lf 1103463281693196296) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 8560181039900245147660) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490125) (lf 6493992586751244533782) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1116978477548142616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47833655337027) (lf 9150620983040286703660) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040960203) (lf 1103509463463952426) (lf 16040960203) (lf 16040960203))) (node (node (lf 86321394720901) (lf 3441023) (lf 972886381901168672) (lf 86321394720901)) (node (lf 95119232770189) (lf 102265050841116) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8043699252721969889338) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 6272586614173472079880) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 1138772) (lf 1044957171689521246) (lf 12013723795)) (node (lf 12416606359) (lf 1144000075715608604) (lf 12416606359) (lf 12416606359)) (node (lf 52232909840411) (lf 1008918473428697164) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067257) (lf 8781325796003048243212) (lf 17249067257) (lf 17249067257))) (node (node (lf 1279039888305586188) (lf 105562176651328) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551866527) (lf 819284) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272225) (lf 1103478675124649996) (lf 15101272225) (lf 15101272225)) (node (lf 3227941) (lf 5903651739295679725588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 972885281718435862) (lf 4630814725)) (node (lf 12013854883) (lf 94561490010136) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 105559827677236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 999907976779907142) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 105557411430411) (lf 972885282657959972) (lf 647185)) (node (lf 3288719399) (lf 8264916049926136627228) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 1144016568390025274) (lf 1827023) (lf 1827023)) (node (lf 17114783975) (lf 972868788104249352) (lf 17114783975) (lf 17114783975))) (node (node (lf 85771907383428) (lf 17046757502) (lf 8781695136252470034526) (lf 85771907383428)) (node (lf 1107989974287171734) (lf 12885426228) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 990912328639266970) (lf 139646433263700) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3482023) (lf 828752500785184780) (lf 3482023) (lf 3482023))) (node (node (lf 8117288054694580748428) (lf 112156897542155) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197744817) (lf 126458870415456) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678058756990325784612) (lf 134702523645972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522861) (lf 8560009907512451268628) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3506533) (lf 7453232287984164061210) (lf 1122439)) (node (lf 1324114368157466630) (lf 900822184887795736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15638012101) (lf 112156897542196) (lf 15638012101) (lf 15638012101)) (node (lf 140203773452495) (lf 5682227753418909384712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 85770967089180) (lf 972886382303821862) (lf 1433735)) (node (lf 12819226791) (lf 837755298235498524) (lf 12819226791) (lf 12819226791)) (node (lf 1008919579920498832) (lf 1035933474257403968) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1040507) (lf 972885280778911752) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 105562176487476) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844221082) (lf 119859250413626) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451407) (lf 1035947767908565082) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 8191120057635816423436) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 123151745466379) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 1116987273641361452) (lf 6644342851) (lf 6644342851)) (node (lf 135805324288167) (lf 1103490770423824406) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 118759605043220) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 7453178242589612261398) (lf 548899)) (node (lf 87045020344130017658339344) (lf 1144050653854679160) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 94564711563308) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 1103509463061299236) (lf 8121032805) (lf 8121032805))) (node (node (lf 221195) (lf 3187075) (lf 7305658338692754096160) (lf 221195)) (node (lf 26941055131661) (lf 6711590936) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 126450683117620) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 5903633718300100444168) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1105972) (lf 8560172052492199690288) (lf 11879587985)) (node (lf 3557187603) (lf 1116978477548601372) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907527) (lf 1008916274405441608) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093884496544902398014) (lf 972858892767887372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043492070650799079562) (lf 102260219002891) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 126457259802696) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818464) (lf 134702523547656) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326235) (lf 8560199054298754662412) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3424597) (lf 828753600967917590) (lf 1597603)) (node (lf 2617548835) (lf 12482723864) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 918836583665713204) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878251) (lf 118759067967536) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293049477) (lf 9059893259) (lf 8781695102167609573408) (lf 95118293049477)) (node (lf 103915728511117) (lf 10469670940) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738445) (lf 981886979388637242) (lf 14832738445) (lf 14832738445)) (node (lf 958517) (lf 6493974564656153624584) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 8560172060188781084734) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 105564659515436) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388194831515674) (lf 9150621000632472748108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018049) (lf 7231817308207136849932) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682651) (lf 981890281211904064) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 14630469718) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 134704671064076) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 7453178241490100633620) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 999917874599149590) (lf 13221568645)) (node (lf 1351717) (lf 94563771711512) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 109956800512052) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 134704671572042) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 5637341195) (lf 828755801064947750) (lf 647199)) (node (lf 4228243499) (lf 864776894657495068) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 918839883811356736) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 828759097586614280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 837764092583575563) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 704564) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1117012562409111638) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 6272640659568023879692) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615890572) (lf 9060401236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 17046683748) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 909808496441638932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 972867689397911572) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3309935) (lf 7305676349792728727578) (lf 1122313)) (node (lf 15503515811) (lf 981890277923356696) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 119852807913524) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 6493884492663606050824) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695919) (lf 900805696709787676) (lf 828759099868315690) (lf 1695919)) (node (lf 1450033) (lf 864776895999770652) (lf 1450033) (lf 1450033)) (node (lf 123158994157712) (lf 918844281857867848) (lf 123158994157712) (lf 123158994157712)) (node (lf 208915397509228) (lf 8560181037701221892104) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 50031738724379) (lf 9060384820) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 139650460008506) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 9372063002007264231514) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 7231916387398939181068) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 139647037456470) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8043618180232095678508) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 765696607303057434) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 8560145015501272629268) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 828750302432985110) (lf 1204357)) (node (lf 123705863954589) (lf 774704900767711256) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342661) (lf 1116987273641639980) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 134702523793446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 3416479) (lf 882806692772347936) (lf 1269899)) (node (lf 59926403915789) (lf 1144034160575987736) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1144050653250650164) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 828744803935240200) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 12483387450) (lf 8560289146082511536176) (lf 1543675923)) (node (lf 12550824099) (lf 1035913683047989276) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 112155958083660) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310388927) (lf 5903633720499123699724) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1286173) (lf 981886979388424203) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 13690912844) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 999873891919446024) (lf 15101321437) (lf 15101321437)) (node (lf 3473693) (lf 5903633724897170210836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 882806692101259286) (lf 1409359877)) (node (lf 3422871587) (lf 688152) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 102261292744756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723248810) (lf 134703329247300) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 6346382602072256233604) (lf 1105944) (lf 8560054952304818077732) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 10469802012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 102261292974138) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 972865489569316872) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 819211) (lf 972888583340376132) (lf 46732801122323)) (node (lf 12819259543) (lf 11543429164) (lf 12819259543) (lf 12819259543)) (node (lf 122610379350171) (lf 136347495612500) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 8191048000041778364428) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1116998270033264704) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 16643981398) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1103466581033435156) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 6272613642368306118676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 94569074278532) (lf 102258474123288) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 109957874253876) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523735119) (lf 134705074339934) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187975) (lf 126452897726488) (lf 891813892429758502) (lf 1187975)) (node (lf 7449600047) (lf 85767678754844) (lf 7449600047) (lf 7449600047)) (node (lf 13893214409) (lf 105559827857472) (lf 13893214409) (lf 13893214409)) (node (lf 141303956185305) (lf 882806691161735176) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256524826167014998022) (lf 981879282806915083) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 15435874356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 1144037459110920278) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560036924712169029644) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 6711574539) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 837764092583641132) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 1103509461987557396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 828755799856988180) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 909828290133966874) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 981894675969933336) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906121) (lf 136347495596084) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317522370608) (lf 5534689829625983565832) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 2214731789) (lf 85770967367708) (lf 891813892698193962) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 900805693018800156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 109957874352200) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 5534689831825006821388) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897477251082) (lf 119852807651339) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 12885606464) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 882806691430170636) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 119853479051275) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8265006130714777223212) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 909815093511405600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 972886381095862292) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3359043) (lf 1044953870738718740) (lf 548869)) (node (lf 35736342732825) (lf 1117015860944044043) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 900814490185564204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266164902) (lf 1103478676735262756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79174032212100) (lf 3375481) (lf 972888580521803802) (lf 79174032212100)) (node (lf 11611234467) (lf 112156897542168) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500821782538) (lf 139646433148980) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 1116978477548142603) (lf 1044953872215113770) (lf 9731940489)) (node (lf 97318457409680) (lf 9150485866255372320796) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531287650685304900) (lf 1035937872303800392) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1941693) (lf 6272559594774731063308) (lf 1941693) (lf 1941693))) (node (node (lf 102814874558611) (lf 136348770959412) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956091) (lf 139650862661696) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479582) (lf 9372063008604333998182) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424537) (lf 8191210129628363997196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335431) (lf 3391821) (lf 8191075027137100775446) (lf 1335431)) (node (lf 864779649745649808) (lf 85767544340504) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112163408068740) (lf 1008900881242652716) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355080093896) (lf 1103512761730449446) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 8560145022098342395936) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 139646433263640) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 900822185693216826) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 8191029983444245594120) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 13690830859) (lf 122060287705182) (lf 12013707411)) (node (lf 1387172460461588500) (lf 1008892085149630492) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007624) (lf 112156897624140) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153061708849987774) (lf 7453160222693544607756) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1279039888305635348) (lf 1144016568994218042) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325087) (lf 704596) (lf 12819325087) (lf 12819325087)) (node (lf 15101305049) (lf 666609718919331852) (lf 15101305049) (lf 15101305049)) (node (lf 3244321) (lf 972859992816402452) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 7305766419586253045782) (lf 4630618117)) (node (lf 12013838499) (lf 15435874328) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 918839882200645684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893029) (lf 134704671522884) (lf 893029) (lf 893029))) (node (node (lf 139275) (lf 102263641554968) (lf 882806693040783396) (lf 139275)) (node (lf 8707709976289488437388) (lf 7527046286976412385308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 9150566947541339553850) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 828752500516749320) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801187861) (lf 16644104312) (lf 1044953874094161990) (lf 46732801187861)) (node (lf 1107989974287270054) (lf 136350985551916) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 999920078253867210) (lf 1117015860944044116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293443) (lf 7453205258689818394636) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 112155823800331) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 136354072559706) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 1103475377126588436) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440941) (lf 7305631310497920057364) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3391845) (lf 7453223280784909303834) (lf 188423)) (node (lf 11544076420) (lf 126450682724376) (lf 11544076420) (lf 11544076420)) (node (lf 119310502125705) (lf 112155958018100) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 1103512766159634536) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 10469212171) (lf 1071957877524906022) (lf 1433739)) (node (lf 11745452199) (lf 1144000075715215388) (lf 11745452199) (lf 11745452199)) (node (lf 15101173905) (lf 9150566950839874437184) (lf 15101173905) (lf 15101173905)) (node (lf 9445854497302812360888) (lf 1071957875511640072) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86871553228934) (lf 1144008871808172043) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 1008926170010091610) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 7305676342096147333132) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 139646433132555) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 94563771777068) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 1103472078725873686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 8560081965106489327636) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 828747003898052630) (lf 548875)) (node (lf 53328528744465) (lf 139647037456484) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 1103490771363348516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 109960827576454) (lf 3473785) (lf 828752502127362080) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 139646433132568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1144034160575987764) (lf 13758980291) (lf 13758980291)) (node (lf 1007667) (lf 8191020976244990836744) (lf 1007667) (lf 1007667))) (node (node (lf 10805715081) (lf 11543830572) (lf 1044936280431722544) (lf 10805715081)) (node (lf 1466419) (lf 85767679016988) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 981894676641169480) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 7231790286609372577804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 864793387331960843) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732696719620923834398) (lf 119860189937736) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843297) (lf 1103464381204840456) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 8781541968785162420236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3539277) (lf 828752501456273430) (lf 1597579)) (node (lf 1008911880453079184) (lf 1144000075715018776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47834058006599) (lf 9372062976718496792620) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960171) (lf 134702523875376) (lf 16040960171) (lf 16040960171))) (node (node (lf 95118293082253) (lf 3473791) (lf 999917875270238240) (lf 95118293082253)) (node (lf 103915728511141) (lf 105563585773596) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738501) (lf 918836585276473402) (lf 14832738501) (lf 14832738501)) (node (lf 991349) (lf 828747002958528520) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 1106006) (lf 1071978769453793374) (lf 14161207443)) (node (lf 12819308711) (lf 9372062967922403770396) (lf 12819308711) (lf 12819308711)) (node (lf 12765696389844703002698) (lf 9150593979034708475980) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067233) (lf 6272586616372495335436) (lf 17249067233) (lf 17249067233))) (node (node (lf 88521223397525) (lf 105558753935371) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 15435874388) (lf 17114325167) (lf 17114325167)) (node (lf 17248821409) (lf 134702523580428) (lf 17248821409) (lf 17248821409)) (node (lf 3162407) (lf 6272586620770541846548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 8560172038198548529174) (lf 9463472261)) (node (lf 15235080355) (lf 864785690750451736) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1035933474257109044) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1103503967784779846) (lf 7315693613) (lf 7315693613))) (node (node (lf 90119) (lf 109960223064088) (lf 972886382169604132) (lf 90119)) (node (lf 4228259887) (lf 774704904525938716) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 9372062984415078187066) (lf 1958095) (lf 1958095)) (node (lf 2089207) (lf 6494019600652427411464) (lf 2089207) (lf 2089207))) (node (node (lf 85771907383428) (lf 17046683659) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989973884518550) (lf 13422362676) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 999919527894007962) (lf 1144050653250650196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939732) (lf 112159514984524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744801) (lf 136354475212896) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076771388835266596) (lf 101165002874900) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 6272631656766815633428) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3457383) (lf 6494019610548032061466) (lf 1237127)) (node (lf 1324114368627269638) (lf 102260219002904) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13490495625) (lf 1117004865827602484) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 5903588682303826657288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 85765396856843) (lf 999917875672891430) (lf 1695879)) (node (lf 16040452263) (lf 8043618171436002656284) (lf 16040452263) (lf 16040452263)) (node (lf 113263389507728) (lf 1144019866924908608) (lf 113263389507728) (lf 113263389507728)) (node (lf 1007707) (lf 8191237149027105013768) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 105557411659787) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844155546) (lf 123157785346106) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 1117012562409193562) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 8560054939110678544396) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 9060515926) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1144008871808237612) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 909809595953266710) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211583) (lf 999900282278887444) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 6051252714582900473878) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1144050653250650123) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 1116987273641623596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258185) (lf 1044925281758674980) (lf 7047258185) (lf 7047258185))) (node (node (lf 352267) (lf 3219847) (lf 972870988738150432) (lf 352267)) (node (lf 24741897609229) (lf 139646433148952) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 136347495727156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111830139851395718072385586) (lf 6051207670890045292552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319057) (lf 425995) (lf 972886382974910512) (lf 1319057)) (node (lf 1532083) (lf 1144000075715477532) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 1035937872303915080) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887647) (lf 8191020978444014092300) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8043618172539944263818) (lf 102263910203450) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 136352864600136) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818464) (lf 1103489669972656136) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375389) (lf 8781559983183671934988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 6494019608349008805910) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 12885426200) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 102260219002932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 999895882152001584) (lf 16040681643) (lf 16040681643))) (node (node (lf 112710479093893) (lf 9060122635) (lf 828753601907441700) (lf 112710479093893)) (node (lf 130304007577741) (lf 10469687324) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 102261292957754) (lf 15906480269) (lf 15906480269)) (node (lf 2040053) (lf 828750301493461000) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 15033171979) (lf 972886383914434622) (lf 1220629)) (node (lf 16577405095) (lf 109962706092076) (lf 16577405095) (lf 16577405095)) (node (lf 104576584825607806998102042) (lf 9372062994310682837068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248821441) (lf 7305604284502109274124) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 1008911876090232843) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 15033172054) (lf 35738356162593) (lf 35738356162593)) (node (lf 13060754226330580041762) (lf 999876090942701580) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3309863) (lf 972862191839690772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1044953870872936470) (lf 10000375941)) (node (lf 55528894341157) (lf 1008900880973791256) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 109956934729780) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 999910175803162698) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 9060401176) (lf 828759099599880230) (lf 647215)) (node (lf 7449468971) (lf 900805692213329948) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 9371864829330008408128) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 972874285662470152) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10470203524) (lf 864785690750451723) (lf 10470203524) (lf 10470203524)) (node (lf 34638576050203) (lf 14630469684) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 123152013983830) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 828753600296828940) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 5772050443) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 136354877866086) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 134704671129620) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 828753600833699860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 7453250302382673575962) (lf 40133852209157)) (node (lf 15503581351) (lf 105559827677208) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 123151745450036) (lf 15638143177) (lf 15638143177)) (node (lf 7315726385) (lf 828739306377019400) (lf 7315726385) (lf 7315726385))) (node (node (lf 7600842271574581133446) (lf 918820090991050763) (lf 972874287944171562) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 8043645193033766928412) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 8486421118188385828936) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 999917873659625480) (lf 2105589) (lf 2105589))) (node (node (lf 50031738740763) (lf 5637570571) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 109964048269376) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862875) (lf 1035951066443448416) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 7453277316283856453644) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 139646433148939) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 837764095402262572) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 909811795379175450) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 972885281584218132) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 7010483406417541988374) (lf 1335429)) (node (lf 106113677893777) (lf 85765396856856) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163609419970) (lf 1144008871808516140) (lf 112163609419970) (lf 112163609419970)) (node (lf 136355080093896) (lf 101166210834470) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1400971) (lf 3441021) (lf 891813892027105312) (lf 1400971)) (node (lf 11068532859376786292772) (lf 123152013983768) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1495254455082893380) (lf 7527136375461634375738) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2007219) (lf 7231799291609604079624) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 12886007872) (lf 118760410644548) (lf 1812111379)) (node (lf 12550824083) (lf 1116978477548617756) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 112156897607756) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310257855) (lf 6051207673089068548108) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888236565) (lf 1008908580172857402) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 119860458373196) (lf 17114341567) (lf 17114341567)) (node (lf 15101321433) (lf 1103503963624030216) (lf 15101321433) (lf 15101321433)) (node (lf 3490077) (lf 6493929535256949604372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 891813891356016662) (lf 2483101701)) (node (lf 6644097059) (lf 704536) (lf 6644097059) (lf 6644097059)) (node (lf 113812943986883) (lf 1035930175722176564) (lf 113812943986883) (lf 113812943986883)) (node (lf 130857723052202) (lf 16443441336) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7526974222789667537028) (lf 196619) (lf 828759099465662500) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 136349911810076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1116994970223034426) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 8191075019440519381000) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 1138788) (lf 999917877686157380) (lf 29139004497941)) (node (lf 12819161239) (lf 119858310889516) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066955) (lf 119853479051348) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 8781343810401557757964) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 1144019866924613643) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 17046683734) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 1103469879568367636) (lf 1859779) (lf 1859779)) (node (lf 3244331) (lf 6493974571253223391252) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 7231844337501482516506) (lf 13221666949)) (node (lf 11544076450) (lf 109955995041816) (lf 11544076450) (lf 11544076450)) (node (lf 14564270279) (lf 1035937872303685684) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 134705745428584) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302673) (lf 136348502523928) (lf 909828290939273254) (lf 1302673)) (node (lf 11879702699) (lf 981870486713958428) (lf 11879702699) (lf 11879702699)) (node (lf 15101190349) (lf 1116998268757917760) (lf 15101190349) (lf 15101190349)) (node (lf 141303956185273) (lf 891813890416492552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84023517438318590189256710) (lf 1008900880973791243) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 16643981364) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 136347495727190) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 8781397853597086302220) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 136348502523988) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 864785690750517292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798918) (lf 1103512760522489876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 972870987932844052) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3539313) (lf 999900282681540634) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 109957874253848) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262138234951729288) (lf 139646433132596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 202317388120112) (lf 5682263782215928414216) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 3288473613) (lf 85767678558219) (lf 909828291207708714) (lf 3288473613)) (node (lf 106114751783085) (lf 900805693153017884) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1035937872303784008) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 5682263784414951669772) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 6711312395) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 119859653066816) (lf 12684992669) (lf 12684992669)) (node (lf 140202699612367) (lf 9372063005305799114848) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 891813890684928012) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1117012562409111563) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 9150449846254446313516) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 134704671227936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 8191246162823429537812) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p34105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe42133c26704d5220e44e88830d2d1ede1c1834e8ecb029c3b287b6a56f16b495ac45f09e54ace032803f00f54ac60b68101059a4842957c0650082115c03e52ad83ae037c078870f071e0ed4185521180ca48ac42987b704d200440029210a45701943ad87812455487690e826ea55721cc3f952a981e20c2a953c2e3068d1f0e42987c2a54b01bc0b381fb068d4a8e091929ea54303d4279529f80de07f40b3529d828204fc61b529583c6025494a480b910a202a94dc2450585205e3fb8816a5330f1c18552978246054a94ac38b02f24a4e3fa88530f251ebe3d780d8a5230164156928f848a09723b5c76b01b14a361eb8352a51749941df528982160c0a943d24d04294a1619783e2a5071d5c3b152818242057213fc35704fd49fe27e855f0a6149f62af8d7aa4f707dc17183b2a4df03c49375279812e09fa92fc6af24bd49de09281d4a4eb0e1c1dc527391561f9644e87e4a4e3019408081db042a05743be87a68f8321cc3e0526f81be0c2a931c10b24c549b608a830a888b01cc26583f5088949ae02e8152a4d31f0c3b2c8530ec9499e08582b10605499644587fca4c70ac418346d78dae498637a8889113a226a36cc6af09f61b6292fc6bb0dad49764558847913a211a92dc46109dd222e446888a8ee31dc406c48439086217c4584833913a20ca92cc6b506220c9292bc22307c51c5636185650e2949561888322914f22a445391f0a4a704849235251899e03da3a4c1070e91493e140873f81b21cfc3de47bb912a1eea8d7c053235d09c611d85dd04e11ece44287b2a49b1e9c3abc8850ead49060349240a497019c0ae524982da0852923c06701b2487c0b147e391521f8a922c1170b5a08ba921c6b5064647bc36b5241807a01ea3b0c8970ec1459e34b86f522ce220291fc7510e2921968ac8864a47b1ec491dc8970f79487690e87b2a473088c1f2522f80d248ba90cc1d90342036405487af8ed222543af47498136013c05e473b8f5e1edc39d87490ea6205490c52378eda03623a1c0d90ed21db439d87430ea6204490cd21900fd48d606c84390eda48ce4428810a4631edc4298814a45f08ec135522d87de145c21e522b80f6000c0ae5229814e0bf43b087d1912e1f42043c051010d489e0509225899203da911d21f01b1488690d80d88efb22143be521f8efa4876442876ca4371dbc2f5815c8fab1d243ea5219800e10e23bcc8950ef1480e03d80d924061d4a90bc8730f21483690687ae904307840ae480d912a1eba3c6c8970f191d1644a880c8e7f225c3b5400982f61e343c8873f0e8a1dac41080d90012120a90ac79110e62082909c7a3042d065e04e81968eff1dfc43987b4a423057403d920f8ef2483644a87528eeb1e9444b8774a4171d243db5209809e021a133c7b701b21d243b8425f84be007c133419b813a066a903c23b04d1066e095819aa40b0bf406c87cf240722543b4408d80da0232900c07105da090c13c487b8cf61d363a6887aa3ff456c36a51fd804200d412e446f80aa11ba8fdc7130ea3229c3a8889991321bd28fcc09d033547de07983b2a3af475c3f151c3849a093c356474f86fa156c8e146d98a1220e436c874f112147d61048592a3e705d40d351f18d761f6a8f7c8890fb322743ec51ed85ea0ee28f5c6b309f214228f4c1ff0766479e07a858aa3b31bd42ca91d91135479636586b70e6a0d4437451e390ba1d3c40083ba848f091c01b51e18422164a8efc5930d6613e442d88350a11477610883baa3b720cc8ecc89d10b11f6e37687148e971f6c1dd874b0ff9475e45487d6a3ab0c94124c6f504921f6a8e9c6af0db147463cd8835911a20d2422c84511521e5a8e7c6c70e491e263a7878884c3017413051cd909a217c3f551cb906247264548844907b22a441e51c78f36471644687daa387087c05881d0a2db1a6c8b651c186fa1c2a8dfc2e9051d46f637687110cf2229c4548876a377164427ac88b111a216a275c4eb01c613d28dcc72d0dcd46de35984f90a0d46d600e8033084146ce1cc836ca36301b40888086a35f01b423e808ca2ef0ff48bb51ad86ee0dc28d5c0df01c616128d4c731234f0dec38551a581c603cc11451a380e611128d0c8130bd721cc3bf45e38bc617ac356519f81d203bc01b519d8c8e1ac42e8919b8dea21a4124c88d113d091e12382490d59466603984d10889465e3638582a32b01cc37286c908990226036811708f202228c9c4db01ed46460948502a31f13348c6c1f30b09462e36486eaa31300cc0aa423180da021a115c23101be08aa8c3c06d08f6022a8c2c6b70d8e1ba28c1c5a523031334279517f822a45f61eb830aa2f71b1c366861ea2f30b9433851778142134424b45af8b5e16a438545a38b461674385517581420fdc8ba4587899601cc22d83f5088d160e2c380f30b0511be036811308de02228bac4a70992125a8b9c6f50772226c44e87faa2e3195c34e916f8ab60dfc385516d86fa45ae2ad870aa2d31bd44229167915222628b2c24b051d458e35786d70b962224433c89d10cd0a7e14f91618dea1f2443e88a0a2bf1aac35181f503ee0d228aec1290266073a270c4e109d203da8adc88722b322a445351578d5e1afc36c5155826606528a9c64b05f619fa8a8c6ef0abe13f4297449f8c92127a8a7c2fb0c960a7a36ac6af0da9) (ReplayFast.packedGroup 6 0x136c9a4535789ae11328c9c2f123254d5626b844aa6a748c421d53518eee1d8a9a7c1fb24394d369268216a697135c8d153498e424cca9a3c03102a54b3e14b92cea68b0c441ac534388e602329a0cf8b0bb23e5299fc03504c54cf626591a2a6771dfc13542b985760ae43855339821a072425a80bea66f1b8c29253358a2e058a909c81b24254cce1788670a663009c12e532f80fe483496d532d8ea62034134532b80a608c2994c4b701814c9e32a82be8583136407b42bd85821c1c15e53258c8e217a38cc2f10e320eca991c6530e154c860188264a63f00c40aa52f58ef24822977c10d096603023e1c7c305014b7632a82c2a59f011411b80a724d20a02965c11704514b26965807ea5871bd495fc80307750fee1fd83f90d59461603d920f10411efe39691848f5b1eb43df47518ea21c4295dc10f256301441185253910248fe42e8590915303fc0228299115148b608b84eca45320b4440521d8246059a90cc465089548260b68820869b015c94b4345868a1a941a6519584de48c421c4009813200228c4c021231122a604992288ecb024c3b248a581264bba133c06904cd228e034921c91431bb491f489f81fa486244ec099257d226e16692c88e7701ac39d427f812e09fa44bc09925b9225616c925284e301ac138488d897e48b2442c6b7232905760ed815c90fb0444904487580e64bd2437c1db258521ae0ed92b090d3024c967407f80ca01fa03dc06500f50206032808080fb019403e408380ca020a29bc6ef0a6d14ce37785328a5f1bbc29745cd8d6217322e7c6b10b9d05e604a817884d301a413440ab812602aa140c097050105ee04a817a82ff02540bf443980d610e2053c093014d121604c8484886f01ac21b443d80d610f221dc06b087505f604a817c84db01a4136426b80d209aa137c06904dd058e033816282bf019c0af416180ce0582241c0990905121e04c84868153024c05443258d6a0c92193c6b5064d1436359850c8a171acc28545098d661422191c6b506450a0e04b82828913026424447118dda1c421acc6f106b114d637785348a631bbc298435f8de20d7a1aec6f106b90d6e378835a8db71abc36d45078d66141a389c6ed0e25174635885d08b931ac42e445cb8d62172a043c06f010d210644688408f0f22343c34863911a21a242fc89d10c5209e44e88268f8b22743e24799913a1e623a0c8850e811eb644287ac8eef22143bb481b912a4aea402c8951035200e40288028fdb20143f647e1900a1f823e6c8050f991e8640287a090bb217c42e484d90be213241cc85f107120b642f882c8f3f217c3cf485590fa21ba415c87d1055206643e881890a721f4435469791521a5a1f9c8a907e51fde3fb88548b6f214c2db487390a621d2428c87310a11ea643987a88e7b225c39e4809912e20223d5c8970f551bd645286f49103228c37a486391361bd2403c8a10de91d1e44f86f48d2f220434b45b790c616da1f9c80707e5005e3a380168e831d0400b473d8e7a005a943c10100ca4a1a98ec35703c60b541c552db80d24b6a410c12100ce208298bc1d9262d4b7e26592dea4ab1ad492a527f8dde49fa38ac6ed0e2946fe04f91bea3731adc8dc518b8d6e462a8c1c1172305125e0508496818b026c06240c18136030213cc07104f10a3e04f828ea2cb027c8b246e58d6e1b92223c073088d023e036808e817f026c05f40bd813602f2061c09b0185059e0378166811701b404546e78d6e1b9a375c6b70dd51ba635b86e8a2ab02748aa4195813a06520c9c09d0325066604e8198889301cc224444b80e6112a8ccc3fd23314c6e397870aa6330bc49285287a50e01ea98bc095023e067c0bc53158b7e00da989c4b309dd1f2643e87c8a483040c92041cd8d3619020e5c1cd0e12072a3e8c2cf020a0edc17e47bd8fa21ef2988c04f020e08c2940c1e300d24a028c7c5a5231d1e462d6822a8ad302543c843918ad615a41c8530f837e015c0ab530d83e61684114530b8b4208aa226c07308991e460bf879105054c263718526a60f1684982c1f30b151f068d2858a8f231f043c85303822e13ba980d22b0feb214c3fa48238fee208a903c05323611e2e44a878a8ecb0b3407f9207052a1d9297fc09301fe0a6402280a682bb04740b4815ca5fb0b1497dc10b06154be604e81f925e54bde0f780f68edf037c071858c8e7f1cfc14140d98ede036297ac119099603da979c11925e3133407b52ef8f5e02aa976c0f70056059a975c2e50615486e03280d900ca486a974c3b704294b9e3878bd8a5cb2cd4599838716914b8e04b9246a57b046c95e52e18e8a1d4a43fc87f100a200c1df52df80e211842f7844aa5bb0fbc24452db85a6481a96cc119243d4b5e407881d912e207290fc09f05be03da3b4c06501b21da444a875300fe0014133481181b2487c0af476d81b21da43b68895110a1d4c408807d000e10da96ac07105c203da929c1e3012a494a969c0e301ea0c1a968c4db0b194b3e01d80aaa43b487406c52cd81c60c2a965c7570f7d4afe08184bd257d4b2608184c30bb24afa963c0d90eda1d5c03f52c58b5a13ca3b9c77301b14b0e032816d02bd4b0606f80f1060d4afe22a874380ca1d0a3f9c0d90ede21cc3f9838a872303643b788730fe60e4295ec517248d49c60b69270a5771da406c52b986ae)) (q (ReplayFast.packedGroup 6 0x1c92484c987028e2422a86c2991ec5459e2d986b122cd542e8ac8712aa07028404d802f0036194ca8155099072141aa83c09b0056006c04e815303a553d62a894f4aa0b22243ec9258aa0712e42718424aa030c94a7fc7e11126474aa7ec09b013e535415e47dd90a61f72a79c37d01360274a7954fb8c2a24faa1ed43d0de953e61249254a9ef22243ec9254a9eb028404e85770a953ebe04f8faf29ea06840d18fbca9eb3ebc04d809f1e0e067c7a054f38ab2088c0e854f1828a0c94a7494ef89f61422a76c50929d70c94a74c7e11075539e04d802b003602740a981caa9cb00ec03d54e38e621c9aa70c8070e9a19e2a6fc37b29bb026c00d809f005a536e13182c490f721ec40354d9900e214c2e44faf8136027c04e8f2f20b606947d754d78586039c06d830aa79f12f49e754d5803600b413154d3900e1d3433e49cf8c92191c4e745b78de2217a00bc5b7002d53463248880a99f0c448ea54cd8ac214c2a65c03b00fa4a0c43454c981ce036c18354c78e9a201aa0bd4170e8d5316a1a8506a9871abc36a88892983219c42f868b0b953d260d18f48a97f0b9c1258278a97b4abca5dd20f249552e617094aea96f2eb45cd841117150a7635a87d910be0a7419354b584a2094c35654b3908e21642c954b1812e0b2c3b854af848609e2a56d43706fe02faa55c58b2953037c27854a7897a0fbc21e92d7a5ae1222a52c11909e1528e08a83d70605528626083ef0bba10f2a4fc1211021527604c84bf1035526e16c81eb246d526602b810b05520302a4bc1f7292b0d9c0c954938d821c4aa48c1f101ed523e1eb8304a91b0454a45c1f301ed52262d68520a90f1364225548585be0c1aa41c4cb09dd520616f82a7048a0a3aa27c647289d229e4538886a8ff13ec298547d85f645caa3dc67b0e9a223a9dcd3b9086d497692e8530a8f314b4241547783c204840bc547590ba2202a39c09f05d203daa38d17728df194c31e546d823a048477f546b826247e2a34c73d0ea920460338810a8cf0184131546580c200daa31c72f0e4516ee2dd86d10d5949e6180837b0cae02cc16147bd85960bf43de9278a8c30b2c11b82930501517e26285d5087150fe268943ea447076c9118160a8bb0e0c13d836a861b042c0604305861a0384182545ba38a1ff2a2cc393062e0daaa2bc55b01760752a2acb5f28a718545ad54519062456438853e387064f8aa27c5b30b9522b627c88aca89b1594a25c7150b26512642e88b0915b1c5428488351159055e39a870a82a3055c00e8150a88f191c44c544585123cbaa21c6b3100d510608684f0a87f0ff4223543d8f4206aaa1dc6550e1510a635a8806883f107c0108428a873201c3a6867ea86f0434060543590722202a19c5610b2550c641988670b921a44283542f882a128a29bc56b0a6d50b61c3835ca857024c04b82a0a85319249f554278fce471492c5425851246b2a0dd41b0a11508e1c1836ca7ff154c9ff541d8aaa5072a10c79f1101507e42c8590a83b062c2a445338ac214caa0dc8391122474aa0cc09501324f7c27d8849282f20d4284435f8d2a0d7aa0ac6bb23a5504e17483b2a82308442cc540f8c921282a06c509026e07541018598a8171a8c2a3540986ee1c2aa03c6bf23a6501693283baa807088410e80f685430bec1505401828e06aa9ffc4910a8d4ff61c183baa7f71f8c3cb53f9851218f29fbc84d0a694fd637a868323a54fce44c83110fc60d7a9f8c28906d54fbe415884aa7db0c441af53eb8132024c25053e9a4c2474a38fc71f06d94f9e04a809327cb08340d453e1a4fe4f8442453e384060f829f0c88b23a54f7e27d8534902b01a440a923324164f7691b800d04d54f6e04c84c110354f6604d810901ed097600e825c8e9f156c3a7837d01ee026c0e853d78aa615329eac3f508ba468a9e9c05b017d4f4602e8262a79f0fbc22a93cd88724f2e970807ea34307cc08b92f0911b019c28b888d2342058a9e4c7790ebd4f1e0d280a6a78b0b3c1db838aa7870104081845700fd4f062dc863a8fe70b3c1db87f2a77f03fc24e804711494ef62ac81d4a7770104229843927734b8403e53b7a22e114c88853b59f2e17747c553b383ea04ac0c953b18cae12e29d7c54122a94eb61718306a6b7029c9ad8216a757079c92553a9824a07b40d78192a74f064c0cb81330a8d4e9618380f509dd4e8e02b8152a74307c4117539f88f2023a43ec06d10f94e7608c8306a73700fc03f53158b824c529ccc52b0b0917de266858a8be317c42fb86aca72f0684967539585c60c229c9c1f1044d4aa69548226880310041ff86ac8e7f025c16a83570e7d4836906826aa72316b4275538f85c60f1c9c1538d87f610821eac3dd07aa1c2a9c5c4cd08f213ca994c2b726514e2627d852ea70f07bc0b3532d846a4cb49595353a6a609b29c2c46701154e0e08c830aa703068410a537f8b4a08ba9bec05d263e09829bdc3d10e154de694180a8a6ef194c32052b182224ac29bac3b306f24db29b9c2e506054dc61728306a5ef01bc97b53098b5a4c229b7c35703c605e29b6c31706e14dae1cb80f6a6d30b8c0ff92f2a32707fc8c947ad846e0a043d6825aa6cf19c49b2c5b90c814d8e1f48436a6c31954162531983f601bc98c535f82ce00cc8d1535d842e02a49adc7610f494d661fd8424a693) (q (ReplayFast.packedGroup 6 0x114c7fc802900de16b48508fa302da3f126f5c23f089e00a47fc845308aa3a3c6f590318a2e235a6f5c0ef01ba01bc0128019207a37ac7d1904f0dc6237c27986db0b1e155c2d685ab111240843ec810103be0534462819d24b2085c46387a706f21d5c38592b32ade40c29bdc06f00da077c0f48e94a6a320742425033aada3fc61ec937a9fc7113c29245df80e201cc7ec82cd05b23f8c7f884af878e55b2218c65b0bbd1086075802523f20de40ca41558fc20c9a014c431089e00a40128019095e155c2ac842102aa4d42257c431089e03bc06e84ed095e40cc9a8c07300da3a347fe84531fed40ce218844f01de0374ac884ec9e5308342cc4431a6a208fc2ae844f01de03740378063004e56acac595b108a6568cabd95a71f4e40e4826959b0206564c9e885af206613bc812803f093212cc0ef84311e51569e11f95a72b6155ee038957b21d156c6039807121da01cc037905126a201cc88b823f2b56562c2ae844f01de037403995b102da3ff472590ad2b3656842d755b1859a56ac081823f03d24842ad7c6d523de0c92ad6c103059a206c4088753000601eaad5c23f00e601b4779806f2b4e3a92acdc6fd2b3616c2ad4c7370e160f4c2d8535180da428474690a1089e03b406e95a908a64d447fb955f2706564c8d38306ab5301cc7fe55a78a2e24ba8a3d13b08ae451a88dc23b04cd43c6878905710d6446a2e8c64f04ae0c9c3ee85d09d1f113c74755a5846a09a2ad1d57b1c8d568632984eea45f0b4c917559381de0374ac9559f85f6247aacec02500320552acdc025003207040a6559986ee064a218c2cd046a0a6445280ab08621d8c3d9826a87a30f449c155978d8e1b92acac6630e49564e25884eeaac7062c18b836ca9ff1b3cab1423fa14208fa899d4ff24b1444e899938f22253ffe34483249ff3113cabd423f80e608fc7ff958b0b3e3ff211fd593126a113c11f84531ff2167cabd8ff69ff355ec7fc4e8f81de0374277423f80da3a3c227823f0f6e149c746423f80da167c746423d847e08f434b45db8bb61b5434b8886ab27163cac55591804a00642ad8154913f025444f558f903a1ec2ac6c2d92421562e227955e8c0f1f6419346038c0e1a84301558981d603741175351805200642128dd2a0c340f40b6909c9e8b06949a84f379e6e41840d18f449e6f06940cf8f36ab0f01cc037902302d63f1aac2c6bb0e215606248863aaafb0fbc241549f83c2527aa82c8891d571f641914e7faa0a1b6a737ce6f1d0239a40d08e7e9cdf55f473781a31d5555f60d2819f1cd94f3607580dd045e55d29a8c0a926a2052a3a5c74b24b146e600a80052799202636391b8883310644048754aaeb01bc0369574aaf700a400c8424aa2b191c8ec53bb8d960d44a8a4fa987d24eea75fd44f0fba0c8a3dbc8bd2b0203ac06e822f2afa55ec75f806d0f6e3ea475e47b780e201bc49a891f122a3ea42cb902510b221840b587d910060c941dd830f0f6d42468198ec902da4242abdc0ef01d655eaabed57d06a23afc03790552afe03ac06e822f215e560e0b688bcab030d44abe557f80da3bdaabecebf224e03bc075957d0e5a162aabec0ef01d61ba4abdc6c70b1555d680e95751d0e01bc036957982d23a72abac06f203a01b475b501da03a05b40b78fa0a03b3f040b5901caac309ac3bf8162a143009400c8152a04f0d441174ebf9d7e557a7e5c16d21413ea649a8211123d3afeab084772aea558407580ef0b1622f403680dd00de009400c8ebf1d4e0d44117902702de054c7d44ebfaac203ac077858b117a3f2c1a88ebeaaef27540a289789d7f03ac077858b01ba01b40128019045e3afc0b481531d1d3f2e07580dd004a00640b5816d06a208bc0a98fcaaaeb03b4075807100de0d14365834b2a2a0c5c1d947dba47e1f6aab9c65b0e2148fe91f88b0aae3200c459556f8032009c32b8264a8af0dfca2b5561aac222f4497893512520d4448f82110b2e2164419955d122955b607680dd061555ae1ba83e292eb23e44ba55698aaa1c2aab3c1452aba5596a749258aac701c403783a9062e0d3aab0c6c7237211dc290555f81de0374279555d828a47aaa6dc70329b5556e23e808eaab318dc31c85fea78b07749e25557859a099a39dc73b04d5555618b955386ee0db2aa8c1f502cd553e2aa81d4aa9b0b6c135554b8872035c1355533809e54ca9a1c055268555268cf8446aa8f136422355458bde52baaa1c6650b7217faaa0c6cf0e4954fe16880ff246d54f62a091f8aa7702f4060916b86f245aaa9cc1e10242058a202c4050d5954de2a19176aa6b017c2135533820e022aa98c8350ff954be1bf81d1277a04948fc545986ea5162545d52f151628ac0a28b12951704fc0a38a8aaa5f2994571814118f125d645c88d3028e231247cc97511da051447c4975828204fc4ba52ed80de4bb2422c845035154b61ba870aaa571b3439151a78e6e469aa94c0510119549e343868929d9538e367839f29c5495e38386f924ad54960f89472aa47191c30b9521882650c2282c6910a0a173aa8fc49109711296403882b0949127e914849eaa3b0dfc32b80bb05854d96050809f26c953e635a94f8aa373b2c86d845321b9546635a9512aa2f1b24a8ac7350dcd544e3a391c506454836906807eaa2320c441e851aaa1f05048f549878706) (ReplayFast.packedGroup 6 0x2e4c749c61b17a53a3e20a84131711346e30686170c2a346a68bcd190c22345a745c1332a793a2623c95329d0708d416c82689cd71aec8ff87109c8b179caa34e318226461a6f5c1330a8a47e22c4c4d30a861622554c6530b7e123c31d48f995522af412b8aaa90df0a2415f44af85c209e222cc1112ab510be32685c883671774aa64029805210bc0d9806f08b2114c7fc904c88b301bc0368ea48843156c0ea40298052562a1b1c75f100a1212014c42f1c8a06cc014836308aa167c2d6844f00de108422c81df266e416222cc06f08b1108622a85ad00de113c2108459a66e40a2210c45508a6113c037842108b24cdc827445980de3a2c99b8f2a884305bc080803d0b1e116424c8e8e86c7167c2d6806f00da10bc72281b30052113c6c78e951d4e4dec2578e6d08420d8c4378e6a8843130c037806d01ba006474594ad08423a7c24c84ab1d260fa4751811f033e14b4241921502f521be037806d085e363c0d98e45095e39b42d6859f1d4e4dec74a85a70b1e00a4227804301fa069499b8ea910de0a441bf88f926b521be036842f00de01c474c81b30bb2130c6c78e4501da03747448e971f4637ac74d44af889e564c741442f895e113c82580291dde05ac0d984af089e411c0148eef02d606cc22a84531ff212bc08e8e45089e03b403880630b1e16ac2cf85a71d5e04047f190eb085e38c44374fe380523bbc0b5903103653bbe7fc84af005239140d98eef02d23f8c227806d0dc6412c82884511d713bbe25781b3089e3bbc823d0470a4d3bbe7fc84af1c8a06cc036908511be1b8c46b859f0a2e3bbc2288efaa10b12bc22786d30a49414e27d8506a0a301b48258ec0a08f40c43db50138e22456c8e94fd9808611627d1c2352aad3dd6a3a85989e8b167c9cc4f3b8a860652776c4f31cdb169c7364ecd83b604144084e6d8b561c2a1b1c0950126025c07680eb00da00940138ecd1cda39cc1b1828f06fe064a766c095013203740368019084252b42558eb09d5f4cdc855486f83b60474437877d0f4e085c10c81a5076a4e0c7ba4e318b1e076c08080ed01ba0064745886f0efa17ac3d38759042e0864959819d076a02f41858e3105724302437ce7d2756444a217c1db0202047492082cd0ea61d5c3bc880d10de10cc21793dc895f12bc014816b117939ee3a9880d04dd25d60d2819f1e7512be0d98975095e10bc46b44af92ea01b40148eaf1d7a39140d988b503b601b40388ecd023a113c07680dd00c605743bd84af244203f40828e7b1dae3a2c77683e900961ddc76982a9060d12be038806d1d9a0b3416c8ed7095e3ba2757c9750366113c07780dd1d5e13ca77ac3bf1de71664773c85d10013abe03685a520623bda4bac06d036600a422780eb01ba05a475e8975045e169477b85172aed25d64ba955e9d431a8c355834e9c8b00a403688bd1c8a3a840b58ee09d43391403790409c8b00a409b88bd1c8a55d2745c0ef01ba4c4a73ec1e90783145c0af41b383660f04722c44f209508fe1c18344836701cc8908ff9078208fc039844f0366412c8a341b3847e00a40d983c09bdb0bec1df41b3889e03bc06e95a1036525d611189748367562c2d285a9089e01cc6f6904b2b5206ca6f6c44f2612392a0d9cded00e6113c038806f1c8a4edc725905121da05ac08e92410ea61de49d591372abe16bc0d98821210939162d69588855f0abc7444ded87ae55b24f7c1c30e1522e622b8e44878300a411f83c1026e561c45e48198c8e1bd2210c0eb01ba009400c81bb2b3202f21e0c44f01de03b407580dd00e601bc4f781db03b207740ef903f2026411c829881908420f041b083b30aee13ca40cc9ef03b601bc03981df20a637b411f802902de04dc227958b0b46167440c8e7d03aa22e24f7c44f01de0374279823f005205bc080803d13de1e9c3ab807a9d1300649984deb9fe20c0a4f7c58f047e00a40b78101042e2066014819d12e91d9e0d287668eef025c11d873c8ecf03f405445df8eee1e3a0d9c0eb004a06cc1b0819288b306949ae423fab1601b4039806f1d4200a411f8ebb02d2116403680731dea185c46d445980da01ccac5823f1d7611647794573808603f47a244598c1600a4036807300de3a840b48edf0dc6206422c423f80da01cc2d68ef28053113c07780dd09e6177c014823f00da16b48508e80847f37ac2c785df1ff200a411f844f00e601b40ef89ef1b2a3a1c76f8edd09860fa42d385730ece39dc74481c72b391d9e3b380ef01ba01b40318025012603f4023877305b20b4c2778edb1da21264054819d0342525c757457380da01cc76f806f1d3a145c26180ef01da205c3fb843d0ae6174c2ee870d0ce23b9a4f7c5df00e601b44f790a11d153a262d5870b1cfb03bc06e84b709dd27be11f80291ff2177c227806f00da42847448e7d08a2145c748862900da1b8c77889d5082627ba741c44f00de01b474f8451266e3aa26f5c5df00e201b48508e828bbf01cc0388deb0bbe42847ec45df9f4601046f58029047e01ccac5858f0b5a55bc0ef85df1fd656740378073207e04040ce934c8bbf4284039806f1f4a05b42ef8101242155be03990a11f8d4d360b6934d00f542a614c80aaa09716b4aaf4fa3889e03bc06e84f300e63fe46f5802900de412c2d695832151206640c88df111e1b6a6f5d58b1bd6)))) (q (q (ReplayFast.packedGroup 6 0x1c42a74c4f929d147b61c191ec8fbb1f7419355f78a8a1ab2afac0f1044d531635994c4abdf1accaf78880abe7051451255f1a8b60c9aaf7c8392ab953aea75955cabdb080c1df4a63841a081c53155eb8d8e1c8a202c403080905560aa86f4abd31a7438555e786ea0c5c1c9836cabcb051cad155e3841a4b0aaf0c2f5057d568ea9395a2a7cb1e84401820d06ee46b41b5817307064f941de80a305ea0b0aaefc7df0fc220e437a868d0a1557761d486cf0e4d4fae9f5850aabb71ad49f451df8aca477aaecd4350a19575e2b291d8a57f4afc459536d832a4db290ad2150e4d575618b83a706d5574e35d86c11b0157468cd85caa3a347448f555cf899213caae6c20d040e2a7aae5c60723a5536ea6d8af89aa315946a855c986f6055aae3c72d2879271601489c4ab8b1abc35a8982ab870ba4ae0c1f707653b9e77383beab7f211ca0f53ed82e64fb2acbc6472b2d56f6019802102a55036a0686daab7700c48fc55b989ca03daadbc6b70e661c2a945d28b23a556d60a286d8a81b156c444889110662174a0655b3822e0742a67c6f10d6a533aad8c50b2b5720e443651efa4b247bc92f55a98d9a1822825c6592095569e0fa812b0329568e8e995a191121f6441993f2ab3b1a5428454e9a9d21422acdc11709e55416a8286daa9370e64a4d55998c2a19eaacbc61524c1564e44486da9fff217c3a38889238a3ffc36a55918b66183432394d8ab1752ac2845589a86a142aab9c6c12ae5561e8e28326945f051c0a28a2e8c0f181c44451cb89f64f7c8e585069ab315ac6ac4a23828e0514511553189f254c2ac1d1c910ad55ee8e28848aaef008413155758d321c2aab7c1ed07c5506e27c941aaadb0c04163549b8e62526a0abc6b702ad557e078822e89eb13d436d51d7a7da475c92a48a7914e474aa25c565070e0834a25555b828e47aaaabc6090c0218748d15531828e506e35f941a9bbf54c48f54ddb8d260c926e8cddb1ba21c3c6ef55518d5e1acc63e54938cb6524aaa6c1ed01ed54fe12a8326a447019c911553d8bb239aaa97c6ed10be222492f4971805225c2a8fc2df0615540e44486d4a9b7082453b54ad8a1a52aea748326938300a44e04a1f8422287aa3ac47728e9526e31b8728a8eb117c301544f88c21824310543d8d8e1c9a116c1ed045950ae26388a4a4e749cc38953f38a124fae34a8324a7bb1bc49f953c78d66051ca1e53b98dda1aec9f45261a4c21b6a9d7c6bf27d13afe3068ebea7571564a97535b81fa4d6a39fc1e30e7d1d9603487649fb303f47ec537b8dfe536a218c6c108614d76087808ea673024ca9f532980d2526a989c4cd295522360f4888ca5730b5495c486f8caa21ba854c04521511dde0348776a483154ca8f522980864f1a29bc4fd0a6d09fe16a827ea3ff12f444b427185ae09c24b3c55512cd16260fc85889e7707e479d476780861d9a8e7c5572a0546ce0959550a2cb1834a275137821a52b2889c10d26510576033815c90d303ec43450eb86ea46ca828c73120a13a2e0fc8e8aa10b1cb4acb4e2b83f24eba6fbc057267137d639691ce9b670b9c8b24a118bba1cea4edc6910a69259e0c5854a92bf025404b93ec905f136c17580f69053135c9ea44a1922e421432280990126025c32a89db0dde12844ae89fd13b2095c20a82a3105e128a250c9170942276c6fa865512be421424c87070df2026404980970a8628447158db312ce030c414810902160d9c1f1482f8f9a20ba508d0850c8a062c41493ea93b7245c35a86452452259e322891727d642124afd0850d6a191404c8093248219544af86f5100e1f34415942b09464c4c4ed495f8c8a421492091130caa47fc4af809901261bb43778967094637dc508841513cd37de2bb8df721d5259e417882b0f9a259ca159136a3ff4fac41787a10f9a4f9ca1588eaa227195492090850d6a191404c8093222650ac4ed91ff100e20ac2519313882a256a8ffc6450dde1bc46fa895d031647fa889d0850c8a444a6fbc41513b137d604a8099012e37dc3188df4a4834214322865526ba444e3e5882d27d5128648b9241094120a6417882b0f9a4c4a250d0850c8a026404984a10caa1ad437c86450132025c414882f1056222c3e6935d100e259ca1591130e4618b43178e2aa6bb024c04b89571373451c4dc534d8dda1bbc5015241922e421432293eb105e20ac3e6924092cf1ad440386ed12cd4c4e32a9312a6631ad43788806a6271ad432288070de247fa920c6b50e0e1be432288070dda1bc432a91ff12ce0e6439487270c5e4856352836a92cf024c04b8967228e28428ffc093012e26848a38954a30f0bd41f1514784ae0a8a4edc65512c1257e84286450132024c04b865512be281412b82a30f9620b4251841513b544de2bb895ca2271ae436686c71286258c30886d4a1db222c36a50eba1d62812842d0850ca62732875c57713f942168758655210943ae32280970126095c15190c18f8e47143e686b506461a3c37a50858ca62562828c39f2a81412e1c19540a08f00c400e82628edb1db4000800f277140c632385c89ff31aa43024fe382da56327d1c1030e753d26355834a9e57483c03e4eef821a030a757c2930fa11cee8dc873a9d4f1cbc393497592ea3d248324e938c2e3a4a30dc6170c26186c6c04ea398ba33f40a38b029d33) (ReplayFast.packedGroup 6 0x43d6b9b9130a17343d4a8690b8a1ef56ec14750bb81b60394b3b4fa781423e9a7bcc1ff06d93d467a890f71ef20a5c8614f519ea20a4c14c8f6a9ea33d4414a90baae770e1c1ad57398bee152ab9bd13f0e1e450ab84c1892e1154be16f82e50c794a960fb91f884bb00c412e4fa787ee00da752c6af2a5d3a367528fc91d1a05b47d34ebd823a057a752cebd1d4a05bc8124ebd82d205ac75e44038806125a87ed2a5069535ae6ad8d550aca35aa87dd0fb1da2114c87e55518d6a5542b9ac2ed04f14a4e08f936f25264ae2878d0b121e23be2a4fc517293d5cce1c383baae6306142a44a9995323fcab97c6d12e1a1ab2b96c03d00f95cae2a58502ae5304bc356572781c2037c1d9570d86325c9a977c07101da5c328a5c05b25dd45268a591390e1e4522b93c31b006d5c9626684ecae4700a4492572185de09e28adc6bb22b556b6883913906ae4232809c6bb2025282603495ac94032824500855f13e94f762ae8e6aa4e71aac1a35049870e49cc1ae4ee98d6a4f7254cca9920910d661c38358953305ac77447c78f8e2a642b58a92953b2a7454bc55f152d1db6035876cae3f017c0a9571d8ab256da093c12702521ab2b8dc14523bd5c6607180f3045d5c5e18d8346ae2b07c41d953b18ab64ec2b89c22f0395267e4cf856513315c46a7b925e8e7f08ec39f570f870e524ab86c06f01d60ecc1a2570b815e07429d5d40301ee02bc9d557098a021522b83c38716954dae1449458872b0e549b557058caa15648d3570386fe02bc18082c2ae030b943924eab84ae3aaab7fc18b0a99326e616825719355bf60b5932c98c3185c63056fb8d7e1b5ab7cc25716755ab6b56889890871b0c4218710adef55c438956f58d921ccc28e861d0dc94976361856b09fa497438843ad86f20eb40c1836cac3f13ecb0f561989f65862b36c3ab2cda0daa26fc4e709be03dab59d6b322ad5bce35793aeaa271ac4a8956f183160db28f8c4fb0ad647c2421c8430a355ba6358864f2dd147c64448887108e45648f88530ad6722244438891106620f442e96b2914f1aec45356ef8da2588ab76c18b2bcd5bae35893e910be58242e29592add3095c9f456e7900a1d7ab72c55d2dc7196439556e18d62565ab6fd6ad0fad5b76b3080f6abd710ac2ff550b89fa57ac2984877aa1621dab6dc72d287a5b1c2c256d9816e1082b6bc86322c95b5612b8b48ada705cc0e7532180ba4c82acec1450e8e475441a959cada305140aa56cf90be5b363fd8dec952349fc2af821129651f1e2b0856515210a8e12b87c7054521fe43f867ead970bec8a996bd0771593642f838310f259346fa56c98c2e2cdaa2dd45b06495b1e3968df509b650f29a3c01f268d57aeaf5851aad8b134c2c255b989ba56e2160c0730581544e12b9512ad87315c12b8c04ad83157c2c9557baaf60c92b5fc1cf27460742a56c1452959544627c9510acbb0de4b2e515ba3a6456c38956bd8e9a1ffa9f0c6bf27c15aee32c855d29355ae63668724ad6f045c11780f309e15ad632c83831be95ace8f5851b2d6305a42c953b98d5e4ee2b57c2fb16fd21ee17d887aa9a70beca6956ada39214c2b55c21123b15aa62b29572ad4f0e0cae356a585f6304ab51c05b03a55a8620794c4ad3f0cbc1b55687ad0e1532b4ec2fb0cf553ae0a294eaad372d0417d8b80ad33038c2c55697881e46dab4ac55d0b215a4e0a294eead231574393568f8aba599a8ddd1bb23a545a68b4947ea7d34fd43f083230d1e1a249f454cd89f65332b46c029119d008e04e80232d015a2e18e836aad13134c26a949aad0f134c2c5568586f259c41b6968383e2073a930c6af24c15a061b6836f013e0c72b3fc09d013e0dbab3ec4db231959ee06d80e5045e539a18ec31d063e00dab3cc09d0136074ab3bc22f03a159d696983e2a3ab1ad48ea567387320f82b38c1cf03a6042411753f591264fd2b37c10d09e559b61758724acd70dacb34c6350d591dd60a58775042d599e39883990e4d599635d9500acc7157cadf9150acc3087c1f151bd8cb646f2b11c393062e588aa9fc1372a7d597e32d86110cf1561e0b985348f8f561c3e3565d8316596e18b83a906d959668a7827b2caf0c5c1d4836aacab1854b29c2572c5358a4a6156098dde5822b28c85f2c9f1fec1df564d8cb219eab25c56523e9592614c8326ac8f1cb4aee564584124762af5c8411091526e39695eaa42b0dd4a4d873124293aae92f916311121a4c755564380ae02f2b20c84d2c7f193444046078c0e1b6ab1ec209034d58ee35a879b0f42471437a868f064935462b08d50ac73095c5a056378da216f4356563584ae2d1a6adc56b0ac2356ab19c6af27d158c612b8b3eac5f04dcae546d78d5e1b5ab16c6a906d558ae02f8422ac531a24a825423862e0e941b551f1a3e205cca1156278d6e0c5cb12c6cb0d59588e0b3834eac431ad442f561f89fa3042b0ec2571759586e18b8372abdb0bd4af6561989fa34f2a84c64f10bd21b6a84886cac2f1c242ac819506e1585612b8b34a39710548e556138d66217ab08c1450a11583e0a295caac071f84b01560d8c9a1054a62560b8826141aa2ec30f28b9582627d94c4ac0f1054a1856058ad6355ab01c689064558060a295a294d7050453555ff8d321a6c2ff55fd9e2257ee28b8f16a42b0e6490a55f98aca)) (q (ReplayFast.packedGroup 6 0x260c4b491571112224442e91f511da0df42aa8138842753fc0a182131346455c44488332aba264a109d4ff0286559c4ef88db028a24a20a1c8c511be232c46341398e16191437895c510bd018e28994e30a26084c45e89350a2203ac06e822f0ac6018c108813880c724d42888513042622f406e80eb045e158c0318139a9fe2634ab389ac80c7084c06e80eb045e22f4039806d004a00644fa821301ba03ac117807300de408c287851500da3a546f289350a22144c45e89a70ac627a435a802900c6159c8ee87fd0ff21e1c11e8171028604e4190807f0ea62034134826d01a610d4a3443218d6a01bc6f2823d00da3a54039902301da018c06580c7020603ec134901b1e3a1ec4933873d202e0fc419086968acf144c1c195c70a45158e2b18567005201cc038806f00da22dc4b694ff042225a437889e9140237848118e951de6145428783bb077e0e0c1c2889b0206571c1a7873b13060c3c2ed4a01842201cc0368025003227d628b8ebb02d6054c7e349e980e601c403790190a2e42524f2c85d0b31269ea7180eb01ba01bc0368025003208bc4ccc1531d19238e039806f204a145c85648db8d7e44ca465c6f10d6a455c44487d91066495446993af236e171c46d42138a2624d407580dd0f6e238c46f88c522ae538ca7f8889112608bc46588c70fb2200c10992550a4601c4037957f21de4154857886b265a26261c283b891c7144c28880eb01ba01bc47191272afe41540b690af045e0f6c1e4872691c71edc29145978b724fe2289c5130b2e1b4c2914597925e24d42cb8983131215943db4597940224d43db85651299144e07780eb0b1624d4850851300de01b4820977d224d144e85080ef01d6162c49a807300e201bc47186ed13321abc35d9415110e45642cb85650e2a55fc8a290ef20aa401416c8513249a04740f3816b249608f499d45979332238ca0a888910661aec85080ef01d6162c06e806f00da25e44d389e913aa235c7468145045244cc284819d09ee165a4d3c02900e601c4037806d228a43bc82a8ef7200a404c453924d098a10ec08e81e702d6204c2f5815e9333238c85080ef01d6162c037806d133227c446b8e8d01d603748134999926a01bc2b287b72afe4154802816b11bd238e850898913ea03ac06e806f00da238c746822f06a25de450a449f8c92127a47ed5712e651c7e35286a3031650741bc871e8b2f23f4a0e89988427224442e82130b2d267e8218fcb1dc523761bc836c8e231f941ad451181de03ac367858b0a2224d4388899f0da21b4c039807100de01b4012801902a6148c87790551dee4514802816b249a23724cfc6b913ea279427c96b311c5242e0ba927e8a231b3c28845c3a42a151a1adc31106b51446497899f0a2224d42b28711122a1abc35c915711121f64419890b134e1bc41889255110627948db85c3141d242e388893522ae2224419856513d2157448a86a3283a242cbbd91eb13c95dee0a389e4933f245449a87110d9e267c2b2977d2ef3455c44488332aba27924cfc711122a1b3c4fa89e90aba24d435c86a323a622243ec977d2ef250744cf9259028a2752bbcc93501d60374037802500325dec47e553d89f21462926c5dd2a791c4649a8711130625e43db86c70aca2622388c6cf0e21284e0808215249a01f2500c9352ef203bc075858b13be009400c88df02a6148c0a290048e2324d43658a152ef203bc075858b13be27c40398071140243bc8a28711115620ccaae88de8e231ae438885dd0da2284a500c6cb0a4527a649a8a010aca15844f4577d91c6159446b577b829a08a4104813f1f395de650a856513e1466e8cd842eaeef01cc03890dd0a2e438a760c16b02d23b02bbac07100de1aa4350834aa8d351a403f577380e601c403797718da25d1c354834ea7e30ddc9f8576fa7f20a24b1653f98caa4fe2bb6c5fb2e414ae60f192b8aed705a4bb556738e6259ca9d8c0bb27615bfe2aa96fe90df0ddc43750a981fe42a2920c653248148a607e9228a87b1cb4a1e57098aaa5c22664c6ed19914ab616e92acaa2b1ac4a8a522180ce48823f9c1dd0fe548c62ee94a1246209babb5c1db1d79593e3da875900f60014135564980a6091a14ed6490de60a6c14e964eac93217c3a387fb238a59241df55098d625422aecc6b32bb1530635894c0aed30c0417f80f6a71b017c9c657678c8a1d1aa1ec6c70e460bc4a1e5765a36a5c7abb1c6cd0cde1c92bb0c4fd02ea14c2bafc14724b15d7608b9250a38f47cc8e39258877b0bec1de5501862204fca80575b87be5d66172948c87470e8c1d080f6a4af1cbc1d0872505ca495ab39c3752ce5516ea2d9732aeaf08342c950419fda3b840b59040aadb02bcab6575580aa0232ba9c63d1b66182285dc09d013642eaba8c09b014212e2ba7c09d01421532b89c09d0136036c0729712ae9b1a8c3528134a6eb1e3c3be953880470de404e809f01ca039c9ba80229d3705bc0b48e9aae971e343aa45f98bf21ab2ba4c37d04464ef2ba3c6d10c095d16a0981f103ee0742aafc0e12abd5d0e0ea81d1024a49aaba0c1f103955a0601b81872d0155e62b2925286730ce4356501da03a3adcabc8e86ae7f0c44b9d573d83f2072ab9bcb53169e103c5a84cc98dde1bc4664567784f64d12addc1f12e4e08baa86c09d013e0dc2898c6fd03a9) (q (ReplayFast.packedGroup 6 0x3c7c14a902c951f28bc5474a4d949a5e5c564814515815e5e09f814117c929365298a1d028e2932b98c5552e615e560b68160a2df025c8b757938a4638faa65ce671ca2177471244ad81f6532a02dc05b07ee12b2b0ac2db0ed1394e35b83531b99389e5198a3d028e286a710c4d908992e065c085d70bb2394a5c0ce270baa3882535c6b706a63652009c013086d28be5178a6b15cd2aeeb0a8abb042208245574abb9702081c55d5615948628dc1068a1aaa1b167c08b83d303e608baa7dcb4d2c2a2e0aa3ec64d10bd3b9e1088ee70b25516e088808ea86b007c01a8424a52f017c94b4303a9f60c0a926c14723a9489610388810f3e069a4bac9752449252e2ac931a8a2b1574a71430392960c0c074802f0a2a03a406d80a1013e4ddc27850bb8df61bf485d516f85aa488284dd1eb0d6650d281dc5032c4d3ece14b82951fa1252e18180e9005e252c8d196f508993ebe1ba950c9d8b19549b249518cae45ba4a2d1cd0a6924ce35286a90bfd24b6325947c9227426c0b6903a91d30c44a2d430392963ecc07380e501b6028404d802b003602743058923125a24cc19783291232230435a8ec5128a24741bc978d1d8623a40a6822712a20c0c4898207027e3ebc376829d249925167d9892d01ce03941aa89449d8b039c072950d128b0ecc305893f2afe18344a249338d96039c07288090dce0ecc37e8ec4925b027404f961b123a246446089332ace24b28d6d3670c7d3ece30593ba9e6f13f42984ec5862e5432761c09f013a0c5c8d64e759e6e3eca738cec31d8a39c41498e749d8b0a5414b8ec49ff31a947fc57919e061714787578f8b1615442a6578d813e02741d4961aaf17068410b578981d203942c55787813e0274767c37506dd3b0e7398ec305323b3aabfc6cd0b7255fabc2c03309fe4f5c7428546af070ddc15482e306e207dc07b56dd86fe5b72bc0c28906ee21bc162810b017d5bde1c396f72e6556663239598aeff4a0c434577d8aba4ffabbdc54323195de696a8600a67f018499f8424ac7358e45e5575b8562097abacc69306455876b0e8b3aae9f1adc31456ddaed25b72b92c6472c514046255810d2021594e3279652ad8f088c2d856b3846a0b3413552e1a5c20202256c4ad084d4f4e25993d2acf3191c2d994d8954b29a412b8aa495cb2c540a28ae4921304dc38087030d6e59e448489e2894b19342524a9d8e021a74074974f0b091f1e3e38a9d15415a9e368834ead23538ca619050abef0e64b6395c71bea0dd439895f6acd70da4715966aabef5d6cb3955d18b72198c31e55c587320f7a4c3c3b90cb2261aa81d4312a055616356833b0c1155fe33185fea9ff198c82854e98dde1d1aa61c4db2eb152d6331949a92cf12444b354b189b6134c9e04f7983f23de2a20c06502060b2c06c48a9876e0b3c454541d8e0a1c1c0e853d184864f42755c6bb0c9e3aaa9b4d49b26d237d29e4c5612b094ebe0d2804301fa029c32887668eeb04740ed8774a73f15442ac81948b6b0164a1b440dabee0dc212dc65505120dbc1b586a902623cec32040078532005400387b10ec21eac854825b0c8e16d420694d8a67712ac02b9436a66b04940948548a5d7027c175975ca4e71a8c93951958bb20b648ca4a11898a2842966c3d725d5106602083eb093a1064963c0fb00fd499e265844aa0bf1cc41d187269e87045c2d84f359e6a068c0cf8f429e6b3cd40d2905e9f673ecc788524d9e123c1477f8f011e223c4c03492db03b2041425e920b2961022e99e80210115489678a8fb703423f2290acfb103423f127d9cfc703423eca877d0ef17a618345eb514597a658d45af50ef8c2a18445e850399dae05b481c50af84f20cdc8e150ad8076029a84ac12102bd41561be81d0a04f52d4147502583ee0d9c9d34a1383b605b45095023a96a46fa80cc6d30c51404626484ee9f9707748084fa388b611127cfc3ef097a10e278ec03b00f9301e3258647180d3a6e06f80f309dd3a160fc819284db09b474d8e849def025c04a8f2e8f7b08dc14987bc9de7044c9cf4ee386fe1954b8e4ebb822611ec279953309d6132425c4e95ace207bc0e74de580a2054a6f0c10f045d134626883fd0899302e40a8439142b003c00a8266941f0b9496691789403131c2c849f5898e19824f7c49127ad27a62a885770a9126b636586e6934f191c60549a38c2a266632388af8d62530c34286832ba1055e32981568adf15bc06c485590aa22ba4c9c4950a8d2196a49886522c926362fd847e92db12aca2049698e661474372493590be47643fd855d2d4e0eea476c52d20d5232e1668fa2918f0de41b6869f116f194c8b547f983da027408b92248f0f07144f74711836e065234bc065258d176e04f809b057a244a2b3c03d023e067c080817b2e9601f22b1c11300da07fc97845158b721132289c4bd07de10da288c11f03b205ea129c28f04a618ea1e7c12b1e750f161e783c50e15143e0f49334886b1d9c9e4815c87e311e4089859f2e490c8608684c9095602fc010849684db05bc0b68f9e847b1c443fd406380c624ba109d4e924b1050e1c196908273040c03f40638a2603ac06e80630aba1edc09c822f0a46084ca7f8142842701bc03680250032266209cc0630aba03ac07785850a261cc43db8511126a01c403794ff073e0d3c34f81430426) (ReplayFast.packedGroup 6 0x1f4432594e0854f11dc74d80f301be13cc07883d126e2195c7364161802a3c6407980df02c23c540b68477049b4b14780416182be3c1416c81d701e6037c0788da5054e4a0412681611dfe3c040fc810110d63c5c9968f090a2e3c2c781939d07a23c5478882b308be3bb2153c7812416057c78281d701e2563474192db02063c0c7838f0904870a9c9ce401582be3c1490c824302023c040f78efd03e63c5c0f88f0d002a3c4407980df256e3c5200ac5d908aa145c8ca801526a5090e90c815f1e0a075c1218f110bb2115460582d91e1a3f8c1e0920f0105090e0af8f052432075c8c28f1301325f1412184711e363f8c78682d91146174ca434fe383e207ec780816d1df9090e8c28f131fc63c5c90c80f31e2a090c95793d51e1d090e04c815f1e0a1d4c3ab87792652090c78652218b7218dc3005219819a3f8c78b84c31e2212fc7899185a5563c527f1c15f1e0a075c0fe81ff03e63bf47868fe31e0145f625f84d11e25208622f92668f6b040c3b6d7d51cd10f060eb81fb03ee07fc77e946d07823c5a1b9c103256509360f781ed1dfa208477f424383e207ec0fb8f012fd23bf20afd79f2faa090c78d8efd1cd211c40af876c84873bf4078824322fa5db478897d51cd205b47808f0b03da07cc0f88eff28da3c5c78687b50a1d090e06f801f0462090c77e815f82be3c52121c24304963c1c12680df1e0207b40f88eff06e63c347858357259a3c1c7818f09057a0a4c59947b58ef61e0c91d88170f6a08cc121824b1e063c1c13f82910526528c78447b584f25db42e985e91e223c64261845508751db678081f11e1a07cc78b81ed1dfe1db48be8f1b1042131c16e87812fce1fd408192ac8edb3c040f88f0d03da3bfc126824b1e0e0dcc1ab8a3482bf39a4080816d230a3c6c8be824304963c0c783803f00f61d4c3ad87790faa057c786876d1d5e1ed20afc1d703ee57eca36815ea30b39a40b6810103ae54948c28001000600fc9108f0305a20b5ca338f092fca3c1a8c2c16d0202075c8c2807b001652ea8c2c47100ca075c080918524063bfc16e81f71e1945f607882790bd23c64bb68f110ba6075c06f8f1522fa39a422a92191e2e130cbcf8efd0a2e5f0c21d521983fa07fc0f98efd0eda3c028becf1904624d0c029979114891ed678c93611e1111c678a8471297a3c02238c16d1dfa3c2cbd780f322fa1ed478c816d1dfa3c2c37195451e2204040eb806503f63c3416e81f51dfe025491b92332432149422784712f4610e2aa2c4650a4948662e985dd24323c42a5ed4bd0f6b3c2c3da8f14a2fb549478a47b5aa4a1ed4782917d2f41549626284c11e223c4c955c45f23311ed62eb82db03ae1ed477e81ef1e020404b0a844f08aa115c78884451e1d1ed616d81d702da3c040f681f303e23bfc78b8f0d012a09bc45187b502064aac956d2ad1e1145f60b68f011e1645f478a443b8a2e10ea8bed17d297b3c6407980df08ee4b128bec0df01e219d48be8f08a6c3037c07885e926e20c2ca5f837b26c1003e0078f07087a174ca5f54678eda3c64734810101e2090caa294af1e22174c2f48f1b098a3ea4a338f0e8edb52f478d8e690202075c3b68f03007e461403d8eff0ea607e43bc8f172f2a145c7888f150bf6117ca43476da97a3c6c73481011e1a549478884550eda020c78b875303f21de4bf4d2091dfd52f6beb8e69020252f477f81f91e1a3c5c08081d724561fd4956530182020edc980838eaa4b03c42fd94ae8edb04040eb80df01e2115428b84c30eda0b3c16a8f091e0e0a9c18354bdaa4a39a4a5e8f11098a5f9aa5ec1212a4a39a4bf384c11e260ff40eb80f31cd252f4787845b23455f9e090809503ae486aa92c0f301be03ac73480cb05ae0b741688f071e1a3c24a9281fb03ee3c0477e8eff02da5f94781803f23095f961d39480af9f01cc18180f705c65f5aafdc24b1e0e090c781802d004e5f942fd97cf2bf63c42bf2c0351c423c4428b8f171e2a5ed60ff97b4afc717ec71057e186065f6cbefd79d1e195f6e16782dd2fb55f7616582d72fb73c2478d8119099e4b52becc11525ed5f5e33a8f08afab3bcc78a57d3889e115c22383f51e1d5f4607a80f10e1a1c3c78b97bf0b1500460f380672ac248dc92387b3002209aaab0c00b001a5582a9cc26b0efe54e2be6c1db2f995f2ebe58efcaf9f5f3c0898e68af9f17ec78885e91e3203e401f845500fe1d4c3dd811928c23c22b94c12d2e515f3677e81dd2f970cfc78657c99e26134478857c786623c2abe2c45f1e295f0e40985eb02c15f062e98670af7f167c78a57bd86aa5eee0ce8192af730774167881aaf6f025c16a9236a5b30b341698f0925b23c1abdac4cf0e425ece2cf858aaf633c2cbd7c3351e0951961fd9464af5b01c46d292b300f63c0c01c8243008200dc1fd8f0eaf575e8478557a99dfa5e9e8d98efeabf7464cafd45638986158c78b57a588f6023abd1c3e91e1d5e8619a8efcaf3f0cd4785579d865e3c2abcdd1991e21099e034877304ce208c00a8488a237025c88d57998cea3c622b1c4bd1e2602842b156158bae5854906c001001a4832337c0730bce3c6418191a10cde07cc26b85a50b155e5e2ee83e9098a10f2924d42706b540b6158914a9e470dfc05781d49e3f2ecc1c38b68959304049244ac195820a5c1498f229583))))) (q (q (q (ReplayFast.packedGroup 6 0x130c78d8f1705de5d7497980f70636044c09a8e690a020f043b74179af3a04b40b9974d02f21ed478482e12faa4e0c18d83491cd20f5c0808f0082f33c344388f190bd21da47888f1b098a04b477e81e1012a019c2fc811b004a00ac00a8771248e1fd428b8f17112e05e49798f0882f304b477e85d31e1a21c478c85e91e36019c3b48f11098a07842fc80950ee21fd408d9247112e3c5428b8f1710e600c44fa8f0702f20d5414786552962198400a870d2f6505e63b48f11025a3bf404a81e1023617e49238f150a2e3c5c03387710fea1dac3c687f3071605e478083b5033a4c2a4fac7691e2204b477e809503c2046c2fc92471e2a145c78b80670ee21fd43b5878d26de0d5c98e819d0fe60ed49858f00912f0b9c78397d1257121c60b987691e2204b477e802500560054305887105de214444b84bb01ee045c7f181131e021d4c97a8e68912f04b43b481730c1621c417788511dfa078404a8f1100ce17e408d80250056005440d80d90ea617ac2878f1709b63f8c07b4871ae9a24cc2ff86a702691da6265876884d301fc00282688eff4834451476980665f148d1473f8efe48ba133c01510e906ce3c787b3047609a2096c267025a3c6c1778f050366178e17592db1e0d06ce133812d1e360bbc782812b1dfe0bc478682eb1e0e0d5c11d85f922f904b6133812d1e120b7c1708f071e0a178c3d881b30ba648ba226c3d7248a3c520d9c5e30f62099c0968f0905c23c1416f8f07047611340d98f10889b099c07a80330899178e0958eff04ce04b478482e31e1a0b7c783835705c23c1411d85f913e904b6bd88033025a13147888c0b2f3104b63da801d025a39a433a8e311e3104b6096812b1dfe02542fc826701ea00cc2f18f110bfb177445145e3889a468c2e9844f0ed104b613380f501c204ac77f812f025a17e40198025005603240f281e31e2e3c348c997d505da3c6c7348f050bc63c44508844f2f7e13ca2f1c0151b4a5f3c78c85e30899099e13397c71e1917c625d84d909b613547888f170be23c4a133d79f1e0a01a40958eff012a17e40f185fd10a2099c25d84d909b613543b98f111e2e3c4c41185f18a5a225a133c5fd10a204ac77f81e32f3e3c1404a812f025a17e400a8da50e7e174c2f88f11230a3c1c43886371e2e3c4c261852d04cd46162fc823b06ae48bc8bec7b113eb48ec14148718c6a18dc33186ad2f1e461239fc5fd10a204ac77f979f1e0a04bc096803310e21cfc8be8f128e7f00cc2fe89f51c423c44428812b1dfe02542fc81e32f3e3c14034812d025e21c43b9882307de01a400a8da5091214ac8c286ad0c6a1cfa8c2c71b0b1927d62fe885102563bfc04a85f903c65e7c7828069006604b409788710ee6208c78b91851e2614b424483ef13e9461677f917d80d218dc39fc73f1e0d21c64388f17098627d67108f1090e336947108f1110e212f478948718ce218cc38d86ac90a30094015801501f249422fec12b1dfe078cbcf8f050bf2046c012802b002a3c6c2fe80f901ee132c2668f111e2e1774387885110e227d2428c4cd1e2e1324789852d019a485c428817b0ae206742c7820b234a3c022fecf1b0bfa04ac77f80950bf2078cbcf8f0500d245f43b888730066461478b920b0bba175c788921998163c62905c70f0bf227d28c2d17d00664d5c788979f1e0a17740958eff012a17e40f188a2a2fb131426097c88bfb1b44097812d1b4a16e435645f58bea17f43564fe3822e044c7808e6902da115404145f98bf23c6c8c28f1122fa046c01580151b4a0c6c90585d30cc619942f9812f0a023bf42c68f17111a3c4c31b8fe31e0d482e8be82c9232b00c413c45f985ba17e47865185a2fa5f7c8be803305ba5f8c78d45f9af3a45f22f9c5f30bf145f60128f0505b63c6c00a84cf25b13f8ebee82d31e091c7638e96689e571c8c350863a9b4f07a40f297a89b4707a40f597ca9817118499e476d85b6145c2ee953888e313142608f111e26028443a43d185ca03dc18584db29c50f063868f0103b6036c784801502da3c2c1978f0d2fb64c02001c16d03b6046c001946d2f764a1a19ccf0d03ce3bf40f197a6854f00540b341618ba60582121c31b025e0ce210cc2e524a105862ee94bf1e09057e905922e802b1db40af8f0500d2075c00a8f1902c23c340f881fb03ee07fc7f18f011dfa3bfca368f170202025410c82431e220a9c785938f088a3c2478782cd0082480a153c4c7097e3c6c2388f128487058478681f71dfe02540f88f01020207fc78b81fb1dfa51b47f1815f1e0a075c07884c30a2e39f4504949f0bd63c2416987591e0e4acc1218f028433113c23684611e1e3c440208f2b1cf9058600a8f1902be3c140eb80f301be03c416c81611dfa07d40fe81ef1dfe3c5c780809502020a9c1e08f0907a2302c3d182189817057c782806903ae527440d8f13098e130c78d8f1108c211c61fe8e4487a30ed49c143c1854e058477e81ef1e02040400a8f1903ae03cc06f83b70782086610c858f09e611dc78a43c1854e058477e81ef1e0204040fa8eff012a07f478b815f1e0a0b6403481d70f461ea440d964f0986174c8be8f10854f058477e81ef1e0204040fa8eff012a07f478b815f1e0a0b6400a8f1900d2075c6d18da71b4a11c478a8f1b1e161b8caa28f110986206c3e782a71e12) (ReplayFast.packedGroup 6 0x542268f0a826b1954163412d87de13043a284390bba3c142e9806b100a1eec04c800f002a04b478391ff0a5604d478482e104f208cc141835506ae057e8fc8efe826b003c00a87b51036079c0b38efc825b0fbc260874502c210e206bc1df2939033608c821880233c04734816d025a004478480731e2212f478980cd01ae01c47828f0b01da037425d8da5265a3c0c18382af056640cc2d184a909e104b60988015025a0b949794131801e00b400d802f01420c0c7898f19097a3c442f384612a9100460388010825b3c047348f09005612ec00a80f710d63c141e097bf097600542c5402b85de00464358f04801f36943b48f11026a3bfc0988133001e131426184bd1e363c5c78986330d5a1c6cbdf8588801f04d477f812d1dfa17e408d8025005600540078f17045a00440af8f1b095e136c07b811725f2044c7808f091cd205b4766415f8ed23c441388f050bba003c78b801102f208b40968efd0bf2009401581b303b646847804011845a09c478287691e2204b477e85f904d2057c1378f1b0bba004478682e91e0e48bc3dc881729425e5c78991751e1d057e11682711e0a1da4788812d1dfa046c06487b51e120b9416f81631e363c1c3c085dd02bd09be116812d1dfa17e408d82f105d63c3478381e725c509a6116800f1e2e04d477f812d1dfa17e408d85431e260264134826f1e360bc478681e7248d09be09a8eff001e3c5c2a18f130a5608b41388f050ed23c442ee94a684d308b40078f17025a3bf408d80c902c61dec40e85f0845b09c4782800f1e2e1da478880151e2a08b43da81791e1203d42cf82e505be161478d8f070bba48bcac785f0845b04b477e8f15001e3c5c09a8eff004a00ac13481db03ce3c0478691a10b42038407a9307231a0e840c4822c84d309a4786800f1e2e09bc1c78f1b095e136c39097c10bc509a63b48f11025a3bf478a82711e0a019c2fc838f1e3612bc91b87570f66178c2ec84331e323a0c134850f1e05178e2fc827111463c12287d1af1cd10e3e13782711e0a1da478885f90bba228c3b48f1104e23c142ee8659001e3c5c09a8eff004a00ac00a80970132250c7838f1309a6150c07b876f0c7256a2137c2711e0a003c78b81351dfe1da4788801501ea09bc04b80991e0e3c4c17585431e36163431c85dd2b52250a137c2711e0a04b477e80670bf248dc3d9826f0bc63c6a137c7691e2217e42ee826e84e3003c78b827105ce3c1c04b85f905c23c243da812d1dfa019c1768f0d03ce1dcc41185f10ee21fd407a80150a1e3c041db81e70b1a1c341c745f1826a3bfc3b48f110a56150c8ff8f128a1f09c41738f07012e17e41708f090f6a04b477e806705da3c340f38773104603d40078f17026a3bfc3b48f111e2a16841a0918d1e2614ac8ff434189a65dea138c00f1e2e05e409a8eff025a3bf42fc811b004a00ac00a91a1099a3c0407b81db022639a40b68f150b3e16142a18f130132486a0bcc0250056005407c92f0801f09c4782800f05da04b477e81e90ed23c4428b81351dfe04cc09885f9023636940bc9247012e02647838f130c720d043564179806205e2007c2711e0a00c400787b51e120b840bcc1790ba609e2007cf0d001e1da4788811b025a3bf40f48517026a3bfc09885f9248e12bc78d83490d9e1c3c4fb400f8ed23c4408d812d1dfa143c3c188170efa09c478281e90a2e019c2fc85f1248e5edc00745f1826a3bfc0998da50f6a3c2417090af0ba605e2138c2711e121da478885f11e3617742fe812d1dfa07a428b85f9023605e4ab092468bfb1da4788812d1dfa046c16f8f070e7e143a2f8c2711e1204b477e81e90ed23c4428b85f902360b9442884af248d158e2ee81b284e31ed40968efd03d21da478885170bf206cc2ee8f1b04e212be04b80991e0e18dc7894271825a3bf42fc81e90ed24af478841b3902a285421e41358be23c3401582711e1206cc01280150cc203dc09a8f05025a1da47888efd0bfa158c25745fd812a04d4782812d1dfa07841388f090f6a17f42e985f9114517c613885f11e1109c61388f1b004a00ac00a82e50cc2046407b466184e2133c78d45fd9e1206cc09a8f050ed23c440968efd004a00ac00a85f11e1a17f425d8563095e03da2fecf090be23c343da82711e3604b477e81e1012a1da478885f90236491c28b93491e2d17c60d987b504e23c6c09a8f05025a3bf40f080950ed23c4403385f9004a00ac00a85fd0ed61dc444a89f5103a1fd428b8f071e2e3c542f880f70c6e3c4c1f784890a561dbc2c2870d0b420e3c1db8f008bfb04b477e80250056005425d80f7022612be08b8e6910d63c020d9c7b504e23c6c09a8f05025a3bf40f087691e2217e408d801501ea0bc41758f0d1e0e0d5c0d989f502fe130c2958f170cd61632138c2711e121ed42fe4271895e03d43b48f11026a3c140968efd03c2046c00a82df05c63c1c786823b06ae1db41388f171e2a1ec43c68f4502fd17f63b48f11098a04b477e81e10bf2025409a85fd1e0912be3b48f11098a04d478285dd025a3bf40f080950bf2228c0bcc7691e2204b477e811b004a00ac00a80f901ee13342648f17111a3c4a09ac03102f204d43da84af1e1104d60b981350cc20b9c17682e11e0e3c344fa8f088cc305e48ca41358ed23c440968efd004a00ac00a84bb098a)) (q (ReplayFast.packedGroup 6 0x47e2257c31728d5121e35186ab069111c6b90863c889b1b2c219d1b306910fd632b84ee8743051cab2850c871f13e420a8506868707fc2c543418caa0a24320433989224dda19bc6fb0df212e4179c10d01790b7e37786b322d10b0635486a1068d0abe8d9961a85070bc4a48427182a24072137c1250e21099e0828270849b0694454422d86fa0f8a0bbc17721f20a5c862417785320a5485e41638df644c20b0c1f72e8104c668d8d16825b19c426a86408023026c1bc80108107042c1549484805712ac0614011816e5a02007c48b000b194c9e040038006046401540039e12000c1678f0d059a5e747824003800a000c78281631dfa00acbea8e69022e0464780886b1e11000e0078f1100565f54734811702323c04001824b25be3c64008976d1e35004601581192fad003e0b18efd00565f5426284c3022e3c6c0088f16800b0014782979d001d00160b18efd00565f54734813102c63bf40158177000a076c096400582c23c240b18efd005603e407197d51cd2019440d9237240628243a987b3000a020c135844f0866174c2258f1082ef058c77e802b01f25f5473480d1242105860b18efd005603e4bea8e69022a3c040ed9210801f003c786415f8b420d0200ad24b241e4aca007c02b001e0464784400f82be025477f800b02c63bf40f3802b2faa39a40078015022e3c040b683b7249649c43c0819d0fea09ba0afc1631dfa079c01580f92faa39a4032881b246e1e8c3be81631dfa079c01580f92faa39a4032800f002a045c08c8f011e1248241db87f31dfe5ef4564413182da04b608b8f00805700ac0988f1100e605840968f05059a5f5473487b500ca0054265815f045a0c0c07b82eb1e0e025c0bb923722361d5c2e993c30b0e3c3a0bbc15f02623c4403984cb002a08b418180f705e20ce20afc26702623c4416f824d1e2604c478884cb002a01cc13382c1055e51cc783812d1e0a08ec0158161059a003c91787b124762074141835509de1264243852b02ee057a160c24d1e26026416081311e22099c16fc5d324cd0b060158161025a3c1416687b511450abe78681eb03ba3c5c8c18f0084cf3c6c0988f1102c21184bcc424d82623c44268812d002a04c47888073244e058417a8f1b049a0bcc13384610da24882133c1312f3509360988f1107fa132c00a97cf243100ae78a81631dfa12ec0988f1100e60584bea8e69002a549478d82671e2e12fc789845f244e00ac1264267aa4a3c6c0b18efd02623c44bea845f002219bca434131801e005413380d502ce04c2133d7d51cd205843da812d1e0a0b3413382df0459099e2ec822c826305840968f05059a5f5473487b51dfa3c2c09885d304ce3c6c11682df113a130c7898f17002216948c783411e2a14eca8681d32619099ebea8e6902c204b47828efd059a1ed450884c50ac6113c28b8f151e2e167c8c0413182c204b478282cd0f6a04c478d85dd098a250c45141319dfa05840968f05059a5f54734822d099e176422a89431196227444d8f131e2e00442d286371e0e48bc406875327863c54787846b094e13b2096c26702c204c422782e71e0e025c1768f0d05de3c6c16487b52faa39a433a8f1908c211b47888f0f098a010403f86970ea607ac0f181dd025a3c5c77f8f011e2616941a0413184ce0bbc78d81612f325f54734826705ce3c1c1768f0d02623c0478593091e290a9e2d6852884cf01c400a92271e260a9c1338f10854f01c400a84cb01ee00bc1818f190bde1184224426780e200541338f17099a03dc181822c84d31264242426780e208b40b097d51cd2005418180f7099e3c6c2ea82d11b4e22720b0c1611e1105e632b91a682c308b4bea8e69060605842e981791e0a09a4a5c82af1e0600fc2658f110baa115478d807f09aa136c3a98f131e2e1d142898f0b0a2e5e820bcc161060600542eb85d91e363c4417282c082c305844a08f0b02c205e4076929882f3182cbb94161854e3c6c181860b2faa39a400a833702c23c1430182db0686487c07b8f0702f20b8c04b922f1e1a1ecc13381631dfa3c540f395250efd099ebea8e6908ae3c3c78a88292a4a4ca478b41618606005496a84bb04ce3c4426484cd2fc23c4c78b97d51cd2026422a8da302c21d0a133c2e10606099a19bc303002a0e3c782826905c252e478182af07420cda1e0d1c304f10e86bea8e6908aa00fc25d93cf00fe3c4c3a984d30e8a3c5c21d97aa871f0a9c78d97d51cd2005416d8343243e3c1c0bc922f101a1d4c1c78f11098a0b7a1c7d7d51cd25f4cbea8e6900fe01047878f1507ea1174223434385b60c0cbea8e69002a03d425d82af05be0cde43a8f1085bf115439d42afafaa05e2153c303002a033202ac055046109c6168923684df09bc0c94269802a046496a41319e1609c478482e105aa025c13497cd020201c400a83351dfa04c4911916f28da027497c88752bf904c608c82e1002a12ec23892d502623c6a138c27b05ea000a137c3552789000e13497cd1e121ed400780152f3a3c341db827104de3c2c19a833706563bf4bd68003297509c67868f07013a3bfcb0d8357123909be13497cd0f6a003c1aa8317278a1fc43fa875724565eb41a18efc84d305b4bd5422d9e323c2c78a821988ee4cda0d9c4ef0aae13ca0bcc1611cd1058e00782a682c3040478087b51e12) (q (ReplayFast.packedGroup 6 0x407a7e5cfcb20154f161bb828925b94ede35a814702a920be04f882ea71f037c07984f2a6ff58146bd5371ad2a4ffa9b7c39926c30dd41b55353a53e0d3a530d6d516c118963128a609f673ecc0014d879b0e18346c24c2d985a183461553438e4a530c3935337a66e072a03dc03d020205bc03d52e188a64b8299bd54f03354c7e04b82cb246d4c7608c84f2a5c34d8c02092e09ecf025c0498f66a6171cc41cc822ca57f4afca494c0d981a34c43288c2a981b193c3268c0ca6134edc76b530786fe2afa980c64911314bd636785771d4d4bc6248800493eb27d4304423d82e608f2971c6ef0de230ea96fc6b10c8e16da8e6d1cd0a653ffe3578ffea5b31204966c66327813aee2378eba962f0e1c58b52c790b21fec10891dd0286164a11ec23d07754af626a8496a56f09dc1a7526581360af2699c2f107652c5e1dd926524bd2a3e32486471a6528be5178a8f162e04fc63f52b38c8e192465752ad8b6207bc956529d8cce4f02544c1752dbe4962530c1312251297607d94e48bc7178c544814714c1288694e8a2114b94ab67a182270b612b9608997a494d35594a774a2d945a2b940a0813f18f928b65468a2d028e29a2344c3870dda226445087e30d125cea822c6f124c140f6822902f0b8a40f2630c61518c14a6630a9628a52704fc2f8869523a940a67e68ec120513bfe3548efea50f1acc35a8b52a503081c474500d8c8e2e82756d06f20b641a4806886b1d59494620983a0961b2c34af28d2494df3244571820d18991ec63d89414944329bc5768145144129be0a3813f14dd493e3238a86a49718e4356524785b20b5486a523b833e5cca918cd4d2bca2cb2917c4fd0ad61462916cd6b1ae942f60ec90bca457192cb4e52238c9a581a141c117050510c630684308cdf0c6c337456783b2159a21dc4c30875488636195f8891b1234bc2425b86ee096a90dc37d2cc1486604b9440a42307cc9bf520f86fa55b2906c4bd2af943de22f90f69e1b1cdc78641798aae05e2905c11926e548260f792449e3b03ec78e4a9d81ca2a728ffc03b258d25b6264896c8a23067c2884023805e008a336c72f0cd91e8e23c9528835f06bc3d14ef781263bda0cdc1f5033547d608693d2a3e7513c31451af80da59228d2c3792d01465635a93e8a3271bbcb75518d8d5e4fd28c2c64b29a545f635995dea2df1b24aab47f3820a1fca8b4c2db2461458e0f19292a28f193c8a342a38c9e0a8a898c5512c2d446e08193ce8047006c01150f9863258da87bc4cb1e0543ae35786b5191914a62a18528848f017412350bd81fa5e2a84ac1e1212942b614a90ac8ee3019c0f38770a06f0d9c06f80e1254a43dc0928f22879b07dca3943c387860f343854f498d463d22819c4152a0513d627a91f4893713ec4409609109a126c2974ef5841a3bd2815c2f50cfd3f8e2d9838f0c1a56ac21747db8aca1f6a2a0c6ab0d46599c2a090ea82bb1e9c3be815c9f4b196ca7043df8e620f7a7bdc61d2a2d1f060f987c09e8b192433c4f2b86a257da78dc39f04593c662ab931a9e2f05d4b564f15a8f61b52298c4fb29de14c4789c1372da53c4610397329e1f5d0c16345f18d6617c2786c5592d8d19ce33983b89e17195ca044edb8c961d1a141c4cf0505244e0a0941a8f634994b9947ab875e550239ec147034d096612b8ebe8277244c76d4069899e13ca003c23500d20a6402280930f62001c3b087ab0e7a4bfc8548259062a192409d91d49e131604784854b0a8e07dc351872a9e131c1437d8f2a90ab1ac43598cfc886316ccab9885508613c1e320863b10ef0bac33843d390ee19e20e0c1c107a608aa782c097249d3c0e2d6922c9583017c2124a15942a2b047904f01822a08ba3eec7dd22c93bfe1a4834b05da0f0277ed093206a05b47654ecda1aa0d5c86c4e8f8d66505a1efc3df0e4d3a0e1cc83df2ccd39a639883752b89369e35a88070dea214c3f08da69c63193c12b88670fb2369ebac85ca9b4b0ce435389ee9b471ad4b684d53a9ee505268dc6b52b390b0616086009a2f0e1c38a4bd188ee13aa5cac1db042d159e0b7856695eb04fc0a28af48cdb1b342bd866d0e450f7e39883e107be530c3924199832606640fc8546913b22744518ba09593017cade8424942b028c560902b053240da504c0a3052a42e24fac4012345247600f931e91970384afa48a998ba314c20a8c54914752dc44e840f1725227674794b681870424061489b8e6e54b23dec105076e0d5c3de48978992125a24dc49b24a521c62298870912b12fca3c488d81e652a243ac1d100ae073a439c05d00b2074a438d3cb0a2521463a3868b0b91205632a95c88f7350848f947b5824a06523d1c12503da06523c0c057017d1dfe2c995830a5d1dce2b094b30a61186e6b58d7e8c27186c30686131725186e5ca861717a104c630d81308edb15e4b9847698ca656020bcc69902f11d0e01a828f05d62aa239fc3671d150236029808c8e771954144837705891c6e3248ea48e231ad48b9466fabce51641c9812b297e0d3a217c415085d198634591628c070dfc0e745fd8c925a821dec2fb077a5af433d45f98d7e2ed22f8c141282d178e2f18b11027e31d22f1c141028a2b7a2c4c0a109a6522a0bbc1771ef63d4c1498f6e8ac7019c0358fa48a77354c2b28d688a5307e4b62450f83f2) (ReplayFast.packedGroup 6 0xee413d82f52a39300e32b95c897c31054323943110b221e42c896bb1e892c161bf80bb2762074c240958695f716e4ba9415786fa156c0ab4ac5969e2e34ab38a389507194c9664a7d8cae02ec1624a6d90aa02ccacb49f1a446564a4efc0b3298927561bd83e4938b188c40449c38cd2526a4bcc6bd12e3191c36b490f851258b41a048f5aa5e4a22472c8e506ce27ba472c65309220ce431f85b92691235e9ff89670d4e25c2059c6ed01661a3c6808c631a1653ac54143d3900646321d5c4db0b15096e1bc9568816723d448785770aba25e446b83d30de6270c4728df504b6198c0598cd118aa2bf467e8cfb180633fcbab860d04ae530442c40b392f223946fa86630cb223d41e989c304b6243c2c0857f0aee1b1c39683ab11ae02ca4e0c879245502ce347868d138a27040598b04938b311462d8c5d15ae2f8462f820d0c1a24524e1c90f2cba0f4a4b8c55309220ce4812854a91eb25e4b2383d2816700641e9868f11ea2bfc56b8b0312e203dc75f8fe3158a09540598afa9383051ca7649718d1e2b5c58189711d7d25e64bc851f121e27042dc86630ed213aa4e0c1310c3e39824c9c01927ea264c01b49838aa215dc35386a10a8e18cc4944979921e1cbc2bb95dd07a525c656b825716052536356894780324c524a0c0190aee53d49e58928927719d41dc492f8cc6165a494c57728c524962a99322923f0ea46fa43ab875619ac39249159bda5af4915490f8dde1a3c6818cf914fa53ac62c48e587520f4a46bc01907a61a0c37986ef0e620dd41cc978711ae23942bb857d0af6243c68986cf0e4a1964331866b1a2203dc3088f15044a461a472c6ef11ca243c6898d0d11ae157434191ba91cb235c1e9857f122a0d44472491580320e64bc38e831cd259cc352948d05164dba472c3d30732239439885271cc2187c8bd9594921f00641e983992f0e3caa472c3d30732239439886cd2b292396098860b0a424212471c14715f5235e1e987312bb9170eb3386a30aa2170a467c57729c522f6331952a87a71bc41e98c328f6f15dc39785b087a71bc43478a6d195253ac653427fa3c6166200ac103002905361b38196808b011414b8237014e49a413f4029822a547a013d72902cd00660a6802706a200640a691e5004d0066014814d29160064467414d928e245445e9601125103be39b837d247103760a2913280e7195431e406f82da05a46c6406d8dde1b5a031c51d23c90096ad590308033270401489c3004e0374039806f00da009400c815312e2018c8509041028a088c98689de81db159477340eb86f2558a06ac52b092d01c627c850a804f00a4492806311ae009c28e8946804f009c03889411276009c06a9085029a03b42e980ef0ce203ac06e86cb2e4625344b4865b0c1a08bc85a414d81da0374185802701aa421448f806f00da22f44a690390d82196c3068647076e0f4a06ac8d7128d009e46b89472e46182c06a891f01d6037435b86df117a24ec0a6890f004e254411388e509c6081c3db88e3125d053632380ed01ba0c2c45e891f00de01b4acf903910fd009e07680dd061603ac0128019004e098c43789790326089c47280bf029a25d24bcc0ef01ba3b8c27848df8d9625a246bc0d50da60d4a469c1cf226e072a038c07300e216e4ba348c586fe02ec32b82c68193032403e48b58e5e5ae211fc64d2065057632685b3233503564bc88d301aa25e446240d592f227147a4891f1306018c0a48147089e01c4037858f11be235c35f915709f2224c401815d0aba275474e80d52eee40d206ac07d0eb21ea445a89f101aa085c11f83ba9d3b0404081928a93e301f43ac87570f524ca41dd81df042d2756039806f00da3a7428b8ede82bb455c4498803110e20f435f858f0a3608fc1dd83b903b604140ae8216847f01c4037823e9307568c7a488df12f33d2448f807300de01b4012801913aa054c820901d279a16844bc898313e205144efcfa11fd6145c7f74979ac0201b40378019004a054c80e820300e225e24eac91f00e201bc03680250032277c0a9901d04064bbc4ea497992f24bbe1a29157070650124efcf4913bd271697790a1026e3d244e289712b462702977c06f00e20d141c18203123e3d244e28029280e270a850c06f00da4074b464f4980e201bc7a497752c4e4bbc3df948b2d1a00a4492806f00e23d24bba962725de1efc850851d2799522e28e8062a90b16e433195a8a8f71da435393fea8f316cc30685c8a8db087cb85546780be5a8aa27c3172849409e358959086d31ab41b490269d070dd41cc967f1d05510631d864105d6409a8bed17d064a1a3c34a9588a84358e45ac541b8dfa073a74cc09d2a993a4e74986151d313a4e7498b969e9b0a4c7a6443b83d2145cbe1843a9e73024c04c8f38965f1ab4269c53f09a6100a58fcb2f164a15ac58f4cdf99be33c42b58ce6a573025c04980991ed1129620a84a4a46b01ac26292348fdf078c95c83570fde1e340be53e9a7d21612a0bc72f2ec54fd628084ff006d1fce04c87f2a7d316343978724a7a72d1c17d8b84a79f4e0c07a931ca7971cbc75382830b6141763779678999f0d0426a93f8816702cc39d42d38dda1bc466742818c9a3ba211dc23b05a60a0280fc5112e9601ea805c6550b820a1c31e4fcb9f9607840ed81e720b93f2e7e581d903c6)))) (q (q (ReplayFast.packedGroup 6 0x4c542a586ab1ef14c560c7854c9ab35cf42c2453b8a7615846ac530b8cb24f2274ec6bb0e25063674e818d27ad4bf64968b30895f46cc257834e9c4338849ab8722a5f31b3c9a994e2a5e733d4112837b07c54bbe0978348a5d7016402e81d4a51303c401351c18ab21cdc8e047b9840e1ee2094c1292e3d49a607080f509e111c6a5f84709a6707dc69952398d9e0ec42be8726a44f051c747460f8c1e2f521e0c48707812f669bf8d668c1f183c5ec521f806a0a3a129c2530c7d47c63538546a3c715945dc51a9ac622d5a8d2c0df2d31149e3698526a3431b441a3834904ee0594976519b8a8e1c04356518d8882140c2fa4b0d961a31c28c3c3af01ed45ee1d283a701ed45062c581f90a9944ce0ff80f6802f185400b50b5ae125afa850d4e309b6414282fc6f12a113a0e12a962e928315444a045798aa216c42bc84e0802f2ee400b8abd0da62eb4a98945485831b4417182e50581005e369801721dd24e63978e8291b71924a7440178da2005c36983031d262ee435f88db17aa317449c8a4517862eb4ada945491b72ee435f88db175a1b4c5229455204b56d406e8bc32dda2dc246dcbb917062eb446d915720be2dc41c1831706f203ac8f88bc29e6f15f427049398aee3a9c1d884e091b70e1c82f48838aea124c2a34017802e2f2a308d1b3069d0fb613a974687a7136c6864239870603aa09ec56523d620cca0f404985f60f4c1df40179e6e1b4ca2a8bb916e20c44378893d127218448ab88db11121f6492a8bad0092455c44488330d7e1abc27c813d236e220c1f68239002d3cde8128f3707264284af34f37a04a2e0c85a8f3717a942d61bc83a92cb64286075817317864f845dc4f37862e417ca0a8383111203ac46e8847178605cc5dc8d511e6d417ea0a8893100624ec8ad50418dde5bca819c6ed23f5409e1ce80f6a04b2eb436994552bca2af27f7c3772edd30ce2ad8c328eeb05a43ba4fe386fe02ec2ad81d09f4f1cdc111822c9f43191c7524b058ab62c127a4c6650cce03da654cca927813caead3834e9e2b1ac4a6c4edf87320dd436794e320a259aca2c4845908a14d2741ce830e453afe36686630e553a8e07180f3044d3a560c18cf49cd34eb41f04e618e620f2c7344d198e4a0b941f14d0fa54a47e42be8ea69a131c9cb3e87249a0b0de418b83a9075a5bc4b6d4cf784aa334609b8b0098bb0ebca0b4b078d8e3a0ca4d4a8389222a0a580d4572bda231253ec37f14f92b1697e82be950346cc74a49f58d4e1aac4fa4a7994f203dc08693bc8cdf07dcb41425b8cde096c56283992f0e0d447304a7f94be57ca417c2092a2919be4178b8a8b87170c36795e729c619bc2be8194944b191c949482f958a096c4178a7f016633dc5128d0915022c1c3238aff89f217c253fc3990e6222dc34f869926c20eb4b338725003229b608c921a905f20bc2754a2594da3342417cac504b6170c4178a7f0c523a4c2928151144a297c8034a25960e2b5c57f8b01144a1afcada4a7f8e6222dc31488e39d2622a62928e5e905f20bc562825b0c523a4c53f841f0a4a05448a09007082a238c4544a7f87325e1c111930b0a4a3c34828857d019920be562825b0b86346462e8d051a1e1afcada8a7e8b8715dc2e14019803220ba74cc0191d313a7600c93f49d0700649e542478032091a734c0192685398600c95f68507006414143cd80320f321efc01907bd162600c8588802300640084d158032489a689c01928c9033600c80cc87a300641e84d1180325e0a686c0192db9342e00c972e9a0f0064b484d038032417a680c01926d133ee00c92ea99f30064b454cf580325da21d1c019074533ce00c975c8ff300643fc4ca78032530a630c0192349315e00c8fa6872b00641ca44df8032137a629c0192e19301e00c93aa980b0064adc431d80320c72600c019243d2e2600c9472960700649ec4a798032500a3a7c0190e9d277e00c91a090ab006497c47cd80324bca07bc01901ed138600c84e0806f006401b473d8c9e33e212dcb8b16ee096c3e68c610e5a2b1442a873d0c8e2ac45c8820d016647642ae95dc8e7b096c3e68ac510aa02cc68a8b0318ba3a8c10689df0f361d1c39e8c0702e60ddcb2d49df906a47ac6824863a95655723e6c25b18c21cb435b8ac510aa1f3443185571e1602cc323888110721e7c4ef8a390166081c0a081ad23d6315c14e8c0493bf02cc5128aff2bde2b5a431c7cd0c8e2154059874710c62e2453c841513be1a4427c96c30b9d297e0a3814114bd2e26562891f86ee33ea3e6c72d0d6e2b1462e87cd0c8a192460394090aae33d23e6c0b314fe57bc682425b98c21adc562872d116e2e4c323837910aa02cc12d88810dea20e43e6891f18a6300412b9658923f02cc20a9027194e198c48f425b98c21adc562872d19e622dc5c986470caa096c4978613171210545f096091a1933ce6308ac506f25c741d496570c5e37d253cc0b319e6314caf78a7899ff251c9fc4cfd8c923dd267dc2892cad318642a8c6119ed33e612b93b698c333e43238b970d7e02ccaed8c610dad33e605995971a1133de68c8cd198ba580453f4ca9a3321822653ccf7071e341a631d40b12511d2e103813f0e95317e248854a958b2e2c5628b6498b719249294c59a74e152a622c657235130ce00c80bb28ae4ec43fc81d28773) (ReplayFast.packedGroup 6 0x40a458e4a878e36170e1cc85c3116b198c45a497195e2535c65b471b802e25c438d8a8716ea2a3e37896e0950f4dac60749718e36514c6078a8f12e2483c9184971a08a333238dc6bb0dda25c45438bcb0e36349c8ddc6bb0aca46ea907c65510de1cec907809b016a3a541ca8ccf0d52251c0c39424950f514ca848a870d76551c5cd8b6701ba28ea543d5092a2e497c4459453181e1abc32a9705241e1a74a9282ff11063a9454386491d53580468f4883a9e615644418ea8aa4b195492f88890fca0dec7d382bf070609eca925547a4be2224376951eaa13303ca8b94f32e0a1a7c34d9508aa2f514c7d09516aa8b0d046678496aa73579468f5525a68a2dc2a8fc64d2c41545e38d8b0b29ae347aa8ad75f1a3d514ea298b60aa131954907886f0e76333c6888e9493cb1b6c4f28890a8a71b4ca2a8fa128a53a56144890f1d9e3fbc26a8e94a8a7514c38d8c6c981f5424a8a8b61002e594c6075515aa122f52a86c5b92bd5542600b9508981f303c4f88c18a1933b1c22990c8aa13269c7525503a9ae3262a7cca8b149a542444454f785e20f8aa69c09d0142152a69dc37d2ad1320e8d580188c230c5c308836c9453178c5144b1d8dae1afc35e8c83163a534c69d44d389a618ea8fbc0f523ed09d613a834e9dff1a9c77f54e5ae2e4a7c1a2427384e650c2a6dc737073e4144850923925e651ca1efc39f0d9e0f7aa6bc1472a4e568436a54d3828e3ffaa61c6490cfd52f63779260a9771bc45ba54b98de22bbaa5bd77f14b952ce38482c6a96307e407b50ed8d0643b2a55c4910ed252a62678f069e573cacaa954a788ee3c32a51d4bf2d3d528605795b2a93f026ca4f43bd8c960ef2a4ec09f2939527e7a885daa93b0c0c04d949c931b17a44c6549d82ee176aa48c3b1230d4b6e2cf84df075e3a9a91ed311240e0b0a11dd2db247a08eaa46cabf174a02945a34ca98b7232a2a45cf45167140368068b40a8f30a2c07b54738cd619a407b514d96d22dc48a68b66856301641584d2d8c9234b2806cb3d22a22cfa58cc64920192c3e58c8b0f09fa2c42a36c64b0c8e2d0a38bc4910aa627bc2a586a70e2e1da258cc4fb09f22c620aec41502b951a617d8b3297eb1bbc3788bf4a45b138c44b4b2f8d9a19542dc88bd165e4b328cfc647245921ee325887a866f1be419b9751233d4e56b6b8746a42b1b3c1a4929f0e4d406e9ca8df49e6b3cd490a80029d6b065c0fb81f90e4d09b61368fbf1d6a05ac80d4fcf9f663f3aa31d46306d95196207841316152b361088acca597005c930527d89b63c1a927c6470c962fda916c64b184d069e10381a6959b081c566427f842209fa6bac6ed0dde35d2853c4152b6210ba754c76d01ed39c62dc946f1b661802184c1190611285650a816b1ce130ae3258647185539d673a8ea91d213bae77590a702de3fd2073c5c101cd47ee8d28c58861354bc184519f880a00da83fc64b0c8e29627d5d5cf0971039e4a380e7013e4b2a75bceb720fe4272778c18b0aaa13fc24a854c8a0b201caec94c510a614123a1c5bf0e863bc26bec0e101c619c2073c9470c6a18ac0738faa8ea31bb43a8453b8a7635f221fc3fd087e3c1a8a6c61513e1361e3299377282e18ea307c60f1b0d34c632486471a6142ae39986e8a13f1924927507f88a6427a223c4472a8e50fc07a8252a09f17a431e50298dde1bc46614d71a4fa35c27e3c65b23f53ec60f4907e9f5716fc965919f0ce13bc624793769ae75a1c2a44d638de233324d3c64b0c92269a29dc53b1ae6157c6b14d7d8a7635f26b5d14d0c3735ac30d922d0abe359273ad02902de05b47d54e6f9cea39bc2298f3500063bc40d08fb09de33f142298fc69d8342ac778816d209d2bee7a48afa9d533b047545463a3660d12892d4630bae17648925463a1ba17548735431825a18f2a0bc2eb051d45e69659179025a16fc8cf52cb8c7a18fc05089468b5f16bc965540ba16e3d5c14b90d4a80f442c88484531da9501607080f10451500e7528bb2a7f313342d853a582324e929fac113011d4f869aa948729354f6608b84f08b931acc40388530826172434894c492831b3c4a053d787524bd29e6c6cf125148eeb9f923b24b14f2e3268ea4a7931b54428c8891116219c42853bd813e026ca6b47b78aa21eda9d6d053275704dc58253a7813e026c162537faa663b2a53fc25514fd4dbe1bf80bb28192a1e54388db153540ae357874697fb08245fe4029918a00a453e4af588ee18a2539c8db1985288e5118af514e529fe81588c494bf297c53f8ad694c7232c5814a1f94c6287a515ca2b2b9a536c67442c185c20b029b4c37b28d948be361922ea15b03ec85646618d0619820a6c1f702994d863239478921f0ddc48743f987f24642246c5530919484608b9210a4731cbc91c4f39812a3ce29a4c3672cd50a7635a829c889b0d4422648518d6221429a1c6ed2585480e0329202a6530194a344d1181363442438c04110e1228e24c88a28cc31bcc3304a0985ea2822915c1052f71284632a978085b70b6c5084cf98de253e2570d67f19f128ae57c8a2b04222c9a50fca1f15c127d635189f4930f224c401888f0e9a0bec4c3922aa4eb0bec93a4b0588122c12186c12502a50ac6158830c9e2f13f42b58f169aa32cec17d8b7a97b335445ec531583fa07ec3934f79831e)) (q (ReplayFast.packedGroup 6 0x53143488f14a53b0dec1ef48a18aca1b0c37695d727c62282282c6b10a094a0e27b977ca4fb2dec2098b76a40343f490094af069203c40b352718dda52ea7d5cfab09d53f6e32c92f087831b2c35b83c106893ece0018fb305323f6a932ca3b082a28f290ad09b16a90bce1798a309a8f00c418c9214950348745404a8d951a351c1048b14889b0c5c1c9844d2bcd48c637c870707c947c6850858529c5123e8d98d7287a7194c1e9848f080d468607084dea30f56c49b0415d8d6205727d2c6ed2af121b618b93f08ea31bb47d245cf8d8a196c3a84445a332111425c45058a0a1a2c346886d0b9d0096345868d0166582c30b80248ea315943a84d4f9a6e10546a74d6b8b0635aa70bc6ed1c2e327412b8c2ea2e315fc07b4d278ca64ffc248871685e7095c519401f892249046c3801f05e534466888d26a2db194c24884dd1e0e1a9c4f793ff03f217da159c657056601228a6c287088143b604f809b058542d691c86cf25b5334e23684b88823104c2088cd2a0ab006c01784252ea13f1e3768fc6a0a7027c9325043884a2b04b6c500f9e92003a46bc18706e11c5e93e863a8c0329f446282852705119694191fe875711941bc8f790d4e0eaa232c6530ab60de423295e91ef111960c5871688831554b8488d6887f1824232860087a7110421f43ad8ab6195ca6f837d0e6255d4622869f075a45b48b880bb28ae415409283d320a60f8a1e9d2a50ed21c849ff43ad8e620df41cc83ad2cda599c1e987249f63410c7d8900ea08707840f29042a0bb5c7c9205053aaea1c9c39281f905ca1f3274ace95278941160ff81f72169122e554946f051a00da1cac48b07293de624896fe8757156c248876912ce3de41d550378ab612440c2854a9f1b048cb5f4f5d806a55da7a9d70307293c4e12a89a29e134964789835a891b12346304d6384be01b26a2c74d181134760ba94cc9a0f10242e64c6b9eba17747c64c098922154c32992412ea2043433c865928f63c2431f857f28f12b8612a8f44921f1ac43238746891b0a34570418d8b72194c43e890f0922123494e8339050e00dc0c68c0497eb1bbca5c4bf390be5304971825717e9243e05c841d248121f62488341121e1a9c43e4b2d8dda2c6e3589324961b30dcb298bf296171da49ff865927b92b1e209905293cb1bb44c3c6ef179125c614493e4809325c40248b0b2a7231b24b8c06d009225c400b8649161a27942e189870d7e1b5436b86f1111e1d3458d9531158e351258dcaf1163a454c56749e5802e324453789e4961b005c57c8cdd189a1afc36a88891066556c66c498780922c6c64095e51a7125c60248c09002e19242e18b2d18d61afc36a86d70dde1bc4586872f0d9e25c48148b1d130e308a4b8c01700924f5c4b84c6b802e31ac6404b2d802e3a9458d8b2d0d7e1b5c37786f116424f5c5784c6b999a051c69c4c09809201b4626801700da012457c94d719b125c64b88c3c97cb1bb46b14b1d862e3d12586cea51a9a341c64c4a118e5e2842563c20d13c9284691c86cf28e61c8caa0857b230d1ff620a850a8b871abc3fd87fd21da217a024c5c3163a005c0368be5161a302418b83a927e2269c5088ac7188e31ac5f1820d0091302658e8d1c8b872c7400b8d1d062e170c4d38a1116a22b1eb298ccd028e3022508cac715b1170e39d8a11284a4fc443785c3003a07dc0ca939f199e15d424991f09a3b005c3238f53206e33340a38cab0de21b5c35f8d1ca06f30d437896f318cd3d4e8228aea9e8b4fc48f6886e98ef051c19385c727d52f9600b8fa0963b2c7400b864d2ca640dc7a983a9062e1a1420a93f116752c7681b8f530c9a005c0368685082a312456d83a9002e2f947a28c7727ae22d463a86ef16392f9617a82fb10de2f9281bc64d002e1a1420a8fff802e41145b44d0b8b72342a7a9c64d002e1a1420a94029e8b083443f4ef98a5645da342c6af27921a1434194d89dbf1bb43a34d279d4a2d82563d653158d30ce3238c329a233a94b6a88ae9a0f051c666cfff0d061a3cad740a584ae02947a94c338c9231b2607c11309dd218e0a28862831b00740c64ba386fe30ca5bac31b23412a1e358905c9443036c97944a58d6612920c6c0e50319264e1cf92f891cb3b7caf348d7a9a6264a43ec8e511ad1f6e36187da8e37067451045e3833a178a0a6d0370299170e0858d1080db1c6ca7f871b20a2170c17290a1002e01b41be86d30c422a1c32a887d1a0e086c581809f058921f682882e50e620e7c85094e3033a0ed4a738d0d29b607e40fe852320ae4234858812124e23be443e92b103952a1e38d85c320a20b949ce45c38e364144331871b002e01b41cf873124364144116821b0da61884a4e947280db1c6c357806d20a2196458c936b0b86201c36b874d0d7a198c7a28ba28b871bc48a6406d8e362a1c8288659134e01b42e1965329162ccc3a693308b87269c3578ccd169501b638d8a8700da538c2ae90510d9e1b4c1ba94592bce4d242e18b7504ae508447c84f514612dd66078e148b872d444f88b5280db1c6c1cf8a8725ea269c2e1806d2ca62cf45fa96fa80db269c5aa86bf00da2d5a543c71b0d5e2a1c828865916ea269c5b88ccd8de25382607c6630c412dd6a7190510d9e1b4c1ba94592bce4d240a88a8b0a46375a543c71b150e269c1cf92f5116a) (q (ReplayFast.packedGroup 6 0x43bc310825f032252ac2c1861b2166063c8694191981a43bc310825f2aa2173c70b81ae814b0e4c008837528b20a3418b94530252551436786a32bce16bc1458faf26d6113437c862f0c62194caa68337014a06442a387c12cea162a052c62121de55341ec85470aea03dc11283e3010602921ecc62121de065400e80c5014b097c55f8bd3168e2d7c0528ba4866f0e4c22696ed0ede064612f862121de30ac2c1861b1ad643cc8698c9b14c21774218418fa9b62a92094c39306ea0c5ca314011a8b20c5c7d7936b2bce0e4c1ba801102521bfc37b93c12a9a3d2408c8cfb07c504a69b586d10b72064400b8011031e53fc2d79459051a0c5c7d795e707260dd4356813304be01b432980052646226c2c18611236610cc2f483d907b604a40ca80df03ae4e3c19b841d09721d24b218e750f8e434c82c9009223a3bec08e8014866f00dc1fd8336825300143298133030604a47a48037016256f42104129adb202dc09484b883231134a7f818f03221cdc2b141af90be21649984191831e16e436885af28b20c5c9b595e707260dd4226954d0322182c74981af0d5a54b4099862f2dde46342ff41af889a4dac008819128aa1ed4749844f04be0dd41c995e72a9a063c2d783171f5e51641da86ff1c124f047a487cd024a05446f281af02a65bbc0ce8d931bf200e419a8a131bcd1f366e18a2d2436087c04181d48f6b58d45e9419186ea0e4caf3936b2a9a00440c785b90da20c5c22681912b4e1ed48aa834f0d5a1bfc51693c10bd237720c8c39326d6516414581910edf4e747d34191a9fe11340c785628023063ca7f85af28b20a2c18b8faf26d6579c1c98375089a18c431b8011060e1dbc385954d07c603dc0d7858904be403c03681911f4e158a3b7d5e7062e16e436886f70d5a04cc202818f0a05158e6ba92f880235164a7f8631031e16e436885af051a0c5c9b595e707260dd406f80e30ac61bdc356840508064554008821f232210822b1d4590c6e579c1c98375089a1c2c536876f04be037c3da8191002e158c70c8e131c16370c3878a2e8ac7064447c85450dda497ca7c8dd08a8b2984a818d4c8323097c5168562831f53fc2dc86d128b20c5c9b595e707261134b768191031e124431b8f3b0a8a1ab412f8049145a05442b1cdc31ba229845e9418f8da2579c0c8818f0f9a588ca2c96ed1c561a742dc94ff0b5e0a2c9b5839306ea11341aa8151004e10cca4686f90e6e0f641ed93c10a4617ec2b18a2d26922a2c00b8d108ac740148018fc91fe63f942b18ffd09861fcaa46c1512646097c0248a2d2a9e030ca46554fa73a0f8a3e6d5e7031e1b4418b85b90b5e51641458faf07260dd42a386ad0dfe1bdc9e08cfb0f9a0f8aa46d48d000516be37d839306ea579c2d781b507c64dac382870123824b4c45b94a4a5f32f3c5e98bb116be4be452445afa6d65164145939d06ea0e4caf3936b0df6553438087050b5e0f8aaa6d2c12add4fee9fd9400aa9319648ad55478dea580c36b553984225c6a38ad1dd2ae21c52963c145258e345e3ec88332a7123f647e8d1698ef20cc3ec8c772c2555161ba9530a38f04fc10491c6aa730c9434a9610aa630c5ca518610aa5f0e0c436523b9eba55124e0ce311381360635a85b698bb36045c142758d561a8c13a466d8cda48e462e80f6a15f200c3f087ed2475373e1bb828926d92b763768a2f1b9d2b5e56b8ad915ba5a5c56d45f385de42bc19585f2aa4b01ac04c84bd246d545e082829925fe081c17e550983aa07440928de4a9b723e4104942088eb11d4baa5487842224d26b8c017115d2f666b88bd91ac14e563239394a26f194ca554f79a84a1aa41a049679166345a2d1c3790ca63de44b3869d0b4517f627c85fc9087159427c9221108622ac458883310ba5ac48f541558d6a055215dc059226e16d415d85a2a63f179ca43447181fe4c7a139d4bf04e611c2a6cc25b1731534e1b2946a80271de43a285170986004c73e4d7197b235c2a66c1f103e6571a710c4011c41531614282c4a20b2cf417d8b7ca2073b4c88284532205500e0ea940303a5245632d8914a983101424b527da4fa2e0aa5dd7192b3552e61718df4a15728c4b658a369eff03dc97b81f1090d3df636590aa9cef3dfc73b84531ef9522e7f58e8708a63fa2003c2cd000d51ee9aa94870e45432676385c51db9418637e86fb02c6074c0f68de0a07f41840b68453207d431e86490c6a59f0b2c9674671899e19c28dec6cf073e5394a714007800e56926b9c5551ae52a965528a5a9b0b437426190e29b030bec5a14d7994620bec51b4c2ba37a36122e7cd791b0236146af8c2b0b9d3c3e1bf8f0ea8f35cd4b908df4a8a752fcb9a836aa893005c30d54338aa6300a8edd1db2865500e0f68f00a3b7476ca7751bda37a35e29f5c6b727d54bbe97786aca37b574c6af8d311b0215948de53eb8e5a25429f1d64b28925aa2373c6cb0e661b9a9eec6ef0abe316a9e4c53f0b090f7e1be83dea6c315942c894492ae54d263258a4c88670c5c219836ca09f16e46d9904ea2f354bc8bc533194922f3c5ed8abf2c962ef2992d27f2b065b02568cc17028e2b423b9c4fb0ee54be632392f5168e4be49b58b72a5f3191c0a286b10b6e3a3caec885909ee13ec20a8bc726e22e9297ac2571b454bce3768f14a5b747ac8ed964a9e2b) (ReplayFast.packedGroup 6 0x1eba022c1231c3a059c8d980e520d606841c690df07fa13448cc8247087e42dc31b804521a90e46091971f21b600ec03a844f2a36466499e91b321be4624835819d0719085610a90d90076024c03280ab26c6203c9198761246e029c1678291060e435a1a6c075040605bc7eb834d1df905f61ab809507220d5c04a817d0fde485c2b74423a1c211cca9443e78ace41aa17bd093113e3b2a10ad71f21b5036e8d9906a815704340898f571d96108c52e842301b6439c0898ecb022e424c0868f570232435c07c87530eaa1d5c4028761042a113c26082f71fae20a487180ab1f46436c22b90e50bce3914a1f83e721be127425f84848157113c76580650076024ca8d8d8500be48ac23890d921aa02ac85b90a925fe12640ce81a1236a525c83540ab883e12649478291015520a676590e10076167c41490dd2a36115402f90e517a2126485480ab216e0a4414a928f21a920a6870844f1052436c98f845721c913063e790e0842b438421180db21ce044c7658117212604347ab811921ae03e43e782f71fae130422f8afd21be0854871859f04b6469257ec0f90232435c0868f57022e424c0898ecb01b6439c21187cf05ee3f5c95584c0842b045c84980db21ce1f3c07c811921ae04347ab81131d96108c17b8fd70eb21ea43a9806501be035c16782cb21b2435457e8215033a0684835812529292bf608c82f921ad0bde3ac87a90eaa1d843a980651c36387c0d29229275e085c10a90ad05ee435431b925301ae437a3e7c1df03ba438cbda90d8898343743ac87a90846036c87381131d96019408b9093021a3d5c08c90d701f2037c26084bd1b0a437c2cf97b50a52436483583b7270113063a9809324564364bda90e30026487481a442382263b2c08b909301be0f3a06dc1131d9604347ab803b022e424c07c84230f9e438c260951b01b601f444fcefd02de4a8c7eb40db8982437426287cf21c6046486b82d102263b2c032810d1eae024c08b909301f21d4c06d881b03b241aa260d0e10f9e438c21190db0232435c16881131d9601940868f570076045c849845f1616466486f84c1093a227c83580db14b91f3e08b909303be04347ab81131d96131c07c811921ae0b44870842321b6019499c87572786439423b80df15fa546c3e78c0b2332437c9df829123f92c2e089811701c6037c9af8efc95fb3b2c8498f1d079f3bf40b78b0a81b71d543b087530846436c08c90d705a2044c7658065021a3d5c01d8093022e424c07c80db2456206c86c81db206a04ac57e849d21be150c1e7819b033a42b45c4c36721a92bf605580a9052a0674a4b90d481b7037c07080db098a130486e90df2a6e150c26f91aa884743847d190dd098a046486b82d102263b2c032810d1eae024c08b909301f211ac57e876b0ec2108c3e74b0ba43a3f5a211c0610076108c8fe82910156126420f47cf81263b2c032881b0f9e1dac3b0803b21ae42dca8b920295fb045c84981d903b641ac8d990348847108c56084990ece3f5a552c6b1288d29ee6ee870a93df18344e047698d9e4d4cae347178176490442a84910cae1da4805863f0d4e1aa434d86a1050a27bc38b8d130269299e32b83ad188a537c10f821b0d3651cc3b44a5f83a609ec9f64a158d361da22d7c3110db639fca8285af112527969b9901a91371b8c88b4855831214044f747f38caa0dfc1639327016a45323f8c16f26591f3612f830521891f0652f8a7b15fa04fc62a47bd956a2d4c09f8a3c8f6b2e2400c93e88edf3fcc7db8fd51f923f943de8fde8e2f156c42a85468c630e0c0b995548c4b1a3434794ec8c37062ca2745cf8d6a4b0c38886f504060bd43f094572a7e23122a2c6b50de2192498092c30dea1f8c10185448b5f09544018cd08b170e0c39387250aba19648ec83b9876e19f211ec23d026e49643eb87d90fc61fec1dc9344847b156c05d837f28ae074c101823c8ac71acc8be45458fc23c2229dc20319f9147e080921289174d947a44431967653ac51843db8a3a2c1a1eccc89190213ec8ab88891066211c8f593ab236d0e4e2b2923f24410e361f5849d112a5b9c0544337899a44ca186d437061a0752146cc4f14ce08446494225942a3ecc7e741af8a56160a0c8c51f0c49063e69a95731a6d02965688bec8023029400b8375002216bc9b58393089a188412f806d0ca6063c70a90cb2646226c3989531002e1a8c35086b91a4e1b542c1888921a6219c29d916517b1063e052936b04be01b4329844d0022188400b837528b20a3418b94530b5e0a2c7d795e70726063c991889b0e6206441a2834f1d423fc41ed86a10d72349c36a85831112222c42381af003a061c09288f9044a39d4179c2f31489089631082311afa148c19b41af9a4e194c35781af032a03cc783848104490cde8a48544844b279476d900c835f18840d780b70a46542487841af8ce2122a0c8d1b32bcd063e052806d002e0dd4a2c828d062e0044a2983930d32390c712834f05b2063c3f887b32b49063e00b83931c861a6c34e865328b20a2caf38355076a0e2c1c681eb03ba1c345858e651c06569c38b821f0b110296008936b089a029487786210253097c8a28e14814b0dd4a2c828d062e0044a2985af26d60e4c22681292a8a1a8436780a50e16226c1ed818f2dda160c30d90ef0c42097c8a290d2831f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7962d284f083b3011c7eb81ef03ea0f9c84941bf88ba4662054c5ad0152424a0bdc4a700863c0c849414f8156438426480878b5a13c2021c4c90156010c765847909dd010e02190dd008e3f5c00480ab00ea040404387530eb21ea40a7819d034a3d5c19091f51dde150ca8d90e3002640d40fa93b31a2a0a241bb9422829f132405584f1015300242c7859f042e077c87140878202011c7eb803d09920024055807d089e13ba021d0dd0406011c7eb800920d6047c0cf81d900863b2c01e8101010e1e9c3d287570f1a01f40bd80a92a35021e10190dd00863b2c08080471fae00f483581d9033e132424080090156085c2c784ed089e11ac03e856721b61d4c3ab96630e8a1de4043909526c640d40fe8d84808741ac2648047015611e41f884ed21c6169c0218f57009e234c05f40878156345426480471fae1e3c98b808721ae30041718ecc810f011c7eb811f03b21e3c0bd852b015634540a790e70012021c86c82e921c206fc86e83fd08be51c42dc8448837f076404a806b098a099a0a7c00905ca0bc486b808721b102a62959174810f04149744043808e3f5c0218093098601ac2c78009023e07940d190e10b5a424c07e90bd26b6484c3d2829105921e340bd93170a560d5413e8897243e435202bc46726bd011e0a8805721b6011c7ab81bf212606dc83581d9038e053c0ce858f001202ac70e82691d96010408082170f4e1d5c03e844f2a36438426584ef096e39b202bc0471eae06fc84981b720d607640e38057033a053c7d18087011311bc76540878b1e002470e8101042e1e9c3d48757010e42dc1b990d721c2444c7364087a29612cc70e902d055a0aec86b90d51b0a4862023c08720d606e402390db029e3874870846b1cda12c420f40878112424c0438ecb007603ec02390db029e06742c78009217a1e9c3d287570ec23c74054844f09325d92044c2f7029d021e023842321b5011e02380fb01fa02247654047829e438404390350f46011c204819d0b1e00240558ecb0b5a424c5ca87a70f4a1d5c3b08f1d255e02a4a8d90e50932076e265925a810f43840a7819d0b1e00240558123253e438c0438ecb0b5a424c0ef82170f4e1d5c1c88f1c829f0024123844f069a436c0a781db033a085424c84ab1eae011c1b183859e3a03ec9bc4215842a053a0edc14f0156076c255878083b7076c1b1cecb04d31e8c87041db848e3d5c0a784c903b6091c2278009029e132405584f1093212b4148937c83b7113c7ab80091e3a1d543b080ab216e13c424c84ad21520a44a0590d7258230020a7c34d21b6091c22780ab21be076c09180871d96438423b90e506c6053c02b805d04d23d5a1b1c34d21b602ac0ed80871d96010486f8247089e00240ce83631eae3c7407d849d26f10d8e0ed8123253e438c86f80091bee06dc835854b0a5a29020edd03521be076c8704269a16e171420c41db869a436c12380090f46117c76590dd097a4b84123845f21ba145c13490e280cf133402090dd0606019c00480ab0202076c50992af1f521d4c892878b10365ed416490d901ee0e140fc947720d509a6266824708be437425e834d21b61e8c765804107d6113c05583630ea6201413484f086c73b2c0048080869b091c23590e0848f1484870421581560852114c0090b061f1c8714215899213c20d0c4cd09e1011614c94b6801343840048f5701b63b2c0229093015616b40d08229261a07bc8719035042a113c22f846b21ba361486d851707d210dc40b875d23fd08560229093015616b40d0938f0451068602290930b5a00247ab80db1d9600ec07d80ab033a068427984eb0976132c264849921ba437c05483ef06c507167d190dc834311ac86d845f21ba0fa423b90e5089e067402290930b5a00247ab80db1d9647fc0048f5701b63b2c01d80fb01561d4c3aa87450ec2517c05490e70932133c2784089a576424a004c045212606841e780b700123b2c04490e080130f3c25590df096e12641a68045212606840d8906b037e3f5c08f81c5033a38740b5903521c248241238215078a0f5487190d921ae12fc29682cf020600221e7c34d09d6011484981a1038a06fc7eb838d1d9605ac81a90e1069a482410a90e321ee07bc04d847721ca0f3c06683cb07ba439c394912528ea4b9c86c43cf808a424c0d081bf1fae0e3476590e121ee437423590db07d211dc872844f038a05ac81a834d241208546c281b120d6091c0f7803d012a047c04d90d702064ca434b91b9059233cc892438daa6611e4870434d808a0bdc84941a1808a424c05581a104520bde2d690e083434c447658045212607bc81a816b034108560f7929f025e46f410a4247808a424c05581ef045e07940f190e321b24a7c1cf812f042b123c2c141a1a61e3f5a022c04502fb3b2c06dd0e108f202ac0474045808a01d410190e105ee05bc7eb8efd01b605f40a881fb033a03cc83590e302460404b8f90db008249cc1a397310d9656f49d185230a4a3d5c271838d092e437a0bec07504060f3a06dc075040646cc77e404580ea080c87082f721c605bc7eb8efd0246040470e86ab0d4a1aa41a68f5700760cf418b831921b25c7c86d8391008a43746c2928901b600ec87181df020206841c690df21b200ec8718065042a091c86a924702f9091e049828f0c6e0a4487380a705ba) (ReplayFast.packedGroup 6 0x3da03dc57712520bc4753406b8a46397a033c731060e0e8cb80404fa05e3b1c0b6908e80971c1c37c8e692461010e518892d146d002607082e52ef10016870800508be0022002c043000a424c05592c521c1010e2658009a1c2013c00290930096010c86f80471fae00240559387037e04bc986906b21c6153c2968a28809f0014849804b03de43849c381bf025e16b40029093015608bc8de8d730451012e06d903521ba010c86f80471fae0024765803d00ce012c02785128097011c7eb804b206a047402190df21ba0fbc25e8009089e01ac8718e7d26a21dea035c0052306424a033c06b1d96012c81a90dd000a424c28b90e321c2019c227918280cf437400290930086437c004918f00ce14ac259920d1eae207c3ab8f1c80d7011c7eb8ecb007a012c81a811d0086437c86e84bd000a424c00490db2a360854871918f0a56483440f87570101019e00290930b4202ac0d0404b808e3f5c81a811d0086437c86e84bd000a424c00480ab0932012c86d849d1eae0e34a8d821521c613340f24057802e2f4a027c813102e17ac3ae80c91d79012e24c8005212643842359390800b019c0ef804321be011c7eb800900f6436c025800521c2013c227847908be3b2c86e810100fa1d5ca92404fa1c2001403d90db00ce077c02190df008e3f5c0048089009e021c7ab80fd093a1d9c0a787630ebe1d842af877d01ae01acbb5806521ba40d476584cb03ea015a043d0e100f602a486e80871d12546a054c08901524382043c005008e3f5c03d90db0096019c0ef804321be002404395250eae032a027c089009e4384002804321be01ec86d83eb008e3f5c0258067097e077c00480bf1eae02a486e80872a4a01ac3ab881d0906103c065c07d02f902a602180ab1c3a02a205fc3eb093a1d9cb73848281534cf41ff80210066132c0549483096a3bb437e81bb0332502405e40a9896e0fd4a1b406b800a010c86f8067097e077c04c806b010e1daa044c04f0086437c03d90db07d6019c0238fd720d614b428887951046225424e840f1eae159c9bf404f808e3f5c03d90db0096019c02190df0012013c835811f033e14b4044814a809f438403d90db00ce077c02190df008e3f5c0048e1d0196163c0a78f57017e04040828ecb21ae013c8898e6d056a02a205fc009008e3f5c02190df00ce077c03d90db0196163c0a78f5721c202fc81a8e890255053e24e8fd8825743842d3858f000a011c7eb807b21b6012c02190df00ce12fc0ef855d0132002476580650a3e48dc0ce87572b4e01f42a3951b09fe4cf205fd0e10196169c2d5858f000a011c7eb807b21b6012c02190df00ce12fc0ef8099001202ac70e811d0eea053c408819d1eae145c86e933d006600841ff8199017e3c2c05e40cba1c2001402190df00f6436c1f580471fae012c03384bf03be026405584eb09e6126426590dd00d6021c91b876b10161d8420b87672a363a247ab40a983761d22044c5df0a2100160be80cb008e3f5c03d90db0096010c86f8067097e0024002844f00fa1d4c09590dd1f52004c870903508ee02240af90e521ae0c0c0669124800b01d403d90db008602ac05484572a364394265844b0bce001492d40a980f6438406580471fae436c025800900fa1d643d48521015206743e0415f8086437c0fa88ed03b104ae22f90e0811302ac16782cb05a2436486a90e7013e4c6203dc067008e3f5c044903502565dac2f5875908de01ec765412b8a2e0712044c089089e057c02190df00ce12fc0ef8099001238742378ecb00ca04040bd906b03ea068c87290e11f4604ac86e852b07de569c0cd81e90a3e54942c7855f246610f42e986270dba22dc27541e9813a02ac16480f7099e439c16e82d717124362095cfa321ba11bc0bd906b040604ac02190df011211bc765810100ca113c0af8067097e077c04c80090a3e1dac2c7881d241a1264275412b825607d404e804701560b2407b84cf21ce0b4416e82d721ae436486a938306ce525c1be8083266d068e22a81c482f73b2c0238fd70086437c033852d203d02260af817b20d602740d181f50112010c86f8067097e077c0238fd7001202ac032803d020201f43a987590e8a201406b87a90592085c07b84cb21ba0fbc289855f0911068e03380471fae002481a846f1d9600f4080807d0ea6004c0e2417b80ce010c86f80471fae14b42b3808882bf011c7eb819d034a47d47ab414f893a15ca033d0e100ce438a043c0fd02024dfc7ab406781561334033859f09e5019e235844f0086437c04390dd097a01ac04c80471fae002405590db099a11e423b8ecb21ca04047d492af060644943a987cf10360b2407b81f903fa41ac81a819f00cd021e055808681f745042c1408789ae167c95a4043a1c24aac07d8f57010e424c0238fd7034a05ec86d804b21c2002402184991de63b2ca8d838481f712ac043909321c24aac0214087a1c202ac07d8f57099212ac04340fb82f6438477980fb089e4664a8d40fb808e43840bd8fd701f641ac0d18ef31d96436c0258009070a12640a740fb812605ec86d90e1008e3f5c00481bf206a04740af90e303d21fe4164824721ba361473e85170f06204440b80fb01fe4d8c76590d708a211648724247a556438210ace7d0a2e1e0c40b9362837f04ac9c3417ba1c206fc264846b02f5)) (q (ReplayFast.packedGroup 6 0x28cc2268a8914690eb65228017075a3e8452543ad802e291400894ff146a291c3788978825728cc52281571492005c0959653146104ae0ab8a49002228d400b8a3311820eb4525925f2e2247bc4448255026e04aa1d6c731075a41441cf90a1043619ac686443f99f228d221ec60b0c2e25a40594423842223f220cc69d13e9085e0f6821681530dfc05444178caa53121ffc44f0c250f1635083c487fb0dfca5043858e6e0e121fac07b1a1d00ae086802a87db16f41f643f18b460eaa1f5c1f729a5003e332800e87cf1bb484d43dd813e527a1ecd75118090f563778f16879f183454343c58d363bfa1c8c32b29450a8632582a081cf16e4073438581be28820a1c14709f605d4544814324910d3609f963c81672d3c51c80b316ca2e34ab38b8a816728e45c6834d089a2ddc1c8838307522e640598715172102ce1a68b4f070a0de45c680b32e3a1914af78b8a87230d342268b77062e0e1407588dd171e05cca6c8b8d07222a445c84391971a15ac1c28379069a5c7432282df17150e360a288e8870b28e45c58b8d156205041c68b77040e096c5cc80b32a1e2bfc41d88030f425ccc1df83bb034e06b45b2838302e60a6c1c2438d869a2d3c5c58b8d1472559c2268b64870b555459b43638c920d863579546869b2e4c12d8b99172e3a4c7d0432186a24a72186c175128a50b217bc91f16dd0b8e0869240854b191c69642418dde1bd43f686892e7650b42b682411e09092635a864b11010696171864f04ae0bec15286b504920c9c0d296ce85c7095c32790c085af0bec5c342c99cea0cc477542b5a9d61a3caf7424789f2562a114ced50dc63b620dccddb2061064e4318baa82ef185c545407b80f615dc39788bc80f715dc03d95c7070650f412387b70a3a53d42a886c70d6e06e40bb88cf13060ad401380f7022608a416486e305ae0d8419486ad0c26140473a81931dc642aa16bc07b048e1edc28e85510aee05dca7a81b92b8e0ad49e6943d2b6e29e431693d718b10b2603d82470f6e0aee28e89c484534f5c2a8807b279a15dc12381b90a9618b4adb863713d21404355817729ea50f43db851d2b8e0ad407b810d0396044c26f89830d6e1b1c01380cd27c2233c114841f04b639bc3098e7514350ad60fb8c5f1d3501ee12387b729ea48e4367807b09c2149214ecc6b1f3506e62bb85510992133c631417782a205dc35186990d8e27a40dc88cf0e5e1544a1d808082ef091c3db87a30aa215dca7a807b125205dc2a389e90eda06e427084df287e1254316894b2b6e04c430f962b04b609f66d082699ca2114c7244177848e24a4267807b0aee1cbc393819d0f6e1e8c2a89335026e53d427b869d0d56388413481b903ee06dcab484e109be033407b938d01f218bc96e825b0a4a0c34935803902ee501c73b90c71412029c3af87bb28c243ea134c6ab0e5e1a7471086a709ee091c4948577033a154499a87b7119e163c2a58637092218b44a5837f038e482c13480df09d24e343d18137004e054c93585250072096c13e81778dc6184c0bb8b43167622748c38b4484fb3ec475b94071cee431c50492ff26b61d7c81f87bb28c23b42134c07b048e15442bb854b1a2a1cbc393904506fe24a446784cf29ea15dc2a8903709de0f6c040426794b62fb40a28c16848f16b44a042298dc643f4a5782bd0701085e0d88a62842b288c56a41e9853a06b2097d62707520c5c750812f0ed1079668e85612b7d076682894ff0e5a0e7c8de8d472e4107162ab8f0a837f051c2b141a3862e3caa0d0c3972ad5067e5fc8c2f070e2ffa0ccca6117a905f6385869f06d505ee7a4859682bf1ad4b22414faa22557208fc6b31f490416a99950881b708445194067a5a6019a065c6470c9602fc5f580bf1866032c05f864718f23264a0a88891066036c54591eb1901036ea0a8889108e20cc35d898106fe02ec06d8c890e2e490432c840920264a0c28340db8db213ec9d640cb8c8e02fc63c8c330196192c5f5815101760f640a8885520b9032e32380bf18f229940658ae312263202065c647017e30cc3258beb0ab60dfc05d945703a6080c0f68647130230cc00b86db112221742cc8c910193468450840bf8c8e036c05f8105123e032205fc0db0c8e032c05f80c9023e04dc545814b154e58046a6414b9aa6505412a888902571f9406b40bf81b60a2432380cb0256353435d94151126200c05f8a7d1d06052a05fca8b2b96004418b82551e8a02fa0a5c6470196036c14494572a3a080c17a83bf002202fa095d6012b462a9c09b8a8b10fa505454d888909f620cc4238b050a0d0416323811f026e0414545411f802e39fa082c0cb01b60c44323810504aa0c8c3f08893023b005c36d4105a8ae080c2ad837f2a0e035c46287e70fca0bd444587fb077e474c05f86b91cc1036e323864b20fe580460a40d78ab60dfc05d8a5f14f9032e32486471d52427a064ca712c0232da05fcc4d19b2580453b40ab8206518401f92c8815302d416140898aae56da043c2fb1699020604480a9010e26640404089a9f6022417d80a90c8e021c0409551167a02ac82091a88157455c447874d111220cc17d80ab16720e3c59d40ab8c8e1a1420486471a2216dc6048b3281533174044c087060a0d4c8878af52219021e00b8081a7a6097c8a2830506a642fa03ec2f10762) (q (ReplayFast.packedGroup 6 0x50044f04375930a0d344d2895f0fd220ac3e48093012e1554506914712c6299ca1489d0869b1cc41ba83990a8227cc1a6890703165bfc38f836f0c6e1c921a6c985012a024c4f0814723a25002190c91706420a442b988e7069a054422680970e360d448de8db31fb916862f49720869b15cc47380950126257c3f5879f28020d3446a4509889a23c2190c4a106410c9647b943311d50c8635b8731012234ec192832111d50c9604a80930a1206ac192879a8a1304fc0a388d4864b20d48e28091064a1a54284832112b515de8f5899a8ae71adc398837d0adf1284ab4456d8da60202142c7f3050a02bc2c0917087570dfc2aa87f325d6110200fc64f2caa007c11f856d0c9e321c5738c7f22ae5bcc44486ef0de220cc6478c43071e0eac638423f8c9e4ee200fd6e90c2a007a06dc6792dca164200fc6db111e1d342b9864f24c21bbc00f91531895007e32792610d061b6c444905f003e223c3a685730aee036c623823f1891036e2b786db1126200c06d8dec8aef0fc48a98c30803f15bc36d889110ba223c3a6856d0c9e0a442bb86851ae2102412a801f009115dea5e8ade8ae7005c36d90510cb2005c447874d0c9e19e22b7d6e916b115b600b864f2ca615b434284090add007e9b886a71812007a2b7c01704aa3a940ce80490522066493086db0dde1bc44478b571a8a2d2a2b6c0170c9e22ba2b3c39b204d153e3258bea8a5b046427586571f55147e94d82c68a0300d432a85c1050e1402289d09d2146171484745058e0a098c9d345018c7a4af4320420996b228cc50f820915a913fe8ea831116e513b610d822c89834a141f244b59b9a1c2a258c517209912b6a1082f3041223e2254d34b09ae4d5c30e8884893b054498892bb2a11123e07092a0891310bc34887fc890b16949ec44839d1a010a20dd31126560b1a1e9c41b07a511ce823926a88e3192c15a44679ac232f41c38cdc88bb1b4465444598d9e0ddcb2d83a92cae57740fc8c830e49115e1e48226889705a4179443f95ca045c746442b8bce4d2ca4d43ef85ca52e21ead4cd24890e4e73a804286730ce450e8a4f041a295a19ccacd17fa2b0a12cd0211d7205ac7e2420b882652b2102c1450ac5079692a8b6e831b1594376818d18b6063424c858f0e1a4c4c0c684990726197c32e865b0b1e1594275844f03ca38042ca93d910b2132c26488471c9a395c48583ef25ae3e7a0f2c58f09d6113c104820b040a079426584c91c9a395c1f7809924690796275844f09e25294089810d1c6e36746db80651e3a1d5c99c418da6c209641ea818d03ca1c342c7916c831b512c21f83d50c3a1b2412c865326ca16e40ce83550856063419c8db3003e116c302442b887e0f5430e86c90b72112c0ba890b24ba212432c88410bfe10ac917444b8c3a159437693bb19c620bc53a43d58aca1bb41ea8b1b283d0f5621f844b07aa1b2412c800f0b72194c1aa85650fb60e4c2c883870cb22164554946f0c7645bc42391a32ab2413c4858ce3095220521ead36103cb0f546b681e51a910f56358864707aa047c6a0444b84b206741aa870d0b1e112c89b86a727fe46948c0444b8922154c00784f3271e47ea21fc25926c246ec5eb843f25e219641c9443f8aca507c8dd86ed108e2c6c4858d6e84b31594376859110b21f6458d951518d9085e10b81b11d45050e35a871119f21bd417a82550fda59dc15f40fb892203ec9ff412b8f7a05040a28aaa80870964522804314761934358812b14961b2c21f843d0286290a21fc12b149629140218a3b0c9a28f493292f28257096439686b7025629140218a3b0c9a28f49328e272c12141452082f30aaa0eb61bf943a84b329140218a3b149218544f88a3c82873e9451f412b948a010c51d864d146628f49328562808728cc522812b146e010c52480172ca628c40a180bb0b5e28d412c81370c0e095439d4259825628dc0218a49148a005c36d8893100628ccb298a3102863c4c58041438086292452280171466389c3238ccc808704ac51b8a33148a1ac435b80431486155c399814314961bb412c8f0b146a0e1c11e8a1b215e206212cc14314961bb40218a430e661adc5198a450d6228c4179864f19f21d1c51a91c5116e389c19341438086290c39986b7146629140a183ad1435050e0218a4300f629042ab86c70e661adc51982591e1628d40a18a3c84b3010c521807b14821bbc0958a371466112c522404384b204ac51b8a33148a292c3768043143610fc225c1a5146110fe0958043087e286a224d52f077510fe52586ed146e291435886472bc60e0c1c3886d1469010e522864714961bb40958a37146629143588747100e47143e4843f146a0de4021952f0b9d010e51b8a33148a1ac451882f30086453ca2e8322887f1bb4519838719f2173c17942598d6e28cc522872d04b20eb645b93eb146a28c4179844884b328cc5228a1b04b228d437883110c8e28cc9268a3c84b304ac2c78abb146629141d6843f0dde1a3c520887d150628c412c8a46887f04ac51b8a450d6224d21d6c647148904ae46083ad149210fc525812b064228c2095c3ad149210fc525844b146a1adc09588e4889728cc52282570893193c67c443f875a2924522844914620bcc3278a33089a10fa224c3ad149250cc520837b0cae04ac50d8089147a389c52184fb0ac2) (ReplayFast.packedGroup 6 0x11047c542418132024c7c982eb1f2d017616280cf0d6e017407a80f32d1213541d98287048251ac6f586392c49017616182c5019e000435b805d1dee0a1c1d586c727d6571c1f594c087570dfc77b83ab0126025c6998f65092e54749378420892f025c0498ef703363c847b691771ece110628b822e884347e4019812524da515c24b43ab85ca4b72143c0011dee0b0c162837f29360a1c93d92dc850f024c00080971ee20b0ca4d8f6d058a033c1758f6480bb1b2c16182c5019e18dca4d86b700ba504c120946b1bd6492a120c2c329360b140678001012a024c79e8f3f05d63cca02ec2c3058a18dca4d800106fe025404982410ab65d1402e8f3d1e7e074c799870f026e0a1a02ec37f1552402c000809103da0604210803700ba1802120c2c329360b1406780010d6e45dc24b94c100660eac0cd92a50882135c2968241136d14b61af88570b21135e117809305d63e3c28b8f2c8883024c7c38f831e4a145c4f689f70ac227aa1d5c2c329360b140678001012a024c79e8f3f05d63ccc1948f3085d71c3c1178a0b0abe280a161c0cf000202540498097058607e40ff8f391e5e18dc6fa85828587033c16280012d8a465c35b8f3923f251ac74580310d5a1614049809901ea136c26b85b90586250a162c001058a0254049809703065112162c001012a024c04b944505d61adc45b80010126025c16283671ec61b847b542c585d60b14145951d05ca3fba162c00105d6024460282c50ab6129c29693c485d70bac06780010d6e0eac1448ef707d6132436594c08757000406782eb0e763fbc319923a85d70004162c0930132025c1448f6885874ed413c8f5a819f186c067428793520c944c540cf819e000414381850cae0dfc04880990126025c24892410e2e3da41758cfb019a30141638f5d20850a1e2488f38819f0dfc35b80cf05031cb42b740cf8aaa00041bf80cf03a23ce424993d88483282c1c38b6e819f033c8d285550caa06240008241050e0a049d4811907550a062aa96b71e4509061bf82c5058649aca01422f936227dc1c3899a819f06240c2855500020dfc11781d524d619541638417061500061bf86b7019e1cb42b780010176090404a80970b4611044e4899d050225f2220c09501321bbc22093de8b47025404b89c7132a0a044bb44418d622134220963f12e5110642787ed109a1ac44af963f132109060008095013226844fe897f12be1fac42693df13b906de4af898a81cf263c4af896e819f02ec14880c7019e034406980950132025c07381b7000211044db89cb13f22dbc324942d04821fac34093f68883025404c8093012e0d7c412940f0bae26aa0dbca0b0b56274a000c001289d039e00080bb0aaa25b444697388003168c37c872d12da00040c28189015e02d4073863b0c820a1c00c8440800325b42d1872d036206dc05d8291033a025404c8093012e173c0cd800106be2094a0789ab13a6175e4c889c9239a50b21afc095012e1f8c1af89b3140650b44ce435f8fc6472404a8099012e14cc29a835f135100060638001019e03440698095013226dc4e58a0b13f22dbc32482410d6637f46f787751ba9173e4b685a30e5a1be405a81870b7b039c1a045ab812a02640498a0313ee503c9f7927e8733503c35883988a0302bc05a80bb0c36060c0c3828910de05ec28080e722f1168e0de86b707591506250870a8a133b8c02c85ab06f224ac284896f12a625ac37886b30126025c150864b22c114262a08145064a14244aa45418126025c46688c31192257c3f487c9054114260498097028a0a8c19289a080b301644a4850912ee23542de88fb027e0c942a04509922e168c28485bd117514262d18145064a14242dec37d0b571284b8e45a383561e6c8e288350b46051c9f945a39466543c4bd41ab812a024ca0081ab028228ca1a6d40113090c7632a82891ea50a769ef89e080b3016414e831d069a23822b9c95f13090d3614e8059063a27fc4c289e106430514a0c431d86420d344bb831d109e1fb44af8541889a26521a6d419069a28cc0a088ef0a82055c4b94541813202548e5897e869b026404a93df109e1fb4425882b109220d4a0c87350d6e024cb49814712be232445d88b7281e2342190c32113d50c96a13895e864323644be89d92ace11344ce431d812a02649ef915113ad0a7602c8a0713f227b427e8095013214d45ac884f0fda257c2268b6e80b30c8402c844d0e6a1adc14e89a90dda0c744ca896b012a024c9e384a11a7623c218ec64b0c922554a198990853b1cd435b829d094234ec48b80950126025c4af87e90fd620ac3cf940128523ba43258324853b245c4af87e9105650a44af87e30de2025404b89c71dd22a94a19864b12c109264a18093012e092418e8f551eb218dc2ea8f5e8493250c1248093012e3dbc31b829c863b024c2eb85d91f1e18dc7b342498132024c9a08f5a80b326141a689070642285c37680910a823bc40c583f113a250a4416824912c60a2490794251dee016418e4541941a261419089a512be1f8c50b86ed15490e6641694d0869b0d344c243758b2e250a1a6c321142e1bb404a8093069a0dd49e389e086eb192c4b1434d8642285c37689e1012a024ca0093c70f2e1f8c4af89a510fa27443268a0c864302540498937064226141a689a512be1fac3cf8375120e)))) (q (q (ReplayFast.packedGroup 6 0x1e7c400835f041a112200ac00d00b2025404c809312de26cc299884f0f42033a006c00d002a262c00a800b0002016403d88ef12de2d649f3820d0f3e20049fe80d0802b00340698059137e041c00a8a0b27ce1e6c4f38835028e47ac4fb4015818e00344d48377002a002a069c0c700f60bdc08380c700b2034c4c7899527ce051c3cd88350aed034e250800b0e5a1adc1bb80d2820f031c006800b0d6e000448688f10e5a0ddc25080d3a812596c29e95dc818f000437880c711de1ad44af87ed11f61bd44af87e7106a000404a809723ae23fc8db85c71209031e06380950126034c03d8b59020e2eaa069c00d012a024c4f380d30fd61e7c099d4011315034e00681b6818f0034063800b012a025c9f387970fc6257c1ae8383131603469f387a110c2571c2ae9756818f000402c809501260344479400d8002016406380d311e6003443e898f031a26c2006c0d300b21bb44d594290c9220ac0064107a7f6257a069c095012e031c06993e70f2e1f8ca16879d10561e8437680990126503c07589cd10fa2682075c6b11031034e37680010132024c069887d11ee0e6448240d38002031c478809111fe1fb44b340c78caa002c35b800100b2025404980c711e626dc39985512812263c068c96f12be1fac3cf80cfa80226ba063c6550dda002c063837710fa033c4e58a050c9a1ac404c8093100e20ac25184151755033e2a895b6818f246c063800111ce025404b942d0fd61e7c1c380930e96500446a40c7812a025ca1687ed11665c3c4a187e9105625ec361942920923f6c4b940918002016404a809711e250b447940158aa21284adb400d885225ba005c00d00b226ec00089070126025c00589630c960a843e587c90f3e4f9c503807b142e278437694428017003404c809300161e743cb882b0fc615cc4d2887d281e2742005c001120e0254049800a801b27fc4f08001120e0254049834d012a02643cb91c90539002e1a689e08003252402c850901d6003435b86cb062e002c0488001080a041a000c00b001a00541b384a1124200041bc86b70132024c0638f811f0a033c7a381b50e161b847c840cf8132024c06840c7801a005425080eb00020de435b81bd0e161cb49a69287018e245c495946d1a35031e04b88c305e6033c83f829e802b0054005800d062e031c0698095013223740998fb51e7241f4197833125224c44836901520ce5bf4758413381221adc00683170d961014075800b020f18e481d409189420054006800b05160c5c36580eb00020de435b8091003a00cc0c3848d2cb60e9c2c181870122025404c96850df6156c09994c101ee3ed479c9089020e04243e38eb102de418a099c187003a038cb8c953b039503d63659530802b000400a40d1876e0c147bb4015826e03d2005c00d062e1b2c075800106f21adc049809706e257541b58133065e002c13792b91ed61b8437188b7298245dcaa182488017000412f800d06f20c5c1b5800101d604cc19895d506e2002c0688093012e06c40018f211e9606ec7808de11ec239cc0b580148377024c001809708963d020d8c1bd03624c4435b84a10e161b842414133862e1b2c35b80990126025c87f8f63080a04cc05b88968267025c04c90ff012601747b1410f828a2eaa075c00d06f21adc140800d00020fc449080eb0706244448b8937117e249c4a786b5042219449a140f58126025c4888917054624f2006c0f5001a025404b891b129e50b41c387e50ff624dc8ee88be81eb00044ab898f012a025c09940cf91860bec466405d895650da006c00d2d12017406795c7293650f431b83b1012203dc04a80971dee41c4581810702160cc41978eac819f01740068001012a025c0678ef701ea043c82d81092abe1622087c097012a41cc04a8097060a043c837413392de192c77440f5801a000402e80cf0e42025c04a907901ea128431e40f5812a025c2dc85c11286134483a85dd2e6a41a2067d6890d8e1adc31b8df503fe4f24811405d801a1b1c00086b700ba18dca4d8df50e7e408a02ec00d019e14a436386b70126025cae3949b03ee37ac7b183290c661ab2006c72d00021adc006805d01ea000404a8099012e41dc17481330942094a099c099012a025c83b800101ea46fc1288db320da198c83e908712861cb436386b7012a026471086e32106176484540f58002003439686b7012a026404b8df501ea41dc840862f0c6a1e1c47a906320f6043e1db892081eb000400680cf8e5a1adc02ec1bb037a1502006c6c70d6e026404980971ed23ce400695c71bea3a2c31786352881003639686c70126026404b8f691e721adc8df902304a21cfc7c994b51f0238841988f8b1e4e145c49840018d6e026404980970002033c16282c300ba3da479c800d2b8e526c95283eb02661c72006c0f50002017479c80930132025c7b482c5001a3e14b9383cc801b026402e8093000200347cb80cf058a0b0c1758f92801b0004049809900ba0b1479c8d331f0a03d4067819b1e4e0b0c7c98291045e145c7c58f9127aa3e24087800d17b1043e0498099012e21dc7b4400d8126026404b8f69001a034c2e985fb0bce3d6c7ca85c504d63d3c3d9880d29021f4c3a98f7727861f4473c8f4700a6043c9c240f5819e0b14000805d0586270c049809901ea3ce40cd8f271f2657047c2824109b2) (ReplayFast.packedGroup 6 0x358a1afc3011ac509ae2aa837d0b0215fc03d873104d64c8c3358295153a29b407b435d9756559c5b741e583ca2d621a6d56716f50d0e3238a7f2e490c96323811d111e1d34b2f432184ae094a186d1d50d2a3a3a17bc7271a123562175c6470a9d0ba6a6b8507081e2ba216bccab29ae2baa162c11d1112005c357885f1d4a261a161cb0d196d0a8e1b086830d1e490a000c0010ee10a860009202853f000434b40d98002036214ec0010e810a5e0009204852b136c390834285174074021428785ae2d22140c04319be081c58f4273a0724262137c57b0f6909ae50a892484a7193c6d340258e1a0092128c0cd1a01092644d91188483559c5b64025975202fc20986470c2e113c0128f14837732346aa8cc71a86559c02141b79a7e579459040bf979206ec05f81b6845f1854b92422981c2038c60341ff8c9258ca05fc0bf16ae07fc671891f2052330c69f95e5164208a46958649259508a600b85ae83ff02fc5ab86470c2a2a3c48f8ca12e4a170c6668255026e32d44f895e5195a5b845808bf483df2e7c20a8ba8817f2d5c0088b6d002e1bc405f9260836f2f240db8bc683772f245ab81b7178e2f0c32391a9253106de5ab825b037606da0decd6d2dea359a0ddc0430e5a1b1c5d48145258e2f04b7a8969178a182c5e187dd0c8e46a448f8b6d0de20c440ae924d173e4fac55c41b784b606d412d8a75036e14748f28b7e836f06dc0da8cda836f2ea40db81b5873e4eec1a8861d036906deab3872d194211642388bfa836b1cb436387271a8e51e4a7241b1ad5e2cfa0d5c24f04e506a61148ed68343051468b418d8d2a5032099c64b041a5b3a083c107052e0a6471441079c0a0a5470340e7a172282414b90be81a75afc0a840d183de33ea067d32124d5031e0b7804280ab005c5164051a776010c06780c706020bfc903805504620144a2a8ef31fda05140688ba3025503460368bb0819f3bcc89440c786f648c4089841a813344b42ec9122812f2a0c3104095899a52c2049c37d072e060c0d081cf03a2231ca4c8ece8123493434a922680b35b8c33e4015826e035a006c6b30de9002ea0289de8003000400588890239002e00a800b0002016448f9415001a474a02cc00b0fca00048e986bf12f6257c4cd40159256209c3e28107019e039a006c6bf13ed002e3f280d3020e00344e380d1132a21f400680d3020e224c40189d912ee211c3ec80950132002c12a83230d2a14d2006c0d3020e224c40188470fb21e6404a80990126025c9ef813304aa0634006801500b25004193828906ee240409b942301765474a2b917f1ec5003612a887d012221f424887e50fb2219c0008323001a031c34993b1002e341a0c6c099012a211c9ef87e50f32024c4e4897312be50044c8861b11ed04ce04c8095108e4f7c3f28001026601244e4861b1322257c4b941338266002e0058b1d00b104ce00583b510fa0244300800c812302444bf41079256041c3e28093012e04cc8a38916826725644a98099012a211c9ef895d0fca1e64049895f280225541f888ea820f1f14073c00b0126025c08340d38f8a002c049809701a6039c083c2a112c1039e04c8095108e27749ef84990fca041c12a80e6820f000402489fd0c36031a073c97f0002005c3ec83230d1e0d8a069c827019e1264000801701a625dc4f396530b46247c4ad40d38002005c9e5400b8002002c08e40d192be25da067c09901261934a17400d8fca1e6404a809312be0032063c97f12be268202cc8470fca025404c8015018e257c02c40c7908e1f944ca895f002901669ef899c802b025404c8014801b5004478400b8016222400687e500220164048d2df12d501664af891a801b22243f2897f12be00444d0400b92de00344ab864b0126025c00588890f8a26e2006c00d0002247c43689bf0706456c32c865b06e9003600588890fca039a005c001002e1b5435f89b08003002c0638059001600043cd883512de26bcaad89b0801700340058910802b25f49ef8976801b0004049809705f60a843e487ff077e081c45f40018002239a005c095013202443cb91c90fc60054005800d12fa257c48f899c8123003400080950126031c048890112fa50044ec40c78002016404a809311e6033c4b74091800202540498091035206ac10388d4812323bc47d8321117500569ef853509fa275a005c00d0002025404c80930016280c48689e727be213c3d08132801700540058091001a2eac4fc80950132024c9ef884f0f4250045ac400b8122003402c80950132024c00589b3018e4f7c42787a1280225ba063c059135d002e048800d269a002c06989d70016034c04a8099012e1acc9ef84fb109e472418687a1018e4c04068400b80161954399800d012a024c4ec81070aae272432493c712f9041e006800b0d6e50244ce897d028e0c92069c095013213f40498845040e010a068c65500160254049808901a250044b940d18caa002c04489c6818f0ddc4cd409180020054481800d00022404063884d0121031e04a80990a6e23fa048c001001619540068901012a02643f5809106ee022447b88fb2396241200ac00d0002016404a8099002a23cc48689010a66213c40187ed01220c5c9f8838323ba22ea00ac059001a025404c8093002a280c4df820d108a13f44fb4015801a016400a93e70f2e)) (q (ReplayFast.packedGroup 6 0x5e403995e515e101ce08e88890fb20644064813500e61bc4baf8b2b0d7a0d820c8c11d11124b7c0c88b6902f3002c369817883230324af28135023a2224369800b0102247c96f8aac81932d6c369800b010203245ac8135023a247c4448891163621743788c311e522b4a065d1bf1b663a82039c0cb04b604d400b811d1112219c4198073032208a42098ac729ae141c34885cd04aa01245418ab88453064400580c916f62eac08e889110ba223c3a68889002e04d432382291b0216641d4820d15d9064608e889110ba032409a800b16b206445bd8f2915b5064608e9523111101ce08e889110ba032409a800b032201cc5ac8a6f0b31064600580c9026a2eac5bd8f29162501ce08e8889108e1f943ec81350cc616e4ad1814703222b3c32a891f00e64b34578827b090249549a282550706012475f8a830aba4e240db4191826a002c57c80e5823a223c3a6801722a5032e09a80cb0092097c08e8889026a032c0248255123e0394379819081cb04744448d71050a0392065c11d1112113c3868a83017e1bbc35780cb10bd08b604f80a126ed06365ac934516dd04d600586d3026a05e648f8080826b04d4005811d1126200c447874d1112005c0bc8b7b031a08b461b8343196d08b63ec86f1163631e492a8cf724b1063608e8889002e1abc16186f110be2c6c3258c1482f304d4064811d11121abc0bc818d05d6217c3788c3d003e2f720c6c0c916b2005c0c6868d0d0e032c36b41798016032409a817904aa156cad18137045a0dfc05d94031189063600b936e82f3047444487d9002e0794151811d11121f6492a8017249e0c8c1bf80bb031904d608e88890fb204d412a826504d605e48ca426b986a30cc135426584ca04d412a801713e20a1600b864904d60a8c61e413584ca032409a426b8de24b2a09ac1350de2047444486af10be30ccb00909e826b002c135837f0caa4e9c154813505ea0a12154c11d1116005c35782a913e229ca154cc35195e32b49599192850b0474447874d002e4acc33f426b823a223c3a68889002e1abc4d3885f0d160a14657826b29850a1608e888910ce005c00f842f17e109ae5fb82fb1945099608e888f0e9a22243ec801704ca1bbc378868f196a265c61b8cab0646530c12a82f5058604d61bf9327050a04d2132c11d11121abc42f86490c8e347a114c6470d9e548406d8baa81930324116837f04521564a834229923e48e403d8229142108b6005856c8193032c08e888900f61abc064885f0dde06dc64440c98192005c08e88890e5e01ec357822d0cb255041d48bf2845b002c444888f0e9a1abc386885f10a21bbc05f84130cf65a945bd40c98e5e01ec3678017023a222448f80c904ca1c9c2ae826b00920954423822d0c922b6461a8c672ec231a2132c00b00f6005c08e8889123e0324154804904aa224c401838304ca080c135822d0776192462342a9809209544e7822c84cb01ec00b811d11121f64419891f0e5e1b3c75a80c9142213a4086826484d7012412a87d924aa0b5c324822c84cb012412a86d302a214944ba8b0f15ae495416b82e915d903268e79239019108b6357885f05464b8a10fc55709c6415210dc5590759039e6128ce7164a0bec77a40e5995e360463640b1a172039c7a68f72812f4144334848529c5019e39384db0e490066823806c8017002c1be80970e621b3c850839f29c6414400c94f304463e9c008923904ca33d40338d628033002c1be80b1003200b400d85052a0d0066058800b29c6039410d9051043e00648508ca72a3a13c2072c0b100164144a71839f21421b3c1be80970e62539c11682651a1a07e47f1806d208e49ac15882f681630474448885d11121f64a71855d001641441cf90a10d9e0df404b87311ac600442ad80e52a0e09ac116826500cf156c1be92c100ce1d3c05892770a1d09ae1018592801753fc369862100160acc271811d11121f644458011012e1c3422780bf0d5e09ac07294e905d6493c83f91c711f24952135d4e3012e47c40fe86cf0e620e7c68484990aba3ad400b86d3076a0dec1f181510a4609ac82b900721620aa421a8f98856704744448011012e1c34005844f017e1bbc0c8c04904aa1f64357885f186605e692a92b281cb50840f2400ba0a203940058131899e4c0a005c0e529fe1b4c098800b06f6406432b817907ae390478c819082f3002c32b80e506f643b48c184cf022e566c0bc8d0281cb1cc4005837b01ca099617294f681cb133c00582b300160dec98e94fd05a9002e80c801729c60994072800b0a4e097c85884ad21a10b56a71839f0e620d8a072c265012e03948f84265a0320b54016801b04ca5324a4e42d5a47241446b1866b09bd0ace1cf9239070a03dca7e82b329bd09ae00b913920ae4234ad6910702422dbc02182d509ea4a5204bc07b0da60b8c00b826b0aa6311429180971cbd09ae1cf82e306f609aca7185810afe01ec398804929aa33d41b1c00b07c50b8e0088d6329c61604828836328e60b8c20480cb023a222441980170d5e217c42886f10d1a141c65b4363813a027c6d24361819658ca1afc7311e3509ae2aa837d29c616042bf835f04d61cc432a94df2aea51cc1d1872484d7538c1358d6286bf538c135835f0caa358a1afd4e30e62087c135835f045a1c842aa807b1a761a6c31d852926d2) (q (ReplayFast.packedGroup 6 0x394471282db1cce01d49978e2c80eb03440638e0280d7002471d810327a2033c0a88e2524d60a440ce813902361d543bb87611c5a029c1568db88027002471d81031ca205acb968753002639942cf806a807b0334227801f00121a6c34c869f0e061bdc35b847729aa411c31085d3007a05641a9926b00ea04a426083e30c12264c1cd839d052a15e496841298d321a7c1e492b713bd01d67258dd702d610ec72e403d88e61adc00f86210ba60334227803d1ba636ec02080091b920cd403a8dc4807b1adc00f86210ba6033423b844f1be200f408ac009066a388c03a8e32820303346d084771b350336059974f019a03862658f5d2345024e1fb84a7084d007e00f8e3d00c3018400487030dfe097c7ae8263084e12cc28f401f84aa1adc12f8d95003e3904049862880eb0b3473d8138803f36240048e2f05221adc9e194550eaa19dc3b0801717a62ec420a93b7174a21a455f80bb1b5d002600f807500121adca2d8e931b4101d603a80090232132c27780750012466438086ff088a020c0e6407580125d3c00486b71152002405986b708aa1494725406f80ea01bc13440dd808200fc706402d805a452c066c27d00df01bc45c8d9880df114422a8d96805b36e46d884551b15007e004974e80331adc74940098012006c04f802d01364deca6440098e021a6434f87030dee1adc37f801f022a00240a8807100de0f5c1e584b5068e0d2451682e125aa059c0188019001e09e2038c1152551002600f800900e21adc1a9809388ee38fa038c6b707ae038200fc7010e06033400f8051a622542200fc0cd0126007c6c980431bf201441d8401f8012033435b8071003e4514021810100121adc1a980dd0c160bd40948c7d18de488c43c94c282531adc6988bb1028a533c0088b7281bb1adc6af8d4b192e559c0088cca803f024c35b807106a6010c1e3807300da040400f81990d762d6c8128bac803f01cc0cc86bb0c16007cb0e8eab2b6a0374b1896ed1665007e08e8887107a222442388330e021a6434f87030d3a2d545a98b3109f2007ca5384e70aba146c298815916ae0d3c1708882820311dca2b8dff1b36034c0b68df080e301c402140938e021c0cbad974280e3024c03840cd801203340a8804302562b946c640cd819a010c0a887010e061bdc37f81011b7e12d40b68111866a36ea080c16b02de0acc6fd40cd808601d40a886b7019a148c6ff816f1bad03360a880090e021a6c34c86f70d6e11dc2d88e8d03fa03348f940d38e021c0c8d98f8c812736546fd87010e061bdc37f82d702de07d425a812301a501c66fd87010e061bdc37f8d9505ae05bc90e84b480d71adc03540098d6e024c94680710011038611197928127002403880930012005c70180e10d6e0d4c1e38e430e021c0c37b86ff066a059c90e8e25003a411c53d82d9236238546d081010fe1024e004807305ea1c0438186f70dfe49bc0378071078e005c08e8e431c06223c3a6809302a229ec5458a2f01c207f4732870f2b31024e00b8e030e021c0c04996bf03ea03866f983610085024e00b8e0324de0064823818102ca3f8c70a8df306c20bca038c0171c8101be07980f10d321a7c03740098d321a7c08880f101e649bc004806f87ae0f2cbec834880a337e4380870302de0d8c6e181f502ca034a004c111058649bc02180e10e061bdc004806f00a20f840fd82d680df1adc5d8804328aa0514877926f0e021a7c38186f7078e04a4b53806f093a05441b58093070a49643ef883917a62ef42e2807080df1adc5d8804328aa05146df8dbb00de3bcc6eb41298d6e2ec40219455028a1c0434c87030d3a0cd40fa81fd02ca1844b5f854916e605440948dbd02ea06ea161c6b700861c0438186f70dfe380c1b08df303ea0594b5f8151145a29ea088c6b701c204448a282e30585044635b804301c21c0438186f70dfe0444171830b05fe0f5c7208e0928aa2ec482382fc85ff044418082e38d6e0b8417f835305c50c0635b804301c21c0438180f70602498c823932b24d65d0c0b382e9145a0d0a180c6b71c2a43bc22180cd2bfd044600480e18d6e038406f80e3022204541cb830106ea0e6402191451bf2364c1d8c36302de48746e143998e021bfc03683d907320bcc00b83ab8e021c0c37b86ff1b42380c0b7816d14f64a5c6f94399802e38521cbc1150222037c02186b706a637ec535816f05ae487472943858d6e2dca094c6b7157d002634d86990d6e4b0496983070252002487742c38d361bfc06682c286f7005c72f4375a9aa33d412f436b86d6363c6c88d9327a201ba1b5c3631bc637e40b593d11b7d0d8e0b7816d1b7611cc6f342d785ae37a21b0c7010e061bdc37f816d02d236849588a7a868736340b68dbe85fb49ac0a284b485ef01546df42e98d6e37cc02a8dba85c71a6434f92a682531adc09442d79b2a05b46fd42d58d6e43ba161cd150c750aee8a28dc285670cd46f142b1870e4b0a154c14125b50a1632792f484f759348b9426b925a5ad443d4265ae1e42bc459425b815e02d4436831722f650946678187128d08a658b8203070e3c220c8c31d0b72333a0bcc0ff05320bf209ac135175a01ec012928700860aec323892f16d23b8c3778ab50f7a1ee209acbad076a2d4c59d825f060a0bec12b90be819319643d5407383222eb40c880c9026a) (ReplayFast.packedGroup 6 0xf600c802d1b36002471980131c2200fc22d8e4b003e446c2e9803c809b182c34c86b701560a640528c2d2ab2371a022c7010e060fdc049953528ce1fe40ea40418c161a6c34c82ef0089006600c801e805b007c35b8e93003e0c0c305801300121a6c34c869f0e061bdc35b86ff0d3a117c235804d0076010403084cf05de00f42e9805d058e0afc086824b01ee55fc31b82892336101c035806f09c616b402a83e3005a066c03e80490f020a0417b407d8e02034c301402d8dfe002438182c7060600b410080b5030200da02ac0090e061bfc009803b003e0c0c163810d2632010c19782d6805b182c35b878100aa00b4174405d88be00ec02e8db30d6e01d6008808080df1adca24406b8012367c7278e392236396202ec45f0076018417784cf003e0c0c00987010e061bfc037936700ea01ac086802b12da017407b85ad004221d40c2922c80eb007c00b86b7168d01be03084cf0082117c00f83030026002434c86f70d6e01cc3938283010245141da83a31c0e364c7078df91c0a384c07c810d059601940ef84c3052e01ae00481071b5a36a41498daa80c3117c00f860b0d361a64022c6b70bfe43ba020c59f08be007c305803d2afe1334380869d262603ec2c1403d85aa007a01dc01f0c161a6c34c806a805b0d0c021401f805a113c01d84771b42004c235804d001238ec09c87530e8a007c35b803d0b3e148a01ec45f08ee39442358e4907d2113c38087030dee1adc37f8e65098610e421b85d30a2e37cc0fd921d14f600f4267933305e201cc48484e10a4500f619f803c807700b400986b71cbe384423080610c4100b635b803b0166007c00980090e021adc37f8075005a01943148e3b1c2a380c081804100de392444e88a310424154022837302da39041988df2808b174c26580091c761d4c3aa880d0ec25acc8548e251b720bb42fd810d2022399c07b8e5b05a2075c9ed4041801238ec20f84b3075612640228db8805b1adc3148da0803f00b400f8da108ee5d3a00fc02d003e174c004869b0d32010403e844f08be11ac23b86051ca257fc7248e3b05de0fa4081939b0ea61d6c3a287d508723e7c2618e5b1cca02844ef80a71c0501f6016974f1c82002438186f70d6e01d41f1835280eb1adc1534041805a004c35b8af51c2900b60098e11008200b400f8061889e174c0048e5f1b3638cc725846d007e040c723807f07d21d4c3a2880d0872131473185e91c4608d4aa540418d6e00ee3148e5e805b397c35b84610c51007e00f80751c8600b472f84e30b5a499c7018da10026385401f8040805b004c37b801f00ea368470a803f1c86002471d8703005a16b41f18e03076e00ec020ce51008201f201dcb7b0b0e117c72480b3081e104466a402d80ea397a00fc6f70d3201843938013003e13ac934844f0ce201d4067401f8dee1a6403087270026002438186ff005a0b1c4b6801e805b126437b869900c21c9c00987010e061adc37f802d007605f443b80cd089e1884067c0091b4238ec70a8e431cca399c081803f059e07ac263829e819b018400980090d6e13cc30f80f9021a368471d8e151c8639946dc8e6700ca00fc16781eb053250aa01dc02d0dee1a6403087270d361adc37f8f070e86129c01d80b30c3e111c13e403b8d361bdc34c80610e4e00b437f8f0712da12640098009089e01d46d08e3b1c2a36e423290a8805b1264030801300121adc25d84cb09ba02cc30f802d1b4238ec70a8e431cca00ec07f829900ca0b3c0f588a480c31a6c37f8061013e02843204061899a1574009800900c2013403a8e491b4238ec70a8e4302060b3c066811723061694278844f093201fc3a987550eae1d144028761215236e44b68e5b1cbe117c728952510e23e7c90681e703c61b14a8540cd801201d471d8da1002638540818e4300c2013438186f70d6e380c1f1807d019a1d6c3ea87d105220202066c07f089e4d52053c0091c76390c1db82cf0d3e1c0c75787d102f238b41488db905ce36cc086809506d901f60ee80091c760b3c0818e5100de01fc14f875b098a12f43ea8e671cb63abc31b8e2c80eb1adc310404d81ba365c0268d9280c31adc2c3806108da187a030c0130012368471d8e151c863944081803f0082460c4ef85a5089e49a403f849909661d546dc8761215101066d0803f001238ec16787010e061bdc37f8e0303ba010425e8e5b00b60fdc2538db92a6a093453d40419b42002471d810307560a82009c061002500f65c094ca803f1a6c37f94a90c75004e009860b003e1a6c34c803d00fa010403a860527a2044203ac2d50025010600f8013007a01f4066860b08fe1a6c34c804100ea363203ec3030c16002434d86990dee1adc87780552bfe1814267832f04ee0d4c90d84ed01ed01d69e8806b8c0a0b52020c159008605ac0b6806b00820542035c6b71b7e16b42914041802e0c0c30587010d361a6434f86b727a249ac0678605069e04941fe8bd71702133c03e9332807b004c066801f0012117c6cd8e331c8e040c02093c30eaa1d8401e8dd727a249ac06781511c46048c148819d1be2029c6da930f10d637fa01ec041089e1adc87785d3022a37c40b5804280270334009846108be397a009c0cd089e007c38087030dee1bfc080803d08fe3924728804107d201ac53d80131be60cd40048e3b0206))))) (q (q (q (ReplayFast.packedGroup 6 0x182c22680b3004a191c66485c9175101362ad8c02800300fc000851d23ca006600c8b7e8003010c22780bf003200045da804d0aca3382000cbb5089e02fc00c804d19c2312c5bd86c3108655740a781452ace20cc0ad88ad10b20b742c98a010716083c3fa8000809b113c05f803f089a0d447bd8ba9009a210c02ac35d16b1013602695670cb6322a026c65b198900665ab8bc30086006402686ed050a2ea2028c25b0e75006600c8bc1009a010c5d495391769006659f8009007e1ccc10d8018809b2f240128bc2808b0e0caa4403f978600fc040804504aa2f1c01f80190c0201cc5e48bc70dda04744448b572a3e2e7a022cb57045e2f1a01fc03f17850106327951280330064021402d882602ca00fc6ed0d5e2224443889310be456440186731d390066022802d003202fc08e888911261e64401804115be081c7888c3b0bc6069c0d68173003d01060169601175100b6016805b19c60154016805b189604fc0268bfb003202cc02080512dea339412b87dc80b7016c323801900aa081c02680b30082014401686cb12d246a40d8860b077e1fec43387d90b965d645ab405b803202fc02a8207009a014405980410b1e237c30581bd122a308a02ac04d00a22b2c00c80bf01660104b7a8b23005a2bdc56f865b13de2c82026c0190166010402896f5017e00b40268b2115ee2c8c32386b10d82196c02a8aef070e40ca02ac051009a010400c80b3017e5bd45918b210c1a1ccc376803d16120574588404d805a010400c80b32dea147405f804d1896322c10386c10cb64afcb7b838318760ddc3658f7d0722068a026c02d008200640598733017e163c02a81bd009a338c1328649198600f4695404d8032015409f86b5017e1bb4026820711d2014c661404d803202fc376804c80ab191c0048041027e1ccc5d48563299e07bc0e28b6c80a3006405f86ed005a43ac5928ce7191a081c09f88e9198e35bc028864700a7081c9618631244901466b78c8d164a006405f86ed184a1cf46a1401f805a312c2fc91d31126200c1dd838325164ee414d955517d1006655c8019005a178c00f8c4b191a31d410385f900e6244c8e98bc9111222443d887990f12069c0b881e102424dd40bf401f80322f1c55c85e3005a17e40398bc90dda5994a0a95012b960c3c444889304aa200c0db861918ee38c45bd8cb51e8a304a00ccab902a22d5c09f801900821ccc2278ba91786104c10592511fee46a45b6803d083d006601680191572081c5bf4019976a2d5c028806500ee01e400f80410b1e00b45bf8ab900322ea41aa955d29d60684a9384f9106220ec3498313062a1e143fd883f0f4205c40d3815b02fe1e3c3ca9217053a1fdc216840b07e654f425f857101b20e241dd4051805a05445ab801f00a21e447404051889e4fd2020c041005a01446258af719422dec0a3821319b501465ab804117822ae4106859910b21f645b6975f1751010655c800900822f24376802d062e014402989b517f621b41c183a7284a373c8aa8ce3003a00cc58d8d0b1156524c67240538082014402a8c2110da002402a8d670c8e01040288c2113f6014c35a8bc9062e0e0c1d394251b9e455400e80331a1635a402bc6c11f8d01560208051167e00247618377041a2f24376831710da5094144865507060e9c9f2936d257e4554075801d0066342c6b64053808201445e486ed005a0c5c5ac8be918960a2432a8c8927ca03aa028cbc90dda00b40288b59189604cc3598c7480a31bb432586b5009a04cc0488baa809b00b40488b7a80832f040208045075200b4026820d00a221b40734051875200b4ae3855d0b2a218440183bf123e06c2026c025164101160168b7e8083010448f804107520474448885d005a01145fd8c211e522b2a022c6cf023a224442e888f0e9a005c32580e501b63382020c11d111622243578bc90dda010458d8edb1845010608e888917921bb40208893062e0b14322802d1636338c4b88d6680832c6c590403d80120712016c02d007a3222016c02d007f2f1c08e888900162cb45e4403d805a06dc5e3403b83422162016c44d0031007e09f8145162100660218bb516ae09045d440138fae1f648ac87fb12761c4a004c6b7001218a4004801f0032004c34d86990d6e11f423486210c120cd471f40098032002401d803d005a398a01dc6b711c5007e35b801f007600fc7498e5e807f5d3c01dc01308f6007c00c8e63001200b671986751cbd007e00f80130226167c9c5401f80263bcc0168013022637c472e801f08c6022a00fce5f0032398c72595ff003d00b6009811308f6023c009401f8a2e17545dd401980261c0c37f801900a6097c13182452479006600f801308f2006400980090e061adc37f8e11228a4c44163401f803e006400980090e021c0c35b86ff011a54cc08282c7145a054415d401fa6ba004a00cc013005a004c9ae80730cb200642ae801f002e39ac01d8a2e803f007c9fa8012803f00f401d801e807b11e4009403b80261c0438180508033004c00c802d88f611e41bd401f82a2375a00cc01f0032004a00fc0130e021bdc77985b08033044c0344013802600b4708801f0032391c2e286b700ad006600c844f005a007c009845b007601046cd803f007a395201fc0091c66384438186ff07ee016c25380452a6a0b1c6da80490099) (ReplayFast.packedGroup 6 0x2cca066c5470001002e11f856d023a005c4448e3100162d82063c2f9131102ae20780b2814b53cc2b3409f9fde0a2432a863f24f20e52045c207027e07a203fc73100df156c1be810480bf061c14485bd068218fc05485b9141d011e1bb9423158900e632b855700fd00ce2f285ed00c900be017851d016601bc03d86c70b3e3a9ca4d809f00661e8c0a895bd033a4cf48c880c7019a017c05280652e3e4e8c0a98329067600e473b940721f61d94023405f8d8e00bc2cf8ea7073e01ec01995bd269e1e8c037949b013e19642d6851d01660004560928700be178412f949d216a010c44e8ec10c2e03ec5a1405f805e147401995bd0b3e526c267807b2322031c56086c71d4e01bc066933d02a206749a787a3013e169c2d680b30c561704319808b04c2071c25c84ef01f2017c73b90c7280e4b3c87d405f81661b8c1ff8043113a3b02019c033005e167ca1e86c71d4e16b407480ab0d8e00bc2cf949b099e00cc02f806f1d4e027c2d6851d016601ec00086ef0e66059460795dd0396066c075901d04da1b8c62e96c91ce903ae52a8a530bfa2942055c0430d8e00bc2cf8033287a3a9c2d680ab01d303a404d90b481d3072c0b0809d09bd02ae363802f0b3e526c267803300de3a9c04f85a70b5a147403d8165181e13bc0ea81cb029a0de40cd83f504ba089202fd4f31a060434ba440338d8e00bc2cf8ea70b5a1474059807b00662024198805f0156010c73a817701d20004377864b0c2e0c345d640e980021bbc5aa8b530c9613f474740ab80de00bc2cf8733015600bc02f86c70b3e3a9c0198809066216b428e80b30086185c73a40c7805e167c39995dc8157296460d8bad17d6559caee8bf680bf3bcc0174033805e167ca4d851d0dc64c7c019805e813f0e7c905405f81663bcc070948a80671b1c017859f0b5a1b8c753851d08de00cc212802f0dc6167c3638ea70b5a0074021827103f6059a019c46f0d8e01ac19e828a805f1efc01792390d8e017c0b3832d003a00cc05584e3084d017e04f8df50f7e42140178475247201bc03d86c70086031c746805f07f204a4257834f0d520c6c18c831702a2315c8a5941d01d5031e04f85a52b8d027e842802f08da027ca4d87bf06520ebc842802f0662031c8f2806f0d8e48e403d8043060a01ac23a918f1d1a0f7426f962a813f027c842806f23ca482c3df8329005e0cc406386c70086133c32c83af2472182c079949109be044421f409f805e11b4842402f82264214363873309c6139c04f8c0b28f600bc336409f81d201bc8f2811309ce279427180b32612031c8428623013e19b2089c7bf022619646fa8331293601bc4d380e9018e479403d8043060a0ea48c782731d1a424409b94fb05f651a4a678b30822701bc4d390850c1601ec00086ef250e538207dc6ef230a2e0a079c5db1232248c4e0893e813f027c2ed80f322060a4c86640f381e6114c8818293219d03ce76482931da503a65729084818f097c037c0e900de1efc842807b0e6603cc6fa949b065e16747ae80c7290a19540918623055648b431f40f380de421407986630c4503ce07494d501e619ac79b40f381e601bc26791e50d8e1ccc75385b10e0a1c249de80fb09d2524207dc06f210a52d431140f380de03a42d285a929aa2c1a070c12b1c4d031e39984a880df03a428e808d01d216b42d3873300de03ec0a8807b0a3a167c36380e12936133c059815d01e61b8c08984ef0232275409a95dd1d6a39bca328eb72916031c76e415d883e044e32b821f216903ee1bf974281e7147405980f31516185c0a886c70b3e3a9c40483310b5a0e4a079c15101d2147407080b301e63a447fd8453200103ce181873300f603a428e85ad0b4e42d4037815101663a6c823889d032a05d2074c1130232044c1f780e923ca0c2a074c11301d21c14384859b274e526c07d80f307a103ee3828709274e0fbc3638d0324de03da074c0fb01d203cc12840fb8a3a0fbc27780fb0615044e363815d057a044c0b889c320a605740ad86c7057a044c0b8893907b642d4277417180f615f4137411389d205c484287bf09ce188c3998113065222d20b8c4e70b5a05c428e80df02ba056c15e807b0d8e167c753814d07fa05f4371841f02f105f60a8949b057a1b1c31a8027051505e60a880b310120cc41c9889d02eb185c79a8abc82e314749fa4135826a2dea0b2c51d0b3e04344e184ee82bb414c0868a1082b71c14a594015a4aa496412a801482b30ddc091414f80f60002004c009043504e600483ac825300242f9412780124bba092c0091a15048e004943a8237002469d411580122532089c009165d0446004938c820f0024202410580124c8a081c0090485040600491c0804f002401340ff80123c6207dc009188903ae004944081cf00241b440e5801222da06ec0091e15036e00483c281b300242fa40d380124c6a068c0090819033e0049584819b002481140bf8012254205ac0090f0d02ae0049358814f00248d740a58012049a049c00921f10246004916a811f0024a04408b801239b203fc009234d01f600491c280f300242004077801216ea037c009057101ae00483fa80d30024385406580121ab2030c71b15da0514569405d86563fe202dc2c1270500fe22284cb2cdd00962a9800080330024b824001978600fc00080192776)) (q (ReplayFast.packedGroup 6 0x41c14d40af8caa008c280873a815302a4134818b06f20a247bc813906de0284141831d0e7102a6a278175001602bc06080a90dda1ac4b2040c182e602a429984810caa004402f40af82e602a406083170ac20674a3f884d1162063c36885b9002d02a60548269015e1ce409c40af815e579a054c6ef015e002c060814b0c9a02a41bc8655051250941b7830f0706064408e80f3029a0954af08710815f0304054818303160a242dc865502f6333c32080af01aa3d7439d40a9801603040a5864d03de16cc0dd860f015221e443381eb206102a6144820f0caa19e4a61865905ea02a467f40c18512195405d855b01ca547439c80db048502b6056803903de002c02580f303ce1f72056c00b03c243bc0f785b30096044c056814f01a213ec85340ad8d6207bc3a881668157192c09440a581561432041c1510a4a3fb2037ce8701663faa034c7370d9e15ec1d18d1901ed012e02580e080c30184021404b826e1cdc111855906fa5d2402583510ab2088c03481372e92006408084b70b6a0df4988914b039e020ca5391b3008639d4037800a81071494786406f80de020c0b48eb90b8a3aca041ce970b8a3a7a037c13702de05ac12c85c5202d01a609b82230ab20df40e787372e9201a4085921b07ca0d7c05680e303f253cc008833306523a2c08a829d031101a609b82230ab20df40e79749003207e439b806904e6004414c801d00de0302034c0a50032088c39b837d07c60c1c09b8559039e07e4969810100d20b941709749010646cc14e826f039a1a8432141cd826e0df40e781f907c64b4c14e826f01060d3c354864280d31b3c92b404b87ca01a408582b7009504d61bc818b06e104ae0e6812b0abe04d214fc025050a0a5a059c45301650a76295858c853714ac28141978a56065a14cc52b23f100062a48000852f152c00042958a9a0002142c49100010a0e2498000830b061400042818a7e000213ec495000109ce2ba800084e31604000426f8a860002136c5390001062e0c5800084d3155400042678aa200020c8cec50321096e30e842a81fb03f49cb40519d86014204dc09b04b505ee762817a813b00bc6824095813a0252107c379041d098e32392f284c3054456e424d8d624e52093c31b024d09162df83d284875e1c74a42418c8e002a11fc617016508e63658ef30dc908d60a8822b14562a2c7e4422f8d4e134a114d4f1258e0c44651421f88622cf210dcb5916de508467c421389f206b207fc65701fd0476a8c811c841f0c7c46b418983120002105c38311ba05cc16f870f0771002e0058bd28403002c27f41ff8016099a0cfc00b033d07be0058bd6831f002c0c741eb8016353a0f4c00b15a1079e005963483c7002c54641e1801634c20efc00b05a507760058a2c83af002c98341d5801658620e6c00b1ab5071600589e2837b002c4de41bb801628620dbc00b1a7906c60058cbe835b002c64241a7801632920d1c00b19d506760058d228337002c6374195801634a20c0c00b1a5d05fe0058abe82fb002c5944179801631020bbc00b18f905d60058bce82cf002c5ed41658016305a0b0c00b185105760058bfe82a7002c4b2414d801633c20a5c00b1a6d04d60058d648257002c6bf412980162fe2092c00b197104760058c9c8237002c579411980162dca089c00b174904460058c1c81f7002c5de40f980162fb2079c00b16bd034e0058b8481a3002c5d8409f80162c5200ac747113247143f1801480f70514a67407786ce570a039c65308b9012618b8064803f155c082401780ca333c1a0840306ee0d0414480d08017007c00b800b00f6012400591e300e6000403b8239114d01cea0a889110ba01242b08590803f002c0398bd5282a222c376902b0016007c03dc07317a9007ea0a800b00f62e0c03b801f28d901ee4439159001624fc03b804928da21f404f930b000101de005807716e201cc5d68bd52bca568c9dc8abd026e01ec0a5946c80f7002c0398bd516e21aec37881ff174101de0058b5a80db03cc555404980da002c5ad8abd009201dc0088b7080ef047444487d9001601da024c06d00162af45ad811d11121f640248b7100ef5d7c5d6404980162f2c5c180490aae1b4c040865706ee034c5ea801f823a54bc00f404980da005e0058b5b002e012412a8b19054501b608e88890fca1f64445801700161b4c357806d0ab22d6c03b8b8301020dfc07c8ba111b6000403d8bd50452186c5b840f9823a224c40188890fca1f64005801501762dc4075d3c523da21b203bc06d0e6e00640378d6280db002c5e5404580ee0492005c017008a27c4022800b0c8e1bb408e96131111002e039806d151e011408e88931006222400b80eb0c8e32c407c83172c26002c570866080db01140758a8f0022005c03989f1196201b412a86bb186a583c021406d81d601b207cc073008a005c07589f119ad011607c80eb008a32ac323811d11123604632404580e634941928d21001621b4022859681f303e407d831700163b0c3238073023a22244238867002e1954008942500a2186c0b9805f04aa000424089db0b9503ee3238ffe81f303ac0248255002e198408e88890d5e51f2075c073023a22244d1825501d649c458d40f3a4b22ab2075c00b0cae011e1448011008d03a608d8000801715b4323800b023a222435780110b6e) (q (ReplayFast.packedGroup 6 0x2eb403d94f100e9018e00c822300962eac5b7831100c62a84a758d5c80c7006411180430016012c5d586b50e6a0514031925901d247143228ede813f002c376804b0e6a05148ed8075061901361908cfd18320134692409b80962eb45b89567177101de0058157213d018e025807f14d22eaa00cc00b00c6479403b80190a4101de005806301060df439a93a507c9013e12f804f00ee267a031c0630015020e0ab800a8097002c0258063a3ca11dc9dd404b80160d44005808302a24794290804b01363fa403197368137018c20f40838016479429080630032027c9d280ee80c7002c0ab8062809b0134005406396b6020c04d8aab0016018c5ac8a3316aa0aa40da8b60813f0d44005409b8016020c56d8351001631cc519806316b23dec63d809b27c631fa04dc1b50015020e11f8083005a2d4a041c00b23ca1484005802f16a6098c5b04081847e2d6a03fc10f16b101de0cc85612841014600580510e6a11345b78a69299e01d632280e880a333a40288b6f299e0e1c152823d233d014667486b30dda0c5c028919f184e201c37a82fb125a1d3440183bf0706082c034c18b11b9014618b8ce90d661bb402886f502aa200c570405199d20a9405d805101d60954af840258dda051c0128ce904ca01a45b788ab11660c5c3ec961310060c9c570919e804b002c2268b6f061a29a432282a5233e0094ae44069a9260e0c376970f16de21b48cf9421276d016602c8a97154101662b5805880bf009414a40598ac22a4a022ca3305e60552020c00b23ca08ac196848280733b8488f80b32241008e14f81851809007e07891e680231b0ca2891ea801b201c3a38853106a1222005c0f30046003400f809b001600e2006c0110019008e00f824103ba533a00fc00d003e008c01c8167001a012c12080d102ea047c07d403983be0904100400d807200340bf403981e603441208147061a051c3124015805a033a006c0150082059c069804500461bb400a80410482554402c805f0252059407c819f0622003438892c323aa33e440187ed05f20524b9f9345007203f4252405f8046046403b80f306fe016406983870a89016600a8112808b034c011804504821bb417d8711070e0462022c02302f205dc93a88030dda0904006403982ba031c3d68358802b008c08c80f30482554404086f10029002e00580fa803f01fc020400b8086002c00f86470569007e00f852300861b3c5d58647007207740a881e3013e533c6ec8fc902be0494b47822a8073191c0208023024a1bc4a678cf9154a04dc12a80c10fc6035c0b2401f8082138c022814f03aa01042ab872f008614942d8855d09ce01640ee81511f9200e402f801f01fe075c1038a89034d017ebc68a10803f1cbc0208381003d00e60ee81510d9e01042ab872f0a4a16c427381710afa4fe40a7804300720e7c9fa954100223a340cb929f25da0974172876e80b30104397804509ce155c2d8857d008602fc02c805f06fa53cc034405f80821cbc05f80e5029e1bbc35a805f2ace02ac84d405f8e5e010405f8165029e1bbc3978041038a2dec26f80c9230901660a786ef0e5e010c35a804b028a07fc5bd892d20964612022c72f0d9e010410180450a4a016411180bf230601042ab872f1d4e24e43918383060606f40a986590779016629280410aae1b3c0ee808323061cbc7538f4303e2115a022c4e300830784aa880750de2217c42c80ad008214542c8404182260164056955100824f740db404180be01d4378955103c202b4057831123aa0164403874d0d9e002c02080450df21c1438386550b1615140f4405f96f601d4378955103c21d1c8e280af24aa0164005804504ae19540ae405980ea078437895510e8e20d402c8b7b16fa0e3c005405980ea02bc18886f12aa2078437a880311321f8c3a391c5014601649a2805f23aa4954063892d0a2208dc3e1879280bf078403a86f12aa24b0c02cc05f015a01d4378955100b1028e0f080750de202bc056805f2aa222643f1835b00b333f41c1807503c21bc4056858f2aa2220442e88070e9a1b3c10683b70152016202fc0ad00ea0784378955111022174b4a81e100be02b403a80af06221bc4aa888990fc6201c3a6882b0d9e475409b80a302e60d6c1c1872b0cb219f41db8cfc81471bc414b8481281e028c29d81ca815f01d4378819b02ee084c05740cf847e3c52056c175015a1954397814f01aa1b3433188b50b7254ac966822f1df2033a06ac0f300ea07bc0a781e106221bc407d86c509fa459c00540ad810205d4a7f80ac80eb035403a8118808b1bbc20a8045093e4b640f740d5923e046201bc27d006d019e9cc8067035d00fe01f84ea80df01bc7f440c184ae03ca057c1772c1a002a054d69502f9026e08d8147024901de120805f81a2156413480772aa2017c0ba86ef093501de2ad811280bf017c2ac82690ab601dc0c0855f032901de32486fb0aba1b3c39383832aa2156413486ef0e0a008c38480770136157c0d18b6f02862d6204dc2690dde1c140118709035a06c40a18b7c80ef1bbc37a87e111321f8c03b855f034606340f28161052645ca03bc1ad16fa044417d871080bf15640958268808b10541e7402380ea247c1bc80a900321564011944f0316061c436807706ca195402f80af074a026c9e2926d25d6251ca1886d1008a) (ReplayFast.packedGroup 6 0x3c40fd81f70cde07447f1933b052e06dc027404981f2089c00f810f029609dca3a4017803e01bc00280f9044e060c37e86fb074a0e9c6028157033e17dc2dc8005062e053407c82270dfa1bec028809700924574b5f80170316013e02780f280a3007c23c806e8077025c1a5834905da0652008c2850971001604b803b00a200147ae94d5208e480493586ab014e0a2a002c03b00a20044037801f000a11dc113903d0a26010c0b68169013205ec10a808c813343247724051812e07e401d81ff02020f1413c94bf006200d418c834900ca073414d81348077007c03791b301de00ec0128477044d009637d86fd1f1a009201dc189003d009637d941a8023007c235806e800b03ec00280a9152a355c69c8c811ac208440a286ed257e0c341c181e50c9621b460d4005800a03ec2ae8011154e35ec0718bad00763262008d3610021001607d800500c615945ac8bab153e01fc0128051164d00465d58011153d0016037801f08ee03ec0ce9123044e026489686f9000a1754096912e833b208400f40fb977632546bb80fb1b062a8ca9c8d4883032164a08406991ba01a40b9932482f74c4410a81a6807700ec8f04143967a2cc459d946d056903ce12f82f303ae42fa046c101011903be0a8810101c202360688fc0810700b4323856280df148400f403f811a3d7499f933d00dd007e041801e80730c845a8401f82f6007c08e814301de03e437c86fb0dfa03cc886938f09d63aec01f85f70072449c259806303ce4cfc16340f3803e050c07c81a4803f03cc893817b234a007cbc485f7066e07f40ce40f382f603cc5dd80630aca2f32096c1ab2e4103ce0799129048205ec0c0910d025a090c11d81e7841215940f3423b800a05ec148823b2202133c43b424382f6018a096c17b297e16841778097049e04b437c80ee848344ac0bd865b00c503ce30580f2802b191c00a41ff86960d1418b819481e7025c07941a9a22207fc0d4423d8d661ad404d41ff816607fa10dd19f043500ce195803281b30cac06c416f86fe05ba11cc02f16d2035c9638b6e846f1bc43478b6b16d253ac5a542158df61bf424e40198032085211ac0191589002e11c800a845f521c0054229803208a2115c019046900be017800a844f26b4005405b8032016a111c26b0015085e13d800a8427094400541a98352002a107c019061103d607a800a841b00648fb420b80324e4a104c0192209080600c879083ff092400541f98032557a0f7c0191aa107ae12d800a83d300641ea800a83cf0064b4d41e58032119a0f1c019041107865f0800a83bf24d400541dd80320a1a0ecc019042d075e00c8d7883ab006419c40878032021a097c12f00150226044800a839f1da400541cd803256ea0e2c0192d6d06f600c94ba8377006414641b780324bea0dac0190f9906c600c927c835f4fac00541ad803249ba0d3c01920c1069600c93ce83471b9c005419f80322a020cec3c10015066e00c860083330064b894029803200a20cbc0191d45027604e800a832b0064b8a419180324ab20c7c0191195063600c92e4831300649044187803253ea0c1c0192175060600c8a0e82ff3b8c005417d803248420bdc7bf001505e6a1e800a82ef25a4005417580325c9a0b8c0192e3105beb8e800a82d75bd40054167803259ea0b2c0192ce10586a4d800a82bf0064a09415dab8e002a0abc0192489054e404800a829f4214005414d80324e0a0a5c0190e31052600c91e8828f37d40054143a316002a09fc019070104ce28e800a82571b9400541298dbe002a092c72d0015047e399800a823b1b24005411b8032327a08cc0191705045600c8b7a822700645bc411180322aba087c0190765042e00c8ce8820f00641134101803208aa07fc019189d03f600c8c5081f7006467640f98c3a002a07bc019060903ce375800a81df1ba400540eb80322f7a074c0191669038e00c8cee81b71b8400540d780322d8a06ac019069a2d32069c5b900c9034600c8aba819f006462e4071803201c2064c00b0e6603042ac843d018f1ad437694c70032030433f81391aa103060268ab4815f013451340ad8032012c6a840ab8fb60064519827f16f902a600c8b7c814700649d0409f80322d3204dc04d15b5025e365800a811751b4a7040839efa002a03bc01904be066414383052185018e5ea8b6100c6010a03ac64d082a06fa031c647177e0ad45d9404d80322d4c0a88063175608ac021813f009a2eb2031c0430032002c0178b530d6a2dec103813f1766018c37688e90c922da4b1d805301162cea031c00b003204fc5bd8207005e1ccc5cd8bb30dda23a45d681a516d200f459d404d8032191c5bd820d0d6237044878133238a2d4c0218b3b24b2014c5b4404b80320e0c5bd886d1e3d0066005835100320384021804d00320984005844d0096026c323830d299e2da2026c1d90015006600c804d06fa025c2ad950707bd0136005844d0099004603f865b002101360058019040601340318075013e1bb402586b519fa055c5cd407580c6013437680190406012c35a8cfd010601dc005837d00961ad439a88a11509013602180630032080c025804d1976068442c8598809b018c00c820300ea002c37893bb0c16012c35a804d0016012c18886f10d6a1cd40a294f124b203a48e2976680eb002c02583110e6a)))) (q (q (ReplayFast.packedGroup 6 0x80c0018039024a025c00d81af0472008c58c94ce804700e4092809704721bc435a802f00fe051408a8b9b0c92077a00dc01b028a00e40928097047251b4a67401b822a00e435a8017029e182c0928097047207bc59d86f10c96085a003c005006a00bc0018199002e053c092809715ca3a3419893152366051c0129472800700140018331002e00bc00d4003805e051c0018635000e005c0ae929f0037040401a80431d1a2b940a740038006001c0ae929f002e053c3118147005e040401a8023003600dc1389473010a120a01bc0230042006c0188003000e073c187815d253e3a8400b80391d0a15740178101006a049404b8067035a00dc9bb80450902010405c82bd04aa029c1918e8d0fae02bc8e49388808300fcb0f8a4d2af614ba01bc15d005e025c092888d00cd008e00280310006001c0e7831902ba4a7c75080391d0a00d400b802f024a025c011806701be08c402040238046028401b40238c821c1414a4007800a00c404b831b02060d3a001c147005e040401c80350062005c0a7860b012e1a9c354834f2766008c0e7801d208e00fc11e866b0c5618cc02f82950e1208d407b8a4d03aa03146e08fbf1f763ee40038002808b00bc0808035002e1c34519809b03c6425c7e49065214a05048b140398062025c18b83a9025e051c1a78635055d00d60a8809d00a2005c01a812502a204dc0a780970072011402789a7299e08e4021404f84d204140e38054808b00e40288137024a025c377804f299e08e4022404f80720144017821b024a025c323804f20fd00e60288017006a054409b814f024a00e42ad8105038e0154175805280ab194c1428cd28073014401780170436053c30580390de230f461a81e116d100e600b814f0c162d6c5a981e100722f8a029d28729d220d4a778b5280a30544092813908e607240ad837f082e0532027c229175900d600b814f02a24d1c0178125091e13ac32980bf01220a3cae886228063001400b814f065e051c2d09347000a025c00b814f065e051c2d0807d02ba013c04e8e8b049e092c01a8031005e0a6c140827104da19043838164809f00141978335012e005c0a781470b4201f40ae8e2b005e04047e5891d049e092c119803500620a6c01f82810c82195407b81d5149a3eb47de8fbf1f3a3f0c0908357059615a2012c117021a072a011c005024a025c1989315005e04940124017808600bc2908051046e014c02d804f0c96192400b80550c92192c011806e802f049400b406f808608442c9885900de06bc5a881a1173501be0218b3103422cea011c647127e15742af817900462c62027d287005e010c117804e80b7010c06b80d50151014e002802f04320304068810102a203847e68053061a4852029c3030cee3efc0d6821280a30014943802f0432049448f809d2bba03dc068810102a200fc070855d1b823f347df8b410cee4762027c04316b22edc15a8baa809b0bec5984049805e013402780490dda1bc43478cc129d6310a024c23d009a0124103802f0c8e018c1588b4b00ea020c2718b66809f08f417a8317009e014c01786ed00c50126017811f019e01243778be504ce0562027c11f0c8a023c437942527e20a2482381f722610126067802f023e018c5ad928116e200f458c8052807f054414880e1007e010c07b82fb1b96013c024804c809f097c47c8fd08093192c10396132d9900fe0708115013e0a4401dc0a9030e091a013d7551ff5007e0028151062e04fc196832906323a34080818f051e007c3298088803f05447468a990202030c01780119ea20632002c01f000a054c23b8010804b019c0ae4011800a00bc0374005800a068c00f813300c6188c021811f002215640128bad16b6051409c801f026603dc0678fe12a522b24ade8ed5221202cc99e910a804b047c00885590346182c3238025018e2d4a012c6470dda047c0088025003e04cc27c802d004e027cb06960916a202fc07280f716620bec88494350b720a146c34027803e04cc01680430346182c0a2850b106e20ec42987e103710096943801f0086068c3058133023e2e9c5dc8b55028a191c016800d0ba2005e5ce80bf167900463768043018200445dc8b55144a2ada008c01f01c2054409981a3007e3f4c06086ed250e010c305811f09f20044323802d001a2bfc2858ab311f220ec01e87e100d9004607080c10dda010c08f8abd02322d6c2f89281163251b401e8b70800b03bc0378017000a004407c801f012e117c4998349031246cc0124011802e01440028097099e022c024801101f2089c02d86f90df616e4333803b024e071444684f12d7e009c08684871e1e5d0c07980e7027602c40c6403b803e022c0088005099e005c2728b7501f2089c37d86f908be016c943846b0092059c04b8667009e5afc1018189007605f47bf829f048a1bbc62980b710e612e446284812ab2086cb3180b11eea191c60d404f800a022c00880f9044e1be4272848b0cce1bec02d8167099e005c0288097012a07d474c818522be0d241228c5325d623140274011800a005c02484cf012e007c27984eb271e52242dc810d0ab60414329812702c60744b8f82990021022e32c86fd06fe0de4113860b250e49c4045402581f200941134049812e10ca00bc00500de03e411386fd0df6014400b820d02ea07340a484f10092) (ReplayFast.packedGroup 6 0xf410880148047027c001801100162d6400983830422005400b800b16b213e400880970aca210c361838723c2196432d885b187e2104a868518802b0c5c03440138706321c0548c73070e084461c8015062e2372005c00b012e05dc040400b823e002c04f811f012e04ac2d6801700220e1c1c1800f026e39d48d9802300260094aaa8060802723745a540118006018c00880ab16b1004600880030026018a012c03f1499004e376928725fa027a008c00f02fe0382007c0110066010401980170dda003c008801310da00a41c1928704aa2d6c432864701fe06ec961400f8006004c0088033001e05ac01d8b590422018c5a991df16a9003e040952f16a62d6c0168035001e0094a948026804b00040128ac91d8100ce0098003012e00cc0bb8b590076084401e8b5523be018a01ecc7f186e108c639403b8026025c0bb8b59000603f408a813d015100ce009809f0026000c0318b4b00665ccc3fd8833070e00440098b53014a2d4401d827f16b100ee5a9811f017e2d54a878aaa8067004c1088b59040e00440bf8aaa802300440194035a26a2b247fa4033802603dc0408b3116a62d6c043802d222a2b247f340118026000c04b81770022045405480eb01fa192c1f3401196b208440088c7f17de321c6ef8dec802301345ac8211002203b463940118dda1acc8ef801117cd004e019811f012e05dc0098115015213e400b86ed006a045408c81b10c8e58340df8113017e044201ac01300760452019c013022a00cc00b81a110b216442b280a88067004c0198045022900ce323810a8027004c01e8033002e1bb401a8bb70326559c12a802916dd011615a8bb6802700f40098045134e00ba022c045002600fc0a140458026047c01e80e5005e192c5998311043d004e0bf80170026010455b928116d5004e08f803d002e1bb4361809702ee01142ab80dd00264a4c940864716e10116017956710c619245b382550051004e0a880dd27ea01b455688e9070e080c009802480830ddc18b811f00520a24a128123208e57549cf403d80662eac04b8177006e19540198bab02de030201cc0c9175900de0f78bad2df208fc0da4033802e000c019821111d21ad401b87d9064e09543768211006e217c32580390aca51340568ee6807332cc0148c10806f21642c98565174d00d6b1c919f02a900ce0d081808063000c5d9402f8c4a0c32015c02f00562dba017d4cf0d6a1bbc5b5855f2d564f7408d402ba4b2471435a82a529d100a632a8046800b03d4002402585920012011c32d000900860948004803f0864002400f86620012003c02d04c5000600080f9000e045c0ed841f113a4c0c26484eb0262460c0028219000a00bc031913b21ea44f48a1832f066243a40119168800f003c00f8006801f00840008645001e179c2f7811d01f232a2010c0050002523c10c860b0406008412f90c310fe061a010c00f03de001400080f90432033c01691830bce05840ee8117099606cc2f780251f4600841044025a33210640664023a27612c489f40218ad644fa00fc005000204a405f400f822e000407c800f2b36007c003c151000a000410c80f9022e003c0d981292b36460c0c8935d000e010a00fc0050ca616e411680010252047410e80e5017e2bea000c005023a080c00080db1de616b40f4815702fa062410081ed004203942ad85b9027204143298e71041e0a7c05a948904be070422f846b00ba0fb425c821b00ca505c24084f7003d008600085ad0389007e3bf80590ac2157c1128c1e803b04540f79650803709a409c40178006018a000c001023a04ac08f86fd0df61be4a6e810103f2005c00d8029017611cc0e981ed1809006e08e812b023e071200bc11d0256047c0de401582e61dcc0c540118c965942000c11d0256047c0de8005023a04ac08f810102f6060c0b881f90df2053c000805d07da11fc0e28117094e01ac20e92f701463184bb88db3235900061018011023a04ac08f814f02e24c14080818303f2080c0e2811725ee028c74c8043023a04ac08f817b00021aac75088dd131a39c2000c005250e047409586fd0df6036400086110dde050ca3696cf00b500462048043250e000c03186ed28da050c37a88031bda027c1028114800f000c07c8017000e00fc03180c116861bb400a4007803e001400d8007002e097c07b81290006007454c827501ca032c008401d800a001c00d8129002e097c07b820303e2039400e401f800a006c00b800704be03dc07c8003012e00cc049801f15320d3c18b818d1ea2505c039401f800a025c19480d2803b000c031815f1ea22cec0748b31071a2cca00dc0050252005c003801b0ab6070c082401b800a04240ec825f01ee025c08080bd003e082c0838557003a00841a781f3006600acb954007800a03e420f80170036001c11080f70c16000c0ed81a900ee033c376801503dd006e07c8022802f001407c81290036005c011c1972605006e00180bf020201c40c7803d032a2a6406080191fca018c00d838700922ab200dc09f0222035c0d883a08033000c517806102820e1c00c4017800a001c0948008800f03e40de40038062000ca428005002e000c0a7809703d6179c03c8329028d000e02180070406000c00d802f16b200e400b814f0c1604949438b4b013e1bc467e822316a202fc598401b800e)) (q (ReplayFast.packedGroup 4 0x363768d1b17590026005801301f2000c0318043250e00240a28baf0096015a004c01500020954014800b0026000c0318043250e0084305800d00360024015400d8dda0304007807b001a2d9a00ac00104aa00a4009800300c61bb4021819b0182005403d8aac802b2bfc03d8b6a801f003c08c40138006018c021800104aa191c58c8119175a00a40cd8145001f2dc49408abc8003000c03186ed0002002c305800f16762d4c1298bac801f018c37680010086003c04f80e9028a192c0aa400f801600040318043001e2cc44318b3c801f1acc376860b0c960beca1c400180021bb400b40018016182c0008b5316b609348ce8b5d01f200b2000c0010086002c010801f0c16003c3238b19017e08aa007cda71b462eb2000c00b0042002402180e102a2055458c84e30182002c00f86230002020c7e48119040e2af2005c043001e002c0a28097002a05dc01b8097002a047c0958013001e002c0a28137003a0064060401d812e2e6c3248038803316b4a2b4015801e002c0a2811500fe084400980030d6a00543768115175a191c02592c2802b003c0058145022a01fc10880130dda1ad400e864b0c8e3052009c00f00160514018401180c65c1c04f400b80220e0c007800b0136009443680188017000c008800b16b20e0c0098023022a) (q (ReplayFast.packedGroup 2 0x1407c8006800b1c345ae8009070600441bb80048013196c3608647250e40ca001c00100160a4407b800300c61bb4043864b250e182ca1c4003810e027c943801f0c1638d411140018002000c00480630dda010ca36800d1a365be2006d46d001900260048015001e03040bf84ea801f010c0a28b19005d) (ReplayFast.packedGroup 0 0x5c005800100062cc45a9860b16b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34105 : (runProg 6 (evenMask 217) (s34105,get4 s34105 0) p34105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h76 h84 h90 h91 h104 h106 h107 h114 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7156,(R u1 Z4 1)⟩,⟨Z754,Z4646,Z754,Z754⟩,⟨(R u65 Z1701 65),Z5247,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z6337,Z2661,Z2661⟩⟩,⟨⟨(R Z165 u20 20),Z3833,Z7364,(R Z165 u20 20)⟩,⟨(R Z1046 u53 53),(R Z4847 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z6733,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4091,(R (R Z7648 u28 28) u44 44),(R u7 Z339 7)⟩,⟨Z1222,Z4994,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z5671 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6886,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z626,(R (R Z4292 u90 90) u114 114),Z626,Z626⟩,⟨(R Z1547 u90 90),(R (R Z5120 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2443,(R Z5855 u114 114),Z2443,Z2443⟩,⟨Z3428,(R Z6995 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3666,Z7194,(R u65 Z23 65)⟩,⟨Z799,(R Z4737 u76 76),Z799,Z799⟩,⟨(R Z1760 u106 106),Z5285,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6422,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,(R Z7450 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4888 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5513,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2955 121),Z6757,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4139 u20 20) u84 84),(R (R Z7750 u28 28) u44 44),(R u1 Z398 1)⟩,⟨Z1296,(R Z5030 u114 114),Z1296,Z1296⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5712 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3257,Z6905,Z3257,Z3257⟩⟩,⟨⟨Z654,(R Z4399 u114 114),Z654,Z654⟩,⟨Z1588,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1588,Z1588⟩,⟨Z2487,Z6022,Z2487,Z2487⟩,⟨Z3458,(R Z7043 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R (R Z7253 u28 28) u44 44),(R u1 Z39 1)⟩,⟨(R u1 Z828 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,(R Z5338 u90 90),Z1794,Z1794⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6562 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z296,(R (R (R Z3980 u20 20) u76 76) u84 84),Z7514,Z296⟩,⟨Z1125,(R Z4921 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z5558 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6791,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,(R (R Z4170 u20 20) u84 84),(R Z7813 u44 44),Z453⟩,⟨(R u91 Z1385 91),(R (R Z5066 u20 20) u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2334,(R Z5763 u106 106),Z2334,Z2334⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩,⟨⟨Z690,(R Z4474 u106 106),Z690,Z690⟩,⟨Z1633,(R (R Z5165 u20 20) u84 84),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6111,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3522,(R Z7072 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7300,(R u65 Z71 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4791 u76 76) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u104 Z1850 104),(R Z5361 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2851 u53 53),(R Z6695 u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4043 u76 76),(R (R Z7593 u28 28) u44 44),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z4945 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2061 104),Z5625,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3116,(R (R Z6844 u28 28) u44 44),Z3116,Z3116⟩⟩,⟨⟨(R Z518 u27 27),(R Z4231 u114 114),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1476,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1476,Z1476⟩,⟨Z2404,(R (R Z5806 u107 107) u114 114),Z2404,Z2404⟩,⟨Z3373,Z6971,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4583 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5196 u90 90),Z1655,Z1655⟩,⟨Z2640,Z6173,Z2640,Z2640⟩,⟨Z3570,(R Z7118 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,Z7170,(R u1 Z11 1)⟩,⟨Z771,Z4670,Z771,Z771⟩,⟨Z1712,(R Z5258 u106 106),Z1712,Z1712⟩,⟨Z2665,(R Z6362 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z189 u76 76),Z3859,Z7385,(R Z189 u76 76)⟩,⟨(R u117 Z1058 117),(R (R Z4860 u76 76) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1897 u53 53),(R (R Z5391 u90 90) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),Z6740,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R Z7689 u28 28),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),Z5004,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5678 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3209 126),Z6890,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z632,(R Z4310 u90 90),Z632,Z632⟩,⟨Z1562,(R (R Z5127 u20 20) u84 84),Z1562,Z1562⟩,⟨Z2451,(R Z5915 u28 28),Z2451,Z2451⟩,⟨Z3437,Z7010,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,Z7200,(R u65 Z27 65)⟩,⟨(R Z806 u76 76),(R Z4743 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5296,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6450,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z269,Z3881,Z7461,Z269⟩,⟨Z1105,(R (R Z4904 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u104 Z1952 104),(R Z5523 u107 107),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2962 121),Z6762,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z7764 u28 28) u44 44),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),Z5040,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5723 u107 107),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3261 u125 125),(R Z6913 u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4419,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1592 91),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u104 Z2495 104),Z6046,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3472,Z7050,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R Z7261 u44 44),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),(R (R Z5342 u90 90) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6622,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3995 u76 76),(R Z7524 u28 28),(R u7 Z304 7)⟩,⟨Z1129,(R Z4927 u106 106),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5565,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3046 121),(R Z6802 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,(R (R Z4183 u20 20) u84 84),(R Z7849 u44 44),Z460⟩,⟨(R u91 Z1390 91),(R (R Z5072 u20 20) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2344 u125 125),(R (R Z5774 u106 106) u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,(R Z6942 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z696,Z4523,Z696,Z696⟩,⟨Z1638,(R (R Z5171 u20 20) u84 84),Z1638,Z1638⟩,⟨Z2581,Z6126,Z2581,Z2581⟩,⟨Z3531,(R Z7078 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,Z7320,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z4797 u76 76) u90 90),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1854,(R Z5365 u90 90),Z1854,Z1854⟩,⟨(R u117 Z2865 117),Z6713,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4052 u20 20) u84 84),(R Z7608 u44 44),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4967,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2074 104),(R Z5632 u114 114),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3120,(R Z6852 u44 44),Z3120,Z3120⟩⟩,⟨⟨Z547,(R Z4258 u90 90),Z547,Z547⟩,⟨Z1490,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1490,Z1490⟩,⟨Z2412,Z5818,Z2412,Z2412⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4590 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5200 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R Z6194 u28 28),Z2646,Z2646⟩,⟨Z3594,(R Z7129 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7179,(R u1 Z15 1)⟩,⟨Z777,(R Z4691 u114 114),Z777,Z777⟩,⟨Z1724,(R (R Z5268 u106 106) u107 107),Z1724,Z1724⟩,⟨(R u56 Z2671 56),(R Z6386 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z194,Z3863,(R Z7407 u44 44),Z194⟩,⟨Z1076,(R (R Z4868 u76 76) u107 107),Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R (R Z5397 u90 90) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2945 57),Z6746,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4123 u20 20) u84 84),(R Z7708 u44 44),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5013 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z5682,Z2202,Z2202⟩,⟨(R Z3232 u64 64),Z6894,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z644,Z4379,Z644,Z644⟩,⟨(R Z1579 u27 27),(R (R Z5131 u20 20) u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z5970,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3446,(R Z7023 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7207,(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1771,(R Z5327 u90 90),Z1771,Z1771⟩,⟨(R u117 Z2755 117),Z6502,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z288,Z3885,(R Z7484 u44 44),Z288⟩,⟨Z1114,(R (R Z4909 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u104 Z1962 104),Z5541,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6773,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7772 u44 44),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2318 u46 46),(R Z5741 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3294 126),(R Z6922 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z680,(R Z4435 u107 107),Z680,Z680⟩,⟨(R u91 Z1598 91),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2503,Z6074,Z2503,Z2503⟩,⟨Z3500,Z7060,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R Z7274 u44 44),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z4773 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z5351 u90 90),Z1821,Z1821⟩,⟨(R u62 Z2792 62),Z6646,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4007 u76 76),(R Z7562 u44 44),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5588 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6819 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4188 u20 20) u84 84),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1427 91),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2377 126),(R (R Z5790 u107 107) u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z6955 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z702,Z4547,Z702,Z702⟩,⟨Z1643,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1643,Z1643⟩,⟨Z2586,Z6134,Z2586,Z2586⟩,⟨Z3546,Z7084,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3822,(R Z7333 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),(R (R Z4820 u76 76) u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1858,(R Z5372 u90 90),Z1858,Z1858⟩,⟨(R Z2876 u120 120),Z6717,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4067,(R Z7628 u44 44),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z4973 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u104 Z2080 104) u120 120),Z5652,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6861,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4266 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1498 u125 125),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2425,(R Z5827 u114 114),Z2425,Z2425⟩,⟨Z3388,Z6981,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R Z4614 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z5224,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,(R Z6218 u44 44),Z2651,Z2651⟩,⟨Z3609,Z7138,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7189,(R u65 Z19 65)⟩,⟨Z783,Z4732,Z783,Z783⟩,⟨Z1735,(R Z5276 u106 106),Z1735,Z1735⟩,⟨Z2680,Z6398,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R Z7440 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4876 u76 76),Z1088,Z1088⟩,⟨Z1924,(R (R Z5407 u90 90) u114 114),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6751,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7716,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5021 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2210 u44 44),(R Z5696 u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3246,Z6899,Z3246,Z3246⟩⟩,⟨⟨Z650,(R Z4386 u107 107),Z650,Z650⟩,⟨Z1583,(R (R Z5137 u20 20) u84 84),Z1583,Z1583⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6002,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3452,(R Z7032 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R Z7244 u44 44),Z35⟩,⟨(R u1 Z821 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,(R (R Z5331 u90 90) u107 107),Z1788,Z1788⟩,⟨(R u117 Z2764 117),Z6522,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z292,(R Z3974 u76 76),(R Z7502 u28 28),Z292⟩,⟨Z1119,(R (R Z4913 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1975,(R Z5549 u106 106),Z1975,Z1975⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨Z443,(R (R (R Z4165 u20 20) u84 84) u114 114),(R Z7792 u44 44),Z443⟩,⟨(R u91 Z1377 91),(R (R Z5062 u20 20) u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2322,(R (R (R Z5755 u106 106) u107 107) u114 114),Z2322,Z2322⟩,⟨(R Z3315 u120 120),Z6926,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z684,(R Z4447 u114 114),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3506,Z7068,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7290,(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R (R Z4778 u76 76) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5355 u90 90),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2825,Z6662,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4019 u76 76),(R Z7588 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4941 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R Z5611 u106 106) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6837,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,Z4211,Z493,Z493⟩,⟨(R Z1469 u30 30),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5797 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4559 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R (R Z5186 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2623,(R Z6155 u44 44),Z2623,Z2623⟩,⟨Z3564,Z7100,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z159,Z3827,Z7342,Z159⟩,⟨(R Z966 u84 84),(R Z4838 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1862 104),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6725,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z334,(R Z4082 u106 106),Z7641,Z334⟩,⟨(R u56 Z1191 56),(R Z4985 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2086 57),(R Z5664 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3201 126),(R Z6879 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z620,(R (R Z4278 u90 90) u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5116 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2431,(R Z5841 u114 114),Z2431,Z2431⟩,⟨Z3422,(R Z6988 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4623,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5233,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6294,Z2657,Z2657⟩,⟨Z3614,Z7149,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7159 u44 44),(R u1 Z5 1)⟩,⟨Z758,Z4647,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5248 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z6342,Z2662,Z2662⟩⟩,⟨⟨(R Z166 u20 20),Z3835,Z7377,(R Z166 u20 20)⟩,⟨(R Z1049 u53 53),(R Z4848 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,(R (R Z5385 u90 90) u107 107),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6735,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4095,(R Z7663 u44 44),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z4996 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5672 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),Z6887,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z628,(R Z4306 u90 90),Z628,Z628⟩,⟨Z1553,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1553,Z1553⟩,⟨(R Z2448 u107 107),(R Z5856 u114 114),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3430,Z7002,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,Z7195,(R u65 Z24 65)⟩,⟨Z800,(R Z4738 u76 76),Z800,Z800⟩,⟨(R Z1761 u114 114),(R Z5286 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6434 u44 44),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z247,Z3878,(R Z7451 u28 28),Z247⟩,⟨(R Z1101 u30 30),(R (R Z4889 u76 76) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1949 u46 46),(R Z5515 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2956 121),Z6758,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4140 u20 20) u84 84),(R Z7751 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5031,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5715 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3258 u125 125),Z6906,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z657,Z4414,Z657,Z657⟩,⟨Z1589,(R (R Z5143 u20 20) u84 84),Z1589,Z1589⟩,⟨(R u104 Z2488 104),Z6029,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3469,Z7045,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z7254 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z5339 u90 90),Z1797,Z1797⟩,⟨(R (R u117 Z2771 117) u125 125),Z6594,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z297,(R Z3983 u76 76),(R Z7518 u44 44),Z297⟩,⟨Z1126,Z4924,Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z5560 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z6794,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z454,(R (R Z4171 u20 20) u84 84),(R Z7814 u44 44),Z454⟩,⟨(R u91 Z1387 91),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2336,(R Z5766 u106 106),Z2336,Z2336⟩,⟨Z3322,Z6938,Z3322,Z3322⟩⟩,⟨⟨Z692,(R Z4478 u107 107),Z692,Z692⟩,⟨Z1634,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1634,Z1634⟩,⟨Z2570,Z6114,Z2570,Z2570⟩,⟨Z3524,Z7073,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z7301,Z88⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4792 u76 76) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u104 Z1851 104),(R Z5362 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u117 Z2862 117),(R Z6698 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4046 u76 76),(R Z7594 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z4946 u90 90) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2067 104),(R Z5626 u114 114),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3117,(R Z6845 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z519 u27 27),Z4247,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1481,(R (R Z5102 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2406,(R Z5810 u107 107),Z2406,Z2406⟩,⟨Z3375,(R Z6972 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4584 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5197 u90 90),Z1656,Z1656⟩,⟨Z2642,Z6174,Z2642,Z2642⟩,⟨Z3589,Z7121,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7173,(R u1 Z12 1)⟩,⟨Z773,Z4671,Z773,Z773⟩,⟨Z1714,(R Z5262 u114 114),Z1714,Z1714⟩,⟨Z2666,Z6366,Z2666,Z2666⟩⟩,⟨⟨(R Z190 u84 84),Z3860,Z7386,(R Z190 u84 84)⟩,⟨(R u117 Z1064 117),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5392 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2942 57),Z6741,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4118,(R Z7690 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5006 u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),(R Z5679 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6891 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z635,(R Z4311 u90 90),Z635,Z635⟩,⟨(R Z1574 u27 27),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2452 u107 107),Z5954,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z7203,(R u65 Z28 65)⟩,⟨(R Z807 u76 76),(R (R Z4745 u76 76) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,(R Z5301 u114 114),Z1765,Z1765⟩,⟨(R u117 Z2746 117),Z6471,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z270,Z3882,Z7466,Z270⟩,⟨Z1107,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1107,Z1107⟩,⟨(R u104 Z1954 104),(R Z5532 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),Z6764,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7765 u28 28) u44 44),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),(R Z5042 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,(R Z5726 u114 114),Z2295,Z2295⟩,⟨(R Z3263 u125 125),Z6915,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4427,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1594,Z1594⟩,⟨(R u104 Z2497 104),Z6054,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3489,Z7051,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7265,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R Z5344 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6638 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3998 u76 76),(R Z7529 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z4929,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5575 u114 114),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6808 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z462,(R (R Z4184 u20 20) u84 84),(R Z7851 u44 44),Z462⟩,⟨(R u91 Z1391 91),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2345 u125 125),(R (R Z5777 u106 106) u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3333,Z6947,Z3333,Z3333⟩⟩,⟨⟨Z699,Z4527,Z699,Z699⟩,⟨Z1640,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1640,Z1640⟩,⟨Z2582,Z6127,Z2582,Z2582⟩,⟨Z3533,Z7079,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R Z7322 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4798 u76 76) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1855 104),(R Z5366 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u117 Z2866 117),Z6714,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4055,Z7609,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z4968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5636,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3121,Z6854,Z3121,Z3121⟩⟩,⟨⟨Z548,(R Z4259 u90 90),Z548,Z548⟩,⟨(R Z1495 u125 125),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2413,Z5821,Z2413,Z2413⟩,⟨Z3384,(R Z6978 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4591 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5202 u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z6202,Z2647,Z2647⟩,⟨Z3595,(R Z7130 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7181,(R u1 Z16 1)⟩,⟨Z778,Z4702,Z778,Z778⟩,⟨Z1726,(R Z5269 u106 106),Z1726,Z1726⟩,⟨(R u56 Z2672 56),Z6390,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z4869 u76 76) u107 107),Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R Z5398 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2946 57),Z6748,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4124 u20 20) u84 84),Z7709,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1244 57),(R (R Z5015 u106 106) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,Z5685,Z2204,Z2204⟩,⟨(R Z3233 u64 64),Z6895,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z646,(R Z4382 u106 106),Z646,Z646⟩,⟨(R u91 Z1580 91),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5974,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3447,Z7024,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7211 u44 44),(R u65 Z32 65)⟩,⟨Z811,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z811,Z811⟩,⟨Z1773,(R Z5328 u90 90),Z1773,Z1773⟩,⟨(R u117 Z2757 117),(R Z6518 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z289,Z3886,Z7486,Z289⟩,⟨Z1115,(R (R Z4910 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u104 Z1963 104),(R (R Z5542 u106 106) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6779,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7773,(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),(R (R Z5059 u20 20) u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2319 u46 46),(R Z5742 u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3302 126),Z6923,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z681,Z4439,Z681,Z681⟩,⟨Z1603,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1603,Z1603⟩,⟨(R u57 Z2509 57),Z6079,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7061,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7275,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R (R Z4774 u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5352 u90 90),Z1822,Z1822⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6650,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4010 u76 76) u106 106),Z7564,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z4938 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5598 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6825 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4191 u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5791 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,Z6957,Z3351,Z3351⟩⟩,⟨⟨Z703,Z4551,Z703,Z703⟩,⟨Z1644,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1644,Z1644⟩,⟨Z2613,Z6138,Z2613,Z2613⟩,⟨Z3547,(R Z7085 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,Z7334,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z954 91),(R (R Z4828 u76 76) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1859,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1859,Z1859⟩,⟨(R u56 Z2882 56),Z6719,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4071,Z7630,(R u71 Z331 71)⟩,⟨Z1177,Z4977,Z1177,Z1177⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5654 u107 107),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u62 Z3181 62),(R Z6865 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z599,(R Z4271 u90 90),Z599,Z599⟩,⟨(R Z1499 u125 125),(R (R Z5113 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,Z5831,Z2426,Z2426⟩,⟨Z3390,(R Z6982 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R Z4615 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1680,(R Z5225 u106 106),Z1680,Z1680⟩,⟨Z2652,Z6226,Z2652,Z2652⟩,⟨Z3610,(R Z7141 u44 44),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7191,(R u65 Z20 65)⟩,⟨Z787,(R (R (R Z4733 u20 20) u76 76) u84 84),Z787,Z787⟩,⟨Z1739,(R (R Z5279 u107 107) u114 114),Z1739,Z1739⟩,⟨(R u56 Z2683 56),(R Z6409 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,(R Z7444 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1092,(R (R Z4877 u76 76) u114 114),Z1092,Z1092⟩,⟨Z1930,(R Z5410 u90 90),Z1930,Z1930⟩,⟨(R u121 Z2951 121),Z6753,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R (R Z4135 u20 20) u84 84),(R Z7728 u44 44),Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5023 u107 107) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2212 u44 44),Z5700,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3254,Z6900,Z3254,Z3254⟩⟩,⟨⟨Z651,(R Z4387 u107 107),Z651,Z651⟩,⟨(R u91 Z1584 91),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2481,(R Z6014 u44 44),Z2481,Z2481⟩,⟨Z3454,Z7036,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R Z7248 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5332 u90 90),Z1790,Z1790⟩,⟨(R (R u117 Z2766 117) u125 125),Z6526,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z293,(R Z3975 u76 76),(R Z7508 u44 44),Z293⟩,⟨Z1121,(R (R Z4914 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1977,(R Z5550 u106 106),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6786,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z446,(R (R (R Z4166 u20 20) u84 84) u114 114),(R Z7799 u44 44),Z446⟩,⟨(R u91 Z1378 91),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2323,(R (R Z5756 u106 106) u107 107),Z2323,Z2323⟩,⟨Z3318,(R Z6928 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z686,Z4463,Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6102,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7069,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7295,(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z4782 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1845 104),(R Z5356 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 Z2830 56),Z6666,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4026 u76 76) u114 114),(R Z7589 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5617 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6839 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z500,(R Z4215 u106 106),Z500,Z500⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2394 126),(R Z5800 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,Z6965,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),(R Z4563 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1651,(R (R Z5192 u20 20) u84 84),Z1651,Z1651⟩,⟨Z2629,Z6158,Z2629,Z2629⟩,⟨Z3566,Z7107,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,Z7347,(R Z162 u20 20)⟩,⟨Z1023,(R (R Z4839 u76 76) u106 106),Z1023,Z1023⟩,⟨(R u104 Z1863 104),(R (R Z5377 u90 90) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6727 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4083 u106 106),(R Z7644 u28 28),(R u7 Z335 7)⟩,⟨(R u56 Z1197 56),Z4991,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2089 57),(R Z5665 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z6881,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z621,(R (R Z4279 u90 90) u107 107),Z621,Z621⟩,⟨(R u126 Z1541 126),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2435,(R Z5842 u114 114),Z2435,Z2435⟩,⟨Z3424,Z6990,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5239,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z6310 u28 28),Z2658,Z2658⟩,⟨Z3615,Z7150,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7167 u44 44),(R u1 Z6 1)⟩,⟨Z762,(R Z4651 u114 114),Z762,Z762⟩,⟨(R u65 Z1704 65),(R Z5249 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z6354,Z2663,Z2663⟩⟩,⟨⟨Z180,Z3854,(R Z7379 u44 44),Z180⟩,⟨(R u117 Z1053 117),(R (R Z4850 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1894 u53 53),(R (R Z5388 u90 90) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2939 57),Z6737,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4099 u114 114),(R Z7669 u44 44),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4997,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2145,(R (R Z5674 u107 107) u114 114),Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6888,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z629,(R Z4307 u90 90),Z629,Z629⟩,⟨Z1555,(R (R Z5125 u20 20) u84 84),Z1555,Z1555⟩,⟨(R Z2449 u107 107),(R Z5862 u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3433,Z7003,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7198 u44 44),(R u65 Z25 65)⟩,⟨Z804,(R Z4739 u76 76),Z804,Z804⟩,⟨(R (R Z1762 u106 106) u114 114),Z5290,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6442,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z267,Z3879,(R Z7457 u44 44),Z267⟩,⟨(R Z1102 u30 30),(R (R Z4892 u76 76) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5519,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2957 121),(R Z6760 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4142 u20 20) u84 84),(R Z7753 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5034,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5716 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R Z3259 u125 125),Z6908,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z663,Z4415,Z663,Z663⟩,⟨(R u91 Z1590 91),(R (R Z5146 u20 20) u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u104 Z2489 104),Z6030,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3470,Z7046,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7255 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z5340 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2772,Z6602,Z2772,Z2772⟩⟩,⟨⟨Z298,(R (R Z3986 u76 76) u90 90),Z7520,Z298⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5561,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6795,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z456,(R (R Z4172 u20 20) u84 84),(R Z7827 u44 44),Z456⟩,⟨(R u91 Z1388 91),(R (R Z5068 u20 20) u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R Z5768 u106 106) u114 114),Z2339,Z2339⟩,⟨Z3324,Z6939,Z3324,Z3324⟩⟩,⟨⟨Z693,Z4506,Z693,Z693⟩,⟨Z1635,(R (R Z5167 u20 20) u84 84),Z1635,Z1635⟩,⟨Z2576,Z6118,Z2576,Z2576⟩,⟨Z3528,Z7074,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R Z7303 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4793 u76 76) u90 90) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1852,(R (R Z5363 u90 90) u106 106),Z1852,Z1852⟩,⟨(R u117 Z2863 117),Z6702,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4050 u20 20) u84 84),(R Z7595 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z4950 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2069 104),Z5627,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3118,(R Z6846 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u91 Z531 91),Z4248,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1485,(R (R Z5103 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2407,(R Z5816 u107 107),Z2407,Z2407⟩,⟨Z3378,Z6973,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4586 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,(R (R Z5198 u90 90) u106 106),Z1658,Z1658⟩,⟨Z2643,Z6175,Z2643,Z2643⟩,⟨Z3591,(R Z7124 u44 44),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7176,(R u1 Z13 1)⟩,⟨Z774,(R Z4687 u114 114),Z774,Z774⟩,⟨Z1718,Z5266,Z1718,Z1718⟩,⟨(R u56 Z2667 56),Z6370,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3861,(R Z7393 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R u117 Z1067 117),(R (R Z4866 u76 76) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1902,(R Z5395 u90 90),Z1902,Z1902⟩,⟨(R u57 Z2943 57),(R Z6744 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4119,(R (R Z7693 u28 28) u44 44),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5011,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5680,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨Z638,Z4370,Z638,Z638⟩,⟨(R Z1575 u27 27),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R Z2453 u107 107),Z5958,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,Z7020,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z7204,(R u65 Z29 65)⟩,⟨Z808,(R Z4749 u76 76),Z808,Z808⟩,⟨Z1767,Z5305,Z1767,Z1767⟩,⟨(R u117 Z2748 117),Z6486,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z284,Z3883,(R Z7470 u44 44),Z284⟩,⟨Z1108,(R (R Z4907 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1957,Z5534,Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z6767,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7766 u28 28),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R Z5046 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2310,(R Z5732 u114 114),Z2310,Z2310⟩,⟨(R u126 Z3291 126),Z6916,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4430 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1595,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1595,Z1595⟩,⟨(R u104 Z2498 104),Z6058,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3491,Z7053,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7268 u44 44),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z4768 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R (R Z5346 u90 90) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2789 62),Z6641,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3999 u76 76),(R Z7542 u44 44),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z4930,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5576 u114 114),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3055 121),(R Z6814 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4186 u20 20) u84 84),Z7852,(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1392 91),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2346 u125 125),(R (R Z5778 u106 106) u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3335,(R Z6949 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z700,(R Z4531 u114 114),Z700,Z700⟩,⟨Z1641,(R (R Z5173 u20 20) u84 84),Z1641,Z1641⟩,⟨Z2584,(R Z6130 u28 28),Z2584,Z2584⟩,⟨Z3534,Z7080,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,Z7326,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4814 u76 76),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 Z1856 104),(R (R Z5367 u90 90) u114 114),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2868,Z6715,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),(R Z4058 u90 90),(R Z7614 u44 44),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z4969 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2078 104),(R Z5638 u114 114),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6859 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,(R Z4262 u90 90),Z551,Z551⟩,⟨(R Z1496 u125 125),(R (R Z5107 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2415,(R Z5823 u114 114),Z2415,Z2415⟩,⟨Z3385,Z6979,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R Z4595 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),(R Z5206 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2648,Z6206,Z2648,Z2648⟩,⟨Z3596,(R (R Z7133 u28 28) u44 44),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7182,(R u1 Z17 1)⟩,⟨Z779,Z4730,Z779,Z779⟩,⟨Z1729,(R (R Z5271 u106 106) u114 114),Z1729,Z1729⟩,⟨(R u56 Z2677 56),Z6394,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7416,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R (R Z4870 u76 76) u107 107) u114 114),Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R (R Z5403 u90 90) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2947 57),Z6749,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7710,(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R Z5019 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2206,(R Z5687 u114 114),Z2206,Z2206⟩,⟨(R Z3234 u64 64),(R Z6897 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z647,(R Z4383 u106 106),Z647,Z647⟩,⟨Z1581,(R (R Z5133 u20 20) u84 84),Z1581,Z1581⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5990 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3449,Z7025,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R Z7217 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5329 u90 90),Z1779,Z1779⟩,⟨(R u117 Z2758 117),(R Z6519 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z290,(R Z3895 u76 76),Z7488,Z290⟩,⟨Z1116,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1116,Z1116⟩,⟨(R u104 Z1965 104),(R Z5543 u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6782,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4162 u20 20) u84 84),Z7774,Z436⟩,⟨(R u91 Z1375 91),(R (R Z5060 u20 20) u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2320 u46 46),Z5745,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3303 126),Z6924,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z682,Z4440,Z682,Z682⟩,⟨Z1606,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2515 57),(R Z6086 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z7062,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R Z7287 u44 44),(R u65 Z65 65)⟩,⟨Z864,(R (R Z4775 u76 76) u107 107),Z864,Z864⟩,⟨Z1828,(R (R Z5353 u90 90) u106 106),Z1828,Z1828⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6658 u44 44),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4011 u76 76) u106 106),(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z4939 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5602 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6829 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4199,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1447,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R Z5794 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z6959,Z3352,Z3352⟩⟩,⟨⟨Z704,(R (R Z4554 u106 106) u107 107),Z704,Z704⟩,⟨Z1646,(R (R (R Z5182 u20 20) u84 84) u114 114),Z1646,Z1646⟩,⟨Z2619,Z6145,Z2619,Z2619⟩,⟨Z3550,(R Z7091 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z7336,Z141⟩,⟨(R u91 Z958 91),(R Z4830 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1860,(R (R Z5374 u90 90) u106 106),Z1860,Z1860⟩,⟨(R u56 Z2885 56),Z6720,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4076,(R Z7633 u28 28),(R u71 Z332 71)⟩,⟨Z1182,(R Z4981 u106 106),Z1182,Z1182⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5657 u114 114),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6867,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4274 u90 90) u106 106),Z609,Z609⟩,⟨(R u126 Z1530 126),(R (R Z5114 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,Z5837,Z2429,Z2429⟩,⟨Z3413,Z6984,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R Z4618 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5227,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6247,Z2655,Z2655⟩,⟨Z3611,Z7143,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7192 u28 28),(R u65 Z21 65)⟩,⟨Z788,(R Z4734 u76 76),Z788,Z788⟩,⟨Z1751,(R Z5283 u107 107),Z1751,Z1751⟩,⟨Z2700,(R Z6410 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R Z7445 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1095,(R Z4882 u76 76),Z1095,Z1095⟩,⟨Z1931,(R Z5417 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6754 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4136 u20 20) u84 84),Z7730,(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5024 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,(R (R Z5708 u106 106) u107 107),Z2285,Z2285⟩,⟨Z3255,Z6902,Z3255,Z3255⟩⟩,⟨⟨Z652,Z4391,Z652,Z652⟩,⟨(R u91 Z1585 91),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2482 104),Z6017,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3455,Z7038,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7249 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R (R Z5334 u90 90) u114 114),Z1791,Z1791⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6538 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z294,(R (R (R Z3978 u20 20) u76 76) u84 84),Z7510,Z294⟩,⟨Z1123,(R (R (R Z4915 u20 20) u84 84) u114 114),Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R (R Z5553 u107 107) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z6789 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,(R (R (R Z4167 u20 20) u84 84) u114 114),(R Z7804 u44 44),Z450⟩,⟨(R u91 Z1379 91),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R (R Z5759 u106 106) u107 107),Z2325,Z2325⟩,⟨Z3319,Z6929,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4464,Z687,Z687⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6106,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7070,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7298,(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,(R (R Z5357 u90 90) u114 114),Z1846,Z1846⟩,⟨(R u56 Z2833 56),(R Z6690 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4030 u76 76),(R Z7590 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2057 104),(R (R Z5619 u107 107) u114 114),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3114,(R Z6840 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R Z514 u27 27),Z4223,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1471 u30 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,(R Z5801 u107 107),Z2401,Z2401⟩,⟨Z3359,Z6969,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4567 u106 106) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R Z5194 u90 90),Z1652,Z1652⟩,⟨Z2632,Z6162,Z2632,Z2632⟩,⟨Z3568,(R Z7108 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R Z7356 u28 28),Z163⟩,⟨Z1025,(R Z4841 u76 76),Z1025,Z1025⟩,⟨Z1864,(R (R Z5380 u90 90) u106 106),Z1864,Z1864⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6731,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4086 u107 107),(R Z7645 u28 28),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R Z4992 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2095 57),(R (R Z5666 u106 106) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),Z6884,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z623,(R Z4283 u90 90),Z623,Z623⟩,⟨(R u126 Z1542 126),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2437,Z5846,Z2437,Z2437⟩,⟨Z3425,(R Z6993 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z4627 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5240,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6325,Z2659,Z2659⟩,⟨Z3616,(R Z7154 u44 44),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3621,(R Z7168 u44 44),(R u1 Z7 1)⟩,⟨Z770,Z4667,Z770,Z770⟩,⟨Z1706,(R Z5252 u114 114),Z1706,Z1706⟩,⟨Z2664,Z6358,Z2664,Z2664⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3858,(R Z7384 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1056 117),(R (R Z4853 u76 76) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1895 u53 53),(R (R Z5389 u90 90) u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4115,(R Z7683 u44 44),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5000,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5675 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3208 126),Z6889,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z631,(R Z4308 u90 90),Z631,Z631⟩,⟨Z1557,(R (R Z5126 u20 20) u84 84),Z1557,Z1557⟩,⟨(R Z2450 u107 107),Z5868,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3434,Z7006,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,Z7199,(R u65 Z26 65)⟩,⟨(R Z805 u76 76),(R (R Z4741 u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5292 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6446,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z3880,Z7459,Z268⟩,⟨Z1103,(R (R Z4893 u76 76) u114 114),Z1103,Z1103⟩,⟨(R u104 Z1951 104),(R Z5522 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z6761,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4147 u20 20) u84 84),(R (R Z7763 u28 28) u44 44),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5036 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5719 u107 107) u114 114),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3260 u125 125),Z6911,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4418,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u91 Z1591 91),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u104 Z2491 104),Z6031,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3471,(R Z7049 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7258,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5341 u90 90),Z1814,Z1814⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6614 u44 44),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3994 u76 76),(R Z7523 u28 28),(R u7 Z302 7)⟩,⟨Z1128,Z4926,Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5564,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z6796 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z459,(R (R Z4182 u20 20) u84 84),(R Z7828 u44 44),Z459⟩,⟨(R u91 Z1389 91),(R (R Z5071 u20 20) u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2342 u125 125),(R Z5772 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3325,Z6940,Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z4515 u106 106),Z695,Z695⟩,⟨Z1637,(R (R Z5170 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2579,Z6122,Z2579,Z2579⟩,⟨Z3530,Z7075,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,Z7314,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4794 u76 76) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1853,(R (R Z5364 u90 90) u107 107),Z1853,Z1853⟩,⟨(R u117 Z2864 117),Z6710,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4051 u20 20) u84 84),(R Z7596 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4951 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2071 104),Z5630,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3119,(R Z6847 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4251,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,(R (R Z5104 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2408,(R Z5817 u114 114),Z2408,Z2408⟩,⟨Z3380,Z6975,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R Z4587 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5199 u90 90) u107 107),Z1659,Z1659⟩,⟨Z2645,Z6178,Z2645,Z2645⟩,⟨Z3593,Z7126,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7178 u28 28),(R u1 Z14 1)⟩,⟨Z776,(R Z4690 u114 114),Z776,Z776⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨Z2668,Z6374,Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3862,(R Z7401 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,(R (R Z4867 u76 76) u106 106),Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R Z5396 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2944 57),Z6745,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4122 u20 20) u84 84),(R Z7695 u28 28),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5012 u106 106) u107 107),Z1235,Z1235⟩,⟨Z2200,(R Z5681 u114 114),Z2200,Z2200⟩,⟨Z3231,Z6893,Z3231,Z3231⟩⟩,⟨⟨Z641,Z4371,Z641,Z641⟩,⟨(R Z1578 u27 27),(R (R Z5130 u20 20) u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3445,Z7021,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R Z7205 u28 28),(R u65 Z30 65)⟩,⟨(R Z809 u76 76),(R Z4750 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1770,Z5312,Z1770,Z1770⟩,⟨(R u117 Z2749 117),(R Z6494 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z287,Z3884,(R Z7483 u44 44),Z287⟩,⟨Z1113,(R (R Z4908 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u104 Z1961 104),(R Z5536 u114 114),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7767 u28 28),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),Z5056,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2316 u46 46),Z5736,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3293 126),Z6920,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z679,(R Z4431 u106 106),Z679,Z679⟩,⟨(R u91 Z1597 91),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2500 104),(R Z6062 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7270,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z4771 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5347 u90 90),Z1818,Z1818⟩,⟨(R u62 Z2790 62),Z6642,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4002 u76 76),(R Z7548 u44 44),(R u7 Z307 7)⟩,⟨(R u7 Z1137 7),(R Z4931 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5586,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6818,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4187 u20 20) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1393 91),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2347 u125 125),(R Z5788 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,Z6953,Z3337,Z3337⟩⟩,⟨⟨Z701,(R Z4532 u114 114),Z701,Z701⟩,⟨Z1642,(R (R Z5176 u20 20) u84 84),Z1642,Z1642⟩,⟨Z2585,(R Z6131 u28 28),Z2585,Z2585⟩,⟨Z3545,Z7083,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,Z7332,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z4816 u76 76) u106 106),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1857 104),(R Z5371 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2869,Z6716,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),(R Z4059 u90 90),(R Z7627 u44 44),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z4971,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5642 u114 114),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6860,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,(R Z4263 u90 90),Z557,Z557⟩,⟨(R Z1497 u125 125),(R (R Z5108 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,(R Z5826 u114 114),Z2418,Z2418⟩,⟨Z3386,Z6980,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4598 u107 107) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5207 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z6209,Z2649,Z2649⟩,⟨Z3608,(R Z7134 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7188,(R u1 Z18 1)⟩,⟨Z780,Z4731,Z780,Z780⟩,⟨Z1734,(R Z5275 u106 106),Z1734,Z1734⟩,⟨(R u56 Z2678 56),Z6395,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R Z7430 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z4875 u76 76) u107 107),Z1082,Z1082⟩,⟨Z1919,(R (R Z5406 u90 90) u114 114),Z1919,Z1919⟩,⟨(R u57 Z2948 57),Z6750,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7714 u44 44),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5020 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,(R Z5693 u114 114),Z2207,Z2207⟩,⟨Z3245,Z6898,Z3245,Z3245⟩⟩,⟨⟨Z649,(R Z4384 u106 106),Z649,Z649⟩,⟨Z1582,(R (R Z5136 u20 20) u84 84),Z1582,Z1582⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z5998,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3451,Z7026,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,Z7227,(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5330 u90 90) u106 106),Z1787,Z1787⟩,⟨(R u117 Z2761 117),Z6521,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z291,(R Z3911 u90 90),(R Z7491 u28 28),Z291⟩,⟨Z1118,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1118,Z1118⟩,⟨(R u104 Z1966 104),(R (R Z5545 u106 106) u114 114),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4163 u20 20) u84 84),(R Z7778 u44 44),Z440⟩,⟨(R u91 Z1376 91),(R (R Z5061 u20 20) u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2321,Z5752,Z2321,Z2321⟩,⟨(R u126 Z3306 126),Z6925,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,Z4443,Z683,Z683⟩,⟨Z1614,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1614,Z1614⟩,⟨(R Z2530 u53 53),Z6089,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3505,(R Z7064 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7288 u44 44),(R u65 Z66 65)⟩,⟨Z882,(R Z4777 u76 76),Z882,Z882⟩,⟨Z1834,(R (R Z5354 u90 90) u107 107),Z1834,Z1834⟩,⟨(R u126 Z2818 126),Z6661,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4014 u76 76) u107 107),(R Z7578 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z4940 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5607,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6835 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4203,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1461,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R (R Z5796 u107 107) u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,(R Z6961 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R Z4555 u106 106) u107 107),Z705,Z705⟩,⟨Z1649,(R (R Z5185 u20 20) u84 84),Z1649,Z1649⟩,⟨Z2620,(R Z6154 u44 44),Z2620,Z2620⟩,⟨Z3563,(R Z7097 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z156,Z3826,Z7337,Z156⟩,⟨(R u91 Z961 91),(R (R Z4832 u76 76) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1861 104),(R (R Z5375 u90 90) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u56 Z2891 56),(R Z6721 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4079,(R Z7639 u44 44),(R u71 Z333 71)⟩,⟨Z1184,Z4983,Z1184,Z1184⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z6878 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z615,(R (R Z4275 u90 90) u106 106),Z615,Z615⟩,⟨(R u126 Z1535 126),(R (R Z5115 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2430,(R Z5838 u114 114),Z2430,Z2430⟩,⟨Z3415,Z6986,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R Z4619 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5229 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6271,Z2656,Z2656⟩,⟨Z3613,(R Z7148 u44 44),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7193,(R u65 Z22 65)⟩,⟨Z798,(R (R Z4735 u76 76) u90 90),Z798,Z798⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5284 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6411 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,(R Z7446 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z4883 u76 76) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5510,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2953 121),Z6756,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4138 u20 20) u84 84),(R (R Z7744 u28 28) u44 44),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5027 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5711 u106 106) u114 114),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3256,Z6903,Z3256,Z3256⟩⟩,⟨⟨Z653,Z4394,Z653,Z653⟩,⟨(R u91 Z1586 91),(R (R Z5140 u20 20) u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u104 Z2485 104),Z6018,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R Z7250 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1792,(R Z5335 u90 90),Z1792,Z1792⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6554 u28 28) u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z295,(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7512 u28 28),Z295⟩,⟨Z1124,(R (R Z4919 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u7 Z1992 7),(R Z5557 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6790,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,(R (R (R Z4168 u20 20) u84 84) u114 114),(R Z7812 u44 44),Z452⟩,⟨(R u91 Z1384 91),(R (R Z5065 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2332,(R (R Z5762 u106 106) u114 114),Z2332,Z2332⟩,⟨Z3320,Z6931,Z3320,Z3320⟩⟩,⟨⟨Z689,Z4467,Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3521,Z7071,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7299,(R u65 Z70 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4787 u76 76) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u104 Z1849 104),(R Z5358 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u56 Z2834 56),(R Z6694 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4042 u76 76),(R Z7591 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4944 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2058 104),(R Z5623 u107 107),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3115,(R Z6841 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z515,Z4227,Z515,Z515⟩,⟨(R Z1472 u30 30),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,(R (R Z5805 u107 107) u114 114),Z2402,Z2402⟩,⟨Z3372,Z6970,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z4582 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5195 u90 90),Z1654,Z1654⟩,⟨Z2634,Z6166,Z2634,Z2634⟩,⟨Z3569,(R Z7114 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3832,(R Z7359 u28 28),(R Z164 u20 20)⟩,⟨Z1044,(R (R Z4843 u76 76) u114 114),Z1044,Z1044⟩,⟨Z1868,(R (R Z5381 u90 90) u106 106),Z1868,Z1868⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6732,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4087 u107 107),(R Z7646 u28 28),(R u7 Z337 7)⟩,⟨Z1210,(R Z4993 u107 107),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z5667 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6885,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,(R (R Z4291 u90 90) u114 114),Z625,Z625⟩,⟨(R u126 Z1546 126),(R (R Z5119 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2441,Z5852,Z2441,Z2441⟩,⟨Z3427,(R Z6994 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4643,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R Z6334 u44 44),Z2660,Z2660⟩,⟨Z3617,Z7155,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34105 ok34105)
