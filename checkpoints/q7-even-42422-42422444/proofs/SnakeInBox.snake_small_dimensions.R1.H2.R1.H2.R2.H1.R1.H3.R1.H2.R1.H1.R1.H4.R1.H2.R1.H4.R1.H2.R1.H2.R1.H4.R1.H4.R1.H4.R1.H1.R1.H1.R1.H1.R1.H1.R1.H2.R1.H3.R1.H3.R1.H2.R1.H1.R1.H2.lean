import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s32500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 55528894275589) (lf 12885606464) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107668906183) (lf 8412697192288196706376) (lf 128107668906183) (lf 128107668906183)) (node (lf 202317522370640) (lf 936849887898239002) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1138699) (lf 85767678558219) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8265006121918684200988) (lf 3154468903) (lf 3154468903)) (node (lf 114912791167120) (lf 972865488697360416) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248936127) (lf 7305766428382346068006) (lf 17248936127) (lf 17248936127))) (node (node (lf 1204243) (lf 1053944576715079738) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1008926169741606952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 7674638242969750470664) (lf 53332690018385) (lf 53332690018385)) (lf 3244321)) (node (node (lf 103914386186381) (lf 1117021358502264843) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421857) (lf 8634058111277509328950) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941383) (lf 1044949472155140108) (lf 135805726941383) (lf 135805726941383)) (lf 3490125))) (node (node (node (lf 1597573) (lf 10469212167) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 14630469708) (lf 127005338427555) (lf 127005338427555)) (node (lf 99739700883462732043010058) (lf 1008926169741606988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 828759099197227040) (lf 2023651) (lf 2023651))) (node (node (lf 10537246853) (lf 119856096297000) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 1026906483659030556) (lf 1450033) (lf 1450033)) (node (lf 1777813) (lf 936857581996605510) (lf 1777813) (lf 1777813)) (node (lf 3252619) (lf 936849889374634032) (lf 3252619) (lf 3252619))) (node (node (lf 1243008891726479364) (lf 981894675969933323) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11585104751532957843482) (lf 1026922976333217844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589619360) (lf 1044949471886704648) (lf 140752589619360) (lf 140752589619360)) (lf 3211569)) (node (node (lf 4228112411) (lf 426024) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9150485882748046737466) (lf 5033746499) (lf 5033746499)) (node (lf 1117020816129425608) (lf 7674737328758622568468) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 136354072559706) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 1053962166686400598) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986667575) (lf 1044926384021225508) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 126450682724363) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 123151745187880) (lf 12550856883) (lf 12550856883)) (node (lf 1549291054346977352) (lf 828744803935240200) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244301) (lf 104465953439806) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 123154362794070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581245) (lf 125351037075508) (lf 1581245) (lf 1581245)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (lf 3506491)) (node (node (lf 10625756950164884652048) (lf 13422362676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646725) (lf 9150611983537613340730) (lf 1646725) (lf 1646725)) (node (lf 129207851638955) (lf 6494001593950499291158) (lf 129207851638955) (lf 129207851638955)) (lf 3506533))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (node (lf 15906250917) (lf 85767007666204) (lf 15906250917) (lf 15906250917)) (node (lf 13893198023) (lf 9150639022727563657306) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315186392) (lf 1044953871812329508) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288473609) (lf 1116992771199516683) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 105558217064488) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 7674566185375712411656) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 130857454469230) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 1026943869403299936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 900819986804178998) (lf 12953575583) (lf 12953575583)) (node (lf 65427854647335) (lf 828753600296828940) (lf 65427854647335) (lf 65427854647335)) (lf 3211591)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 8486511185782886891584) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 127555698081814) (lf 1957999) (lf 1957999)) (lf 3408241)))) (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399305) (lf 8412724213885960978504) (lf 14027399305) (lf 14027399305)) (node (lf 202317387923504) (lf 1044943975536443418) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 614411) (lf 1035913683047514123) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 8265042150715703230492) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 101166210834470) (lf 1728595) (lf 1728595)) (node (lf 17181884606) (lf 1044943976341749798) (lf 17181884606) (lf 17181884606))) (node (node (lf 1812127763) (lf 105558217064459) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 1117012562409111592) (lf 12886417590) (lf 12886417590)) (node (lf 53332555800609) (lf 909828288926007304) (lf 53332555800609) (lf 53332555800609)) (lf 3211559)) (node (node (lf 103914386137229) (lf 100066027552796) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744801) (lf 9150593966940080570422) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 6125012668180596998164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369))) (node (node (node (lf 1204363) (lf 1105960) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 15704342604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1117012562409111628) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 127555698163744) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 126453166161960) (lf 647185) (lf 647185)) (node (lf 35737416572945) (lf 8486484144393913319452) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106488855) (lf 5903588682303826657288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 7674737344151785357360) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 1035937872303685643) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 1008911876090232884) (lf 103916399583387) (lf 103916399583387)) (node (lf 6913040483) (lf 1071984263790706696) (lf 6913040483) (lf 6913040483)) (lf 3375413)) (node (node (lf 6375858207) (lf 13422362664) (lf 6375858207) (lf 6375858207)) (node (lf 1663171) (lf 1026922976333365306) (lf 1663171) (lf 1663171)) (node (lf 59930564976683) (lf 936830092662407188) (lf 59930564976683) (lf 59930564976683)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 1105996) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 136354475212896) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465223) (lf 1053967664244621398) (lf 5436465223) (lf 5436465223)) (node (lf 2023655) (lf 7969786163542802956324) (lf 2023655) (lf 2023655))) (node (node (lf 1433735) (lf 837769590141796363) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 981884780365135912) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 675614717204676616) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 126450683002891) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 126450683002932) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382426148) (lf 8781316788803793485836) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277119)) (node (node (lf 123708011454623) (lf 15033172020) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 105558888251456) (lf 1630279) (lf 1630279)) (node (lf 1062978719843958954) (lf 7969741119849947774998) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457383))) (node (node (node (lf 1122313) (lf 15704342539) (lf 1122313) (lf 1122313)) (node (lf 15906152589) (lf 1026906483658752028) (lf 15906152589) (lf 15906152589)) (node (lf 44535523156041) (lf 8634112177562782056544) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007723) (lf 7305703377987562766374) (lf 1007723) (lf 1007723))) (node (node (lf 5436219409) (lf 102259682131979) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 1008916274136809512) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869853) (lf 828752500516749320) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7969930297422576746566) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 1053965465221333003) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 100061330112566) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012120989734) (lf 828755799320117260) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342663)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 109956934762568) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 1044943975268007958) (lf 7449927759) (lf 7449927759)) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 13422477384) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668971721) (lf 9150611991234194735176) (lf 128107668971721) (lf 128107668971721)) (node (lf 974931) (lf 1044925284241145888) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 102258474024971) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 85767678951452) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 127555160989744) (lf 1794259) (lf 1794259)) (node (lf 2105569) (lf 1044953871946547238) (lf 2105569) (lf 2105569))) (node (node (lf 14161191059) (lf 1008911878707740736) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1053967664244621352) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 127555697967112) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457321)) (node (node (lf 846763051944411276) (lf 10469605404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 7305649324896429572116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993))) (node (node (node (lf 1597587) (lf 1138740) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 15301640278) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 1117015860944044108) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 958565) (lf 1044943975939096608) (lf 958565) (lf 958565))) (node (node (lf 385055) (lf 100064618266676) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 8486511165991677591580) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 7674512142180183867400) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7969930285327948841008) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 123151745384459) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221098) (lf 981894675969933364) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (lf 3522869)) (node (node (lf 10671579287) (lf 15033172008) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1035930175722405946) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261609002) (lf 7010456384819777716246) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 14630838362) (lf 11074183301) (lf 11074183301)) (node (lf 11879669901) (lf 136354877866086) (lf 11879669901) (lf 11879669901)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 936849888569327652) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 100061329932299) (lf 1695919) (lf 1695919)) (node (lf 11363716796102272647188) (lf 900822184887795752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52233044189259) (lf 828747002958528520) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 127556906319946) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 1026940568519524363) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148511) (lf 1026943867054456884) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789605) (lf 6272586616372495335436) (lf 15369789605) (lf 15369789605)) (lf 3408193)) (node (node (lf 123708011454609) (lf 16643981364) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 1035933474257207360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742821) (lf 7674638250666331865110) (lf 7315742821) (lf 7315742821)) (lf 3457387))) (node (node (node (lf 9740205138888510980100) (lf 16644137080) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877965000844) (lf 8264961085922410414108) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 6510223437) (lf 666609718919331852) (lf 6510223437) (lf 6510223437)) (node (lf 1007709) (lf 855785095410728998) (lf 1007709) (lf 1007709))) (node (node (lf 14026940557) (lf 981886982677020730) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 123151745384488) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 1044925282630533128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 127556637147206) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 1035953267949748324) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 1035927976699068470) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726957799) (lf 7305703363693911605260) (lf 135805726957799) (lf 135805726957799)) (lf 3162443)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061188665352) (lf 1053952271081635912) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 131407411994831) (lf 1044953870872805398) (lf 131407411994831) (lf 131407411994831)) (lf 3473779)))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 126457259802696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 123151745466444) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7969741125347505913888) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 9060319272) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 1035913683047907356) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 114361558327376) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 7674737340853250474026) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013756563) (lf 1053947873035026443) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 981884780365135924) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622460577) (lf 891787499318853640) (lf 123709622460577) (lf 123709622460577)) (lf 3244331)) (node (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 900822185156345914) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 1044926382947483668) (lf 136904835899593) (lf 136904835899593)) (lf 3391835))) (node (node (node (lf 872488965) (lf 12483354682) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1053968763756265548) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 9328754740) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 9150611967044938924060) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 5682272789415183171592) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 1071984266475061296) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 128649974611979) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 1117002666804314164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 828743704692031500) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 53328528777233) (lf 16643981352) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646787) (lf 9150566947541339553850) (lf 1646787) (lf 1646787)) (node (lf 131407546245291) (lf 7969714098252183502870) (lf 131407546245291) (lf 131407546245291)) (lf 3375461))) (node (node (node (lf 73735) (lf 15033171979) (lf 73735) (lf 73735)) (node (lf 15906201765) (lf 981870486713860124) (lf 15906201765) (lf 15906201765)) (node (lf 7449862223) (lf 8634103167064992415834) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 1044943976207532068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731789) (lf 1035927976698888203) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1026922976333217832) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 6125039683181291503624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277077) (lf 1071971072872398928) (lf 3277077) (lf 3277077))) (node (node (lf 120409073885339) (lf 1053962168901124186) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 864791189114060854) (lf 106115691405495) (lf 106115691405495)) (node (lf 1062977070778040484) (lf 828750301761896460) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 12214435894) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007486189767) (lf 8486484164185122619456) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 891813891356016662) (lf 7315693645) (lf 7315693645)) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 837755301926486044) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 8043618171436002656284) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 101165137092630) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 972878685722574886) (lf 2105533) (lf 2105533))) (node (node (lf 11879587985) (lf 1026922978950807610) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 123151745466408) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393488019486) (lf 7969741112153366380552) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 1071984268622544976) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397525) (lf 1053968765970890854) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 1053942375477067830) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288167) (lf 7305766414088694906892) (lf 135805324288167) (lf 135805324288167)) (lf 3342667)) (node (node (lf 15235113123) (lf 128655343566906) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 1035937872303800392) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 7305658335394219212826) (lf 16040911023) (lf 16040911023)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 119859653066816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147913) (lf 8486484168583169130568) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317522370608) (lf 855768597904474138) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 106507) (lf 981870486713761803) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 900805692481929244) (lf 4228243499) (lf 4228243499)) (node (lf 123159329751184) (lf 127554087247904) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577847487) (lf 7674737338654227218470) (lf 16577847487) (lf 16577847487))) (node (node (lf 1543675923) (lf 1116994970222805003) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1026940568519524392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 7969786148149640167432) (lf 53332690018337) (lf 53332690018337)) (lf 3277089)) (node (node (lf 88521223348365) (lf 1117021359777448042) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 9150566945342316298294) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 1044953870201716748) (lf 135805726941351) (lf 135805726941351)) (lf 3539277))) (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 15033172044) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1026940568519524428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 7305703374689027883040) (lf 2023635) (lf 2023635))) (node (node (lf 702640716170477700) (lf 123154362794024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 1035913683047989276) (lf 35737416622121) (lf 35737416622121)) (node (lf 14497235092) (lf 127557308424272) (lf 14497235092) (lf 14497235092)) (node (lf 3318163) (lf 972878686393663536) (lf 3318163) (lf 3318163))) (node (node (lf 1243022085866012676) (lf 1008916276754251848) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11585104749883086422042) (lf 900825483422728244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589553824) (lf 972852292611670024) (lf 140752589553824) (lf 140752589553824)) (lf 3244337)) (node (node (lf 6375596059) (lf 12214255656) (lf 6375596059) (lf 6375596059)) (node (lf 6644392003) (lf 102260353368122) (lf 6644392003) (lf 6644392003)) (node (lf 136355080093896) (lf 7969885233938512265236) (lf 136355080093896) (lf 136355080093896)) (lf 3162463))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (node (lf 12550758563) (lf 125359358771296) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285802504204) (lf 1117012562409111638) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2040055) (lf 828755800930730020) (lf 2040055) (lf 2040055))) (node (node (lf 1433739) (lf 126453166161972) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 126450682724392) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248956297302) (lf 7305586267904576503816) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293453) (lf 127556101013566) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 123151745466379) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 126450682921012) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 7969660049559096819724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 87046201075363972919820304) (lf 622644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369576581) (lf 9150639005135377612858) (lf 15369576581) (lf 15369576581)) (node (lf 1071986469458690250) (lf 828753600967917590) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539301))) (node (node (node (lf 1237127) (lf 15436177510) (lf 1237127) (lf 1237127)) (node (lf 12685025421) (lf 85767678754844) (lf 12685025421) (lf 12685025421)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315186360) (lf 1071984265669754916) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091763) (lf 981890277923356712) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 7969714090555602108424) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 7674737351848366751806) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539944263818) (lf 1035951068658057312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 8043681236124437119030) (lf 105015911309487) (lf 105015911309487)) (node (lf 13208400242012121219142) (lf 7305658327697637818380) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975)) (node (node (lf 6644080675) (lf 126456051843126) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 8634103152771341254720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 855766398881218582) (lf 7449960551) (lf 7449960551)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 8486511190180933402696) (lf 15638143177) (lf 15638143177)) (node (lf 958563) (lf 6125057710773940551712) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 1116978477548142603) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 8412616103305648078876) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 127554489901094) (lf 6107619411) (lf 6107619411)) (node (lf 17181819070) (lf 7969930279830390702118) (lf 17181819070) (lf 17181819070))) (node (node (lf 10134659219) (lf 105562176667712) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1026943867054456872) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 936849886690279432) (lf 53332555735073) (lf 53332555735073)) (lf 3227943)) (node (node (lf 720662262378037388) (lf 102265050841116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557171377) (lf 8634103147273783115830) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 7305604288900155785236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342673))) (node (node (node (lf 1335435) (lf 1138728) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 16643981388) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 1026943867054456908) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 7305766425083811184672) (lf 1728691) (lf 1728691))) (node (node (lf 253963) (lf 128649974317067) (lf 253963) (lf 253963)) (node (lf 4362477609) (lf 8634058096983858167836) (lf 4362477609) (lf 4362477609)) (node (lf 52232641470535) (lf 1044912088490803208) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 7969885249331675054128) (lf 3514795) (lf 3514795))) (node (node (lf 47832446984211) (lf 1117002668079775816) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276699) (lf 1026926274868150324) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (lf 3391797)) (node (node (lf 10805829787) (lf 622632) (lf 10805829787) (lf 10805829787)) (node (lf 1728707) (lf 1035930175722324026) (lf 1728707) (lf 1728707)) (node (lf 61030076604459) (lf 1044949472692011028) (lf 61030076604459) (lf 61030076604459)) (lf 3318163))) (node (node (node (lf 1122437) (lf 622603) (lf 1122437) (lf 1122437)) (node (lf 8633913991695749628042) (lf 126459138850916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 1117018059967332438) (lf 6376005711) (lf 6376005711)) (node (lf 2023607) (lf 1044931881579446308) (lf 2023607) (lf 2023607))) (node (node (lf 1695879) (lf 837769595577647158) (lf 1695879) (lf 1695879)) (node (lf 837769598262853778) (lf 1026920777309929512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930377) (lf 1044917586049024008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 108863999950918) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 136348502523990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 1026940568519524404) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603345245797105700) (lf 828744804203675660) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3309887)) (node (node (lf 106113677893777) (lf 15301640244) (lf 106113677893777) (lf 106113677893777)) (node (lf 47833655337027) (lf 981890277923455040) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071985919098699946) (lf 747680007824130070) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359083))) (node (node (node (lf 40134925950981) (lf 15704612970) (lf 40134925950981) (lf 40134925950981)) (node (lf 846773498378748044) (lf 1035913683047710748) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6510223439) (lf 9150621011627589025888) (lf 6510223439) (lf 6510223439)) (node (lf 1007707) (lf 7674638259462424887334) (lf 1007707) (lf 1007707))) (node (node (lf 9731940489) (lf 102263910137914) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 1026930672914726952) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 7305649318299359805448) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 936857580453101638) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 981884780365316150) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 7305676342096147333132) (lf 131407277777123) (lf 131407277777123)) (lf 3424585)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 981894675969966152) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833839) (lf 7969930271034297679894) (lf 61030076833839) (lf 61030076833839)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 119860189937736) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107132035209) (lf 9150620998433449492552) (lf 128107132035209) (lf 128107132035209)) (node (lf 974899) (lf 6494001599448057430048) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 102263909990440) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 981870486714155036) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 104465953677374) (lf 1728707) (lf 1728707)) (node (lf 2105537) (lf 1071984265803972646) (lf 2105537) (lf 2105537))) (node (node (lf 10403111059) (lf 1008911876090232843) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 837769590141796404) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738332016672) (lf 7969849198544423469064) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522857)) (node (node (lf 846764701413179532) (lf 10469687324) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197695665) (lf 864793388137316410) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835916005) (lf 1044925283435839508) (lf 136904835916005) (lf 136904835916005)) (lf 3277145))) (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 15435874390) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 1035953265466703948) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 958517) (lf 7969930276531855818784) (lf 958517) (lf 958517))) (node (node (lf 647215) (lf 100064886702132) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 8634085118581622439964) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151174) (lf 7969660047360073564168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 1044949474571059248) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 125353386082380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844221082) (lf 1008916274136809524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235)) (lf 3359031)) (node (node (lf 12819095707) (lf 15301640232) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8265123232001670463546) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261412394) (lf 693636812295585814) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473761))) (node (node (node (lf 1220741) (lf 14630469643) (lf 1220741) (lf 1220741)) (node (lf 15906250923) (lf 136355146301546) (lf 15906250923) (lf 15906250923)) (node (lf 7449731147) (lf 8634085152666482901082) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 127555698196516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461588500) (lf 102259682132008) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 7010456377123196321800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 972891881070067792) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 1026940571136852058) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 1117018059967332404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906709733) (lf 7305604284502109274124) (lf 15906709733) (lf 15906709733)) (lf 3440961)) (node (node (lf 864779649745649808) (lf 102266795671606) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 1026926274868330560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742797) (lf 7969786155846221561878) (lf 7315742797) (lf 7315742797)) (lf 3506539))) (node (node (node (lf 79791760605864921497911300) (lf 85770966990876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877562298508) (lf 8412535038512355262492) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6510223433) (lf 765688910319009804) (lf 6510223433) (lf 6510223433)) (node (lf 893021) (lf 891813892429758502) (lf 893021) (lf 893021))) (node (node (lf 10805715081) (lf 1008908580172857402) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 125351037075496) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 828753600028393480) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326235) (lf 1044953874362466378) (lf 3326235) (lf 3326235))) (node (node (lf 51129505521685) (lf 1053967664244621323) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581121) (lf 1008906378532274230) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 891813890684928012) (lf 131407277777095) (lf 131407277777095)) (lf 3195211)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658451976) (lf 1117002666804346952) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16040943823) (lf 6125039693076896153626) (lf 16040943823) (lf 16040943823)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 100064618266635) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 128656283091016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 125351037157452) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 1044926383752790048) (lf 811059) (lf 811059))) (node (node (lf 9887797112474236461066) (lf 9328754728) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12819226791) (lf 1053928081825824796) (lf 12819226791) (lf 12819226791)) (node (lf 1777875) (lf 118759604838488) (lf 1777875) (lf 1777875)) (node (lf 3187075) (lf 7674755355251759988778) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 1116998268757737483) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1026920777309929524) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345375905) (lf 1044943974328483848) (lf 141302345375905) (lf 141302345375905)) (lf 3260715)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 900822185827434554) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117020816129425608) (lf 7305703368091958116372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 12482723851) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 125358956118106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 1117021358502264908) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 7305658340891777351716) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 5771788299) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 109955995041832) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 6051207670890045292552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 891817192172601406) (lf 3326217) (lf 3326217))) (node (node (lf 86871553228934) (lf 128652189450316) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559227) (lf 5771984948) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (lf 3391803)) (node (node (lf 53330676293661) (lf 12214255668) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369576643) (lf 8412724206189379584058) (lf 15369576643) (lf 15369576643)) (node (lf 131407411962059) (lf 6125057705276382412822) (lf 131407411962059) (lf 131407411962059)) (lf 3391845))) (node (node (node (lf 188423) (lf 15033524320) (lf 188423) (lf 188423)) (node (lf 15906201741) (lf 1008892084880736284) (lf 15906201741) (lf 15906201741)) (node (lf 14027448523) (lf 9150612001129799385178) (lf 14027448523) (lf 14027448523)) (node (lf 136905775325369) (lf 7969930278730879074340) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 1035927979182309430) (lf 3288473613) (lf 3288473613)) (node (lf 65424633159703) (lf 1035930175722176552) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698561738) (lf 6493974564656153624584) (lf 14698561738) (lf 14698561738)) (node (lf 3326229) (lf 118759604600920) (lf 3326229) (lf 3326229))) (node (node (lf 120409073901723) (lf 1117012562409111563) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 864791189785149494) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 7305631306099873546252) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1008911880453062800) (lf 12214517814) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 927851487757353094) (lf 8634058116775067467840) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906726117) (lf 936849887629803542) (lf 15906726117) (lf 15906726117)) (lf 3309935))) (node (node (node (lf 900799099506311300) (lf 864776894657298443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 8264979100320919928860) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 972859991139221526) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 101166210596902) (lf 1941693) (lf 1941693))) (node (node (lf 14027071633) (lf 1035930175722176523) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 125351037157416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913148743045081579550) (lf 1044926382142177288) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 127557845106776) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 1116992771199778870) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608413863) (lf 7674737324360576057356) (lf 128108608413863) (lf 128108608413863)) (lf 3391821)) (node (node (lf 8338730055520019054755) (lf 136351925076026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 1053952271081717832) (lf 13490512009) (lf 13490512009)) (node (lf 1076488969238724782) (lf 7969741122048971030554) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 123158187999296) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 8634058121173113978952) (lf 14564335817) (lf 14564335817)) (node (lf 1657385143260282928) (lf 7674737332057157451802) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 221195) (lf 1008892087498440732) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 900805693153017884) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 792723702625468452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181884654) (lf 7969885243834116915238) (lf 17181884654) (lf 17181884654))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1035947767908483112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 1044931879700398088) (lf 53332689952801) (lf 53332689952801)) (lf 3195173)) (node (node (lf 103914654638229) (lf 10469310492) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 8412724203990356328502) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 5682272796012252938260) (lf 131407143297191) (lf 131407143297191)) (lf 3178833))) (node (node (node (lf 1335431) (lf 10469212171) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 15301640268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 1035947767908483148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 891813892027105312) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 125353654517800) (lf 253969) (lf 253969)) (node (lf 3288719401) (lf 8265123215508996046876) (lf 3288719401) (lf 3288719401)) (node (lf 52232775721031) (lf 5460866824533992112136) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 127555698294832) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 1008916274136809483) (lf 10537312403) (lf 10537312403)) (node (lf 105016045559979) (lf 105558217064500) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214162190496) (lf 1044953869933281288) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3260721)) (node (node (lf 4228112407) (lf 12482723880) (lf 4228112407) (lf 4228112407)) (node (lf 11880144581317376917571) (lf 981886979388571706) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 136355080077512) (lf 1044943975133790228) (lf 136355080077512) (lf 136355080077512)) (lf 3211615))) (node (node (node (lf 9463472261) (lf 13422911560) (lf 9463472261) (lf 9463472261)) (node (lf 15771984035) (lf 126458870415456) (lf 15771984035) (lf 15771984035)) (node (lf 1695823) (lf 1026943867054456918) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 828759099465662500) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 128649974415371) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 100060658843688) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 7674521149379438624776) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 909835988728627270) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 125351037157387) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548445) (lf 119852807929908) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 666609716973174796) (lf 1876069) (lf 1876069)) (lf 3162431)) (node (node (lf 10625756967207516225552) (lf 704564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1876101) (lf 8043681241621995257920) (lf 1876101) (lf 1876101)) (node (lf 1071986469458690218) (lf 7305658333195195957270) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359079))) (node (node (node (lf 1368199) (lf 15704342535) (lf 1368199) (lf 1368199)) (node (lf 15906250893) (lf 981870486713958428) (lf 15906250893) (lf 15906250893)) (node (lf 16040714439) (lf 8634103170363527299168) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315055288) (lf 828755801064947750) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 109956263641128) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 720650713478463496) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 7969930293024530235454) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 1035951066443415563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 8265042165009354391606) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400242012121219110) (lf 7969741114352389636108) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 9150611986836148224064) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 7674737329858134196246) (lf 7449960527) (lf 7449960527)) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 30239321546787) (lf 136352327729216) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270217) (lf 8634085142770878251080) (lf 14564270217) (lf 14564270217)) (node (lf 1007735) (lf 6493992592248802672672) (lf 1007735) (lf 1007735))) (node (node (lf 1269899) (lf 9328558120) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 8633977032190565351452) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 101166479269930) (lf 5839151171) (lf 5839151171)) (node (lf 16510730430) (lf 1044949473899970598) (lf 16510730430) (lf 16510730430))) (node (node (lf 10403094675) (lf 105558888153099) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1053965465221333032) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 972878683709308936) (lf 53332287299617) (lf 53332287299617)) (lf 3260711)) (node (node (lf 846764701413228692) (lf 105563585773596) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557171361) (lf 9150611981338590085174) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 6125039689778361270292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063))) (node (node (node (lf 1597579) (lf 425991) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 14630469718) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1035951066443415628) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135255098540210) (lf 7674737335355692335136) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385035) (lf 128652189450280) (lf 385035) (lf 385035)) (node (lf 3288670225) (lf 9150566931048665137180) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907527) (lf 5534689829625983565832) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 891809489551409200) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 9060401228) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 109956263641140) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323)) (lf 3424565)) (node (node (lf 10805829783) (lf 704552) (lf 10805829783) (lf 10805829783)) (node (lf 1859779) (lf 1053944574500241466) (lf 1859779) (lf 1859779)) (node (lf 58830516477995) (lf 6051225692985136201750) (lf 58830516477995) (lf 58830516477995)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 1106006) (lf 10000375941) (lf 10000375941)) (node (lf 11879669925) (lf 128658162139236) (lf 11879669925) (lf 11879669925)) (node (lf 7449747535) (lf 1053968763756265558) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 891813892295540772) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 864791188308672523) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703204) (lf 1035927976698888232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136354476007624) (lf 5903651732698609958920) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 127556637884486) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 136347495612427) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 1035947767908483124) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603345246266892324) (lf 7305586270103599759372) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3350935)) (node (node (lf 123705863938193) (lf 15435874356) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834058006599) (lf 1008911876090331200) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 1044926383081701398) (lf 1941613) (lf 1941613)) (lf 3391851))) (node (node (node (lf 40134926016521) (lf 16644104312) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965000868) (lf 819740899189112860) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 53331750395977) (lf 9150639028225121796196) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 7969786164642314584102) (lf 1007675) (lf 1007675))) (node (node (lf 10805715085) (lf 102260353220619) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 1117002666804314152) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 7674584199774221926408) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 1044949476047454278) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521691) (lf 1117015860944044043) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819292335) (lf 1008906378532192310) (lf 12819292335) (lf 12819292335)) (node (lf 128108608643271) (lf 7453250294686092181516) (lf 128108608643271) (lf 128108608643271)) (lf 3457353)) (node (node (lf 12013838499) (lf 12482871354) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1008916274136842312) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 936831192174034966) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 123158724870216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 9150639012831959007304) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007715) (lf 828753601639006240) (lf 1007715) (lf 1007715))) (node (node (lf 9887580933094851559428) (lf 109960223064104) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 1008892084881031196) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 108864000188486) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 7305703380186586021930) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013723795) (lf 1026926274868150283) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 100060658843700) (lf 1531963) (lf 1531963)) (node (lf 12986944727638820388896) (lf 7674737322161552801800) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162411)) (node (node (lf 1302559) (lf 119857237147676) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 8043645209526441345082) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 828753600833699860) (lf 128108608659657) (lf 128108608659657)) (lf 3342681))) (node (node (node (lf 7158066364012550996100) (lf 12214951990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 15704342614) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 1053967664244621388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 1044949473497317408) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 102263909990452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995960976) (lf 9150593952646429409308) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151126) (lf 666607517949919240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 972874282844225584) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 125351037075467) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844155546) (lf 1026930672914726964) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15369789635) (lf 6272559594774731063308) (lf 15369789635) (lf 15369789635)) (lf 3408183)) (node (node (lf 12819095703) (lf 15435874344) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 109412288167125515646877738) (lf 1044919786011836438) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490145))) (node (node (node (lf 1351813) (lf 14630871130) (lf 1351813) (lf 1351813)) (node (lf 12684976293) (lf 85767007567900) (lf 12684976293) (lf 12684976293)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 7674737337554715590692) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1026920779659116598) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 981886979388424232) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 1044919785072312328) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 114361558089808) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 1035947767908483083) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893667069982) (lf 837769591349788726) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15638241445) (lf 7453178237092054122508) (lf 15638241445) (lf 15638241445)) (lf 3473729)) (node (node (lf 1008894837821505680) (lf 105565330604086) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 8265123235300205346880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893029) (lf 792716004097916950) (lf 893029) (lf 893029)) (lf 3539307))) (node (node (node (lf 9740205152083120300038) (lf 85765396856843) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877964951692) (lf 7379535384781250838556) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6510223377) (lf 891789699885613068) (lf 6510223377) (lf 6510223377)) (node (lf 1711434936395595868) (lf 909828290939273254) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456905) (lf 1008908580441292858) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 128649974612008) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 7305658325498614562824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 972891875030270032) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875818004) (lf 1117018059967332363) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356162593) (lf 1026920777310191670) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 936849886958714892) (lf 131407277777063) (lf 131407277777063)) (lf 3244363)) (node (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 1008916274136924232) (lf 14027399367) (lf 14027399367)) (node (lf 16040943791) (lf 7305631313796454940698) (lf 16040943791) (lf 16040943791)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 9060401163) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 126450683002956) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7305676353091263610912) (lf 679987) (lf 679987))) (node (node (lf 9887797112474035109892) (lf 9060401192) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040452263) (lf 1116978477548535836) (lf 16040452263) (lf 16040452263)) (node (lf 14564352149) (lf 12349038686) (lf 14564352149) (lf 14564352149)) (node (lf 3195139) (lf 7969903260431649685546) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 109960223178824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 900822184887795764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752589619408) (lf 1044946173351772168) (lf 140752589619408) (lf 140752589619408)) (lf 3309867)) (node (node (lf 6375612447) (lf 128653330300956) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 8043681238323460374586) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136355080093924) (lf 936849887495585812) (lf 136355080093924) (lf 136355080093924)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 12483387450) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 126458467762266) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124504285802504266) (lf 1026940568519524438) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7986798679) (lf 7674593222366639472676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 123154362794036) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 5100699688) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882121) (lf 6124994647185017716744) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 936853188446388286) (lf 3178765) (lf 3178765))) (node (node (lf 100065692762246) (lf 136348502523980) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548475) (lf 119852807847988) (lf 1548475) (lf 1548475)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 53330676293649) (lf 12482723892) (lf 53330676293649) (lf 53330676293649)) (node (lf 1876163) (lf 8486529196882861523002) (lf 1876163) (lf 1876163)) (node (lf 131407411962027) (lf 6493992586751244533782) (lf 131407411962027) (lf 131407411962027)) (lf 3424613))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (node (lf 12685025445) (lf 1026906483658653724) (lf 12685025445) (lf 12685025445)) (node (lf 14027448519) (lf 8634112174264247173210) (lf 14027448519) (lf 14027448519)) (node (lf 141303956185305) (lf 1044949473765752868) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5435957261) (lf 1053942377691824182) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 1053944574500093992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698561690) (lf 828750301493461000) (lf 14698561690) (lf 14698561690)) (node (lf 3162391) (lf 127557845844056) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 1117012563684425818) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575607) (lf 8043645207327418089526) (lf 12953575607) (lf 12953575607)) (node (lf 56631493189671) (lf 828752500785184780) (lf 56631493189671) (lf 56631493189671)) (lf 3457347)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 9150566950839874437184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941739) (lf 972878684648833046) (lf 1941739) (lf 1941739)) (lf 3342703))) (node (node (node (lf 109960357789828) (lf 900805696709787676) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228259887) (lf 8412553052910864777244) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751240) (lf 101165808181280) (lf 123159329751240) (lf 123159329751240)) (node (lf 17181802684) (lf 127555698212902) (lf 17181802684) (lf 17181802684))) (node (node (lf 14027202705) (lf 1035930178205564986) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 126450683002920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 828759097586614280) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 103914654638235) (lf 1117019159478976523) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421881) (lf 8265123229802647207990) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526599) (lf 7969885229540465754124) (lf 131407143526599) (lf 131407143526599)) (lf 3440973)) (node (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 1117002666804428872) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976913) (lf 7453250302382673575962) (lf 7449976913) (lf 7449976913)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 15638077641) (lf 9150566955237920948296) (lf 15638077641) (lf 15638077641)) (node (lf 202317522141232) (lf 7969885237237047148570) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 352267) (lf 1008892084880637963) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8043681221830785957916) (lf 4228243495) (lf 4228243495)) (node (lf 123159329702032) (lf 101166210785318) (lf 123159329702032) (lf 123159329702032)) (node (lf 140753999085758) (lf 891803991993270310) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 3422724115) (lf 900825487919087680) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 1053962166686400552) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555800657) (lf 891813890416492552) (lf 53332555800657) (lf 53332555800657)) (lf 3162407)) (node (node (lf 103914654638221) (lf 10469408796) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 8486511180285328752694) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 7674521155976508391444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211601))) (node (node (node (lf 1597575) (lf 10470121500) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 15435874380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 1053962166686400588) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 936849888300892192) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 126452897726504) (lf 385041) (lf 385041)) (node (lf 4362477615) (lf 8412697168098940895260) (lf 4362477615) (lf 4362477615)) (node (lf 52232775720983) (lf 5682227753418909384712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 7305766433879904206896) (lf 3449251) (lf 3449251))) (node (node (lf 10537312389) (lf 1035937874518523976) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559963) (lf 981890277923356724) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 127552476397576) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 6375596055) (lf 12885426216) (lf 6375596055) (lf 6375596055)) (node (lf 1630403) (lf 1008908577555447866) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 7969930269934786052116) (lf 1925227) (lf 1925227)) (lf 3244383))) (node (node (node (lf 10000343173) (lf 622599) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 128657893703776) (lf 15772115115) (lf 15772115115)) (node (lf 5436465227) (lf 1035953265466703958) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 7305703376888051138596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 136347495333899) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 100061329932328) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 7969669054559328321544) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 936857586492899398) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 125353654517846) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 125351037157428) (lf 1564735) (lf 1564735)) (node (lf 1603345246266892386) (lf 1044916486805815308) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3244351)) (node (node (lf 123705863954589) (lf 14630469684) (lf 123705863954589) (lf 123705863954589)) (node (lf 125357748928644) (lf 8265042170506912530496) (lf 125357748928644) (lf 125357748928644)) (node (lf 1071986469458493610) (lf 7674593214670058078230) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424615))) (node (node (node (lf 1630343) (lf 15704580202) (lf 1630343) (lf 1630343)) (node (lf 12684927117) (lf 1008892084880834588) (lf 12684927117) (lf 12684927117)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (node (lf 1121531562716496056) (lf 828759099599880230) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5436088337) (lf 900822189384204346) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 981894675969933352) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869901) (lf 1044923083607244808) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 1044946177512521798) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 1053965467167572064) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 9150485880549023481910) (lf 12819325111) (lf 12819325111)) (node (lf 13208400238163494748198) (lf 1044926382410612748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293511)) (node (node (lf 3422871587) (lf 136351656640566) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 9150639008433912496192) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960495) (lf 7969885235038023893014) (lf 7449960495) (lf 7449960495)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 13422395464) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012041) (lf 9150593976835685220424) (lf 15638012041) (lf 15638012041)) (node (lf 974947) (lf 7305649331493499338784) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 100059182333963) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 9150485866255372320796) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 891809491497566256) (lf 5839151123) (lf 5839151123)) (node (lf 2105593) (lf 972868785286086694) (lf 2105593) (lf 2105593))) (node (node (lf 12013707411) (lf 981890277923356683) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1117015860944044072) (lf 16644513974) (lf 16644513974)) (node (lf 12986944728738600517712) (lf 101164197330952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 846764701413228684) (lf 109961632350236) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557105825) (lf 9150620988537844842550) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266164902) (lf 7305631310497920057364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178841))) (node (node (node (lf 1335443) (lf 1105972) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 15033172054) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 1053965465221333068) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 991349) (lf 7969885240535582031904) (lf 991349) (lf 991349))) (node (node (lf 385031) (lf 136348770959400) (lf 385031) (lf 385031)) (node (lf 11215908654132681310224) (lf 8412724189696705167388) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 1044943977012838448) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 123154362794060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 109956934729780) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459523) (lf 5903624713299868942348) (lf 7181459523) (lf 7181459523)) (lf 3473717)) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1026922976333447226) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609034) (lf 6125012669280108625942) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408225))) (node (node (node (lf 1155205) (lf 1138774) (lf 1155205) (lf 1155205)) (node (lf 12685025451) (lf 136354743648356) (lf 12685025451) (lf 12685025451)) (node (lf 5302214727) (lf 8412724223781565628506) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 909828290805055524) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703188) (lf 1053942375476805672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 6125012661583527231496) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 936859785516154954) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 1008926169741606923) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 1117012562409111604) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241507) (lf 6125012663782550487052) (lf 15638241507) (lf 15638241507)) (lf 3375425)) (node (node (lf 123708011454621) (lf 15704342580) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 1026926274868248640) (lf 56630687899719) (lf 56630687899719)) (node (lf 893035) (lf 7305703369191469744150) (lf 893035) (lf 893035)) (lf 3441003))) (node (node (node (lf 9740061023700435124228) (lf 16643981323) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280492531852) (lf 8043600157037493141532) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5436448841) (lf 666609718516678668) (lf 5436448841) (lf 5436448841)) (node (lf 1007725) (lf 1044931881713664038) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 102263910219834) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 119852807847976) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241755165) (lf 7969732104954111623176) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 1044953874094030918) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 1035953265466703883) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 1026920777310109750) (lf 12819292319) (lf 12819292319)) (node (lf 128108608643239) (lf 828759097855049740) (lf 128108608643239) (lf 128108608643239)) (lf 3490121)) (node (node (lf 15235063971) (lf 12482953274) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061658452038) (lf 1026930672914759752) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16040943847) (lf 1044949472826228758) (lf 16040943847) (lf 16040943847)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105931) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 119852807929932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007667) (lf 7305658338692754096160) (lf 1007667) (lf 1007667))) (node (node (lf 81000833945388945089052676) (lf 109960491499560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1026906483658948636) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 114361558278224) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 127555698245674) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 1035933474257109003) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 100061329932340) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345441489) (lf 7969885227341442498568) (lf 141302345441489) (lf 141302345441489)) (lf 3195179)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 8412580091001303466042) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835915977) (lf 7305658332095684329492) (lf 136904835915977) (lf 136904835915977)) (lf 3359067))) (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 16643981398) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132727140427) (lf 1117018059967332428) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121147495) (lf 1044953871543894048) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 105557411659787) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1044916486537379848) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 8781623053369664536624) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 126450682920971) (lf 100615985488019) (lf 100615985488019)) (node (lf 846779546229620890) (lf 1035937872303685684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603)) (lf 3522871)) (node (node (lf 1318945) (lf 15704342568) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8634058113476532584506) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 7305631311597431685142) (lf 131407546245323) (lf 131407546245323)) (lf 3514795))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (node (lf 11476967565) (lf 85767678656540) (lf 11476967565) (lf 11476967565)) (node (lf 7449731143) (lf 8486529214475047567450) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144792) (lf 7969885242734605287460) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1140957193) (lf 1026920779927552054) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 1008908577555300392) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 6051252706886319079432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 127557308973136) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 8412553067204515938358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15906676901) (lf 6125039685380314759180) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 1008911880453079196) (lf 109963377180726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821735768159698950) (lf 8412697187890150195264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 855785094336987158) (lf 893005) (lf 893005)) (lf 3260783))) (node (node (node (lf 79174032212100) (lf 837755296490422283) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 837755297698627612) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 891789700288266252) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 936849888703545382) (lf 2105581) (lf 2105581))) (node (node (lf 14026940553) (lf 1026922976333217803) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 119852807929896) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 7674593206973476683784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 1044953874765119568) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875817996) (lf 1053968763756265483) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 1035927976699150390) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 127555697999884) (lf 135805324288199) (lf 135805324288199)) (lf 3260747)) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 1026930672914841672) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 828753601236353050) (lf 16040911055) (lf 16040911055)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 123154362793995) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 704588) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829174300739) (lf 128649974693964) (lf 58829174300739) (lf 58829174300739)) (node (lf 111830139851395718072385586) (lf 7453250305681208459296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537279629) (lf 5771689995) (lf 10537279629) (lf 10537279629)) (node (lf 16040583343) (lf 981870486714236956) (lf 16040583343) (lf 16040583343)) (node (lf 1728661) (lf 15570763899) (lf 1728661) (lf 1728661)) (node (lf 3227907) (lf 891813893100847152) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 981894675969933319) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 102259682132020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709555343520) (lf 7969930263337716285448) (lf 123709555343520) (lf 123709555343520)) (lf 3178801)) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8265042167208377647162) (lf 1597507) (lf 1597507)) (node (lf 128108541542600) (lf 127555698065428) (lf 128108541542600) (lf 128108541542600)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 128657491050586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 1035947767908483158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798647) (lf 7969741127546529169444) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 125351036878859) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 119852807651368) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 6493929528659879837704) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 972881985465417790) (lf 3195149) (lf 3195149))) (node (node (lf 100066162565254) (lf 136347495530507) (lf 100066162565254) (lf 100066162565254)) (node (lf 12685107357) (lf 123151745384500) (lf 12685107357) (lf 12685107357)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (lf 3473723)) (node (node (lf 10625612834976808796176) (lf 12885426228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1876169) (lf 8634103149472806371386) (lf 1876169) (lf 1876169)) (node (lf 131407411765419) (lf 1044925283570057238) (lf 131407411765419) (lf 131407411765419)) (lf 3457381))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (node (lf 11879620749) (lf 1053928081825529884) (lf 11879620749) (lf 11879620749)) (node (lf 16040730831) (lf 9150621008329054142554) (lf 16040730831) (lf 16040730831)) (node (lf 136904835801273) (lf 972867685774458916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 900825483422728232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698496154) (lf 7305631303900850290696) (lf 14698496154) (lf 14698496154)) (node (lf 3211543) (lf 15570763870) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 1026943867054456839) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 900819986133090358) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 1044925282898968588) (lf 61029808136231) (lf 61029808136231)) (lf 3162439)) (node (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 8412724209487914467392) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941733) (lf 101165136855062) (lf 1941733) (lf 1941733)) (lf 3375473))) (node (node (node (lf 109960827576454) (lf 85767007469579) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 8043645193033766928412) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 936836691678330912) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249001711) (lf 1071957877524906022) (lf 17249001711) (lf 17249001711))) (node (node (lf 7674638256168252833928) (lf 1053944574500093963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925142) (lf 136347495612456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690051153) (lf 7305703361494888349704) (lf 53332690051153) (lf 53332690051153)) (lf 3211553)) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421873) (lf 8412697182392592056374) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526567) (lf 1044943974596919308) (lf 131407143526567) (lf 131407143526567)) (lf 3457357)) (node (node (lf 55528894308389) (lf 12885524544) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035271) (lf 8265123239698251857992) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449747505) (lf 891813891624452122) (lf 7449747505) (lf 7449747505)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p32500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4136139904b81de0ad2824c1ff1e253fa60d680d28e2f1c5c11f40b589ee02d47f487a88d9b1b3405a504781fa117406946a58d4a0262809c0d3005204ea370c29305691b663ec86d88d97016405a80590d961fcc3709013025d41161ba81bea08703c40c95041895a12ac78a503f8ebe1ac2351c05901121a8c80f503d8fd21d6c3ac837aa0771bac3b0503980ca0ffc2bd83e0a06f0e8480a4fad9f5a02d27c5c2811f1540d62778f14a06703f481750318ec21dce4028772a05f023c14680d28863024421846c780b202d436388030d6201cc0038f8c9f5f02d47d78130886b024421a502d80ca0a3c069502983420214814502b85b21c3a814c10905b23f4a813c0390131409605f82b4a0471ad438c501f888e01641d0901ea043016480fc3e907a5406e80d80b4a03b1a9404a501b8d961ad403950198a321212368c6d10169405e02c8130a02b16ac212501385aa0892350c0590d41404636380b49f1b3e3410b5009a01202d23f6c80b0fda187a807c059046200f403747238d6a1c8a806c0df046609ec387500b832a02ec06683551f330dcc15a470f80b23eec3d5870f042a00440038f989f77016435c86e51f753eb67d6821aa0131b343a4c7d90e913e7e00b80b51f3e1a7238ec7ab0e3904f6031813ca00f018c08581ad02751da63a687688d4b1a9405a46c98d9202d2802cff106f5400e7ea81bea003016406b809500e23ffe35a86c084770c6411d44d789ca122c27884d68fcb01943f24ff5819a3fd27fec08704753fee11b87110ff91cee405873a9ff3016406f8199037e04bc7d887009fef1f6438d4ff581760ad23c5c0f905691b163c5874d0d890f6e033845d074e0f6a361c71d0f561b0a7f9c28f05693fc639c87529fdf0a3c1124fed8ca63fae33a87f710162022388c7e70e213fa63ec86cc9fcf018c085813c8fcb0a3c3f24fe5890e14423ccc80b0f313f8e2c985588ff30aac1bb47398ff61fe2367c6cf01691c7e31982bb059d1c5638a871f055d1abe35787389fc30aec1664fdf88be034a7e8c63305763f427eec23d0e2f02d47cf87169fb7200c38a4fd983ca157c10e4fd78fe61c2a7eac7010d6b1fcc35a4fc980ba08cc7e44fd380b602d47d781349fa30b347b7831e9f9f205439c4fcd81f614640ec4fcb8c660b347bd86529f9300ec03746bf900a1afa78ac61f0cea3c543f54f918c3e3e443dc4fbf810e01740f28fbf047a3f1e3848fc5900a1c5a7d6cfad0e153ea60e7839c8e0f01747df46a58d8e200c35e46a38ed202d435286d08d371c1c387869b0d461ac43b38fa88ec71b2c05a46a1816a1b1c365869b0d421ac43b18fa99f5201ca7e1c7f30ec53f0638787ab0ecd3efe0f282169f7b0e8425783d69f7701bc002812e9f7301247964721812a0abc35f88050e4101de02380769f6f02447dac45b01a53ece7d780b49f573eac05a4fb18fe61b827d7c6e11f5b1fcc3654fab8d9a3d2c09747278d461c9a7d4c00907a51b7640186dc9f4f016c01e80df1f1301bc05a8f890d613e963ec86ee9f2b3e543834fa3833e04ba7d0c8030e0d1bae40286ea8ebf200c3af4f9f900a1b227cec6fd03813e6e07281bf016a3e2437e4163811a058a371c6e30fb21c327ccc12f00de3e5e36e8f9590061ac27c9c8050da93e4640a87ea9f1f1a8c38747cd90161f327c6c70f016a1a8c3674165811a05927c5c1e50429059608981649f13200c3634f8780ca0a6c3f2c1e9044901f6030807c8d531aa43f24f8580ce0e9c1ef4f2180963c82403c8070ce91cde04681648d5b1ab439b4f6f9ede1ce27c1c1f303ea18b27c0c4c91eff165c3304f7d8c6e19427b3cf670e713dee3fb872b90161caa353c7f90d4e1d4c1bb4f7985420dda7bbc49109453dd63238697060e1992355c7b50d561d5c1bc474f9e7e00d2357c6af0e9d3dce1bc82df1ee31d3c399c8150e653dbe40a87289e830b3c396c6751e821cb27b6c2b904220b723f7c7ef0c3d3dae32186869ed304643164797902a1e5a7b3c8150fe91e3640a878c9ecb1fec3964543805e00c42a14f63898e1a543304f618ca2143c243c7f90ff61ec223ec47d017e121a7afc68f0cc53d761ad83329eb7018407a80769e470ebc7914f59825200bc104471f90061c7a7abc33d066d1d1640187449eab1a4c7a9c3410cf93d4605f80cf03a93d3e03383da80f3018407980789e9b1d947a5c7d90dc53d261ee85778ada15dc3164f47818a032c01a4f458baa18c42a68f438cea1ef47a0c7fb10193cfe0f681ef0c593cf6033846107b53cee03386610c8a0f8a79cc0f3035a074a79bc6450ccd3cd607981ad03a93cce0798f3180c201da797c0f30f470184206807883b7200c3d141d783b602ec0eb4f2d80c2104c03d4f2b8c861992794c061081e01ea793c0f907220ad2792c6430c92166a791c09108c210b228dc51b0cf93c7e04883a91e3d3c8603080f7081201e278fc45b08593c7633a83771012202c3a84f1b868a19f278cc3430cf93c5e26a86750f2e3c5640a88069e2718bc32985491e231fdc3ddc80b0f753c3e33584e7083a1362786c47908f6034a785c11b02c11956317863b0ca93c26249849500693c1e33682bf06920c72782c1f1052a08b2781c4e50cd613c424584d49e0312e423683ee9dff175c275843c9dfb084411b46518c5e19421f7c3cf07dd) (ReplayFast.packedGroup 6 0xf4c81f80729e9b016c257880f1e9a04d2872c03f00b6036487188050dba1af2871c17101290d4e13e837506a5438629c85c2a1bf09f41ba86cf0e960d4a86ed03f00e1436e02280a2a1b30a4c22f85faa1af06c4089815ea1ab025437f81c0a1a703d4794c04b1e51405e0d282d9025d048e11990170502079401d8fc902061ac43598fa11fb63e4c7c5823f05b21f7409150d18aaa0f1c867c40b0945433608681ab02f2057a846c5db2119432e0af81630236136a82fc049082a01ea2c0c54120bd15f62be85810c59432624884e0871f09941c750c78c961a121d9c4cb06250ec61d983b10c591c5e043828306321c5a7cacf95042d431628c847ca1870b640818f8b0dc604ba1cac291070642da0c3c187071f0e541c7867c830f061c28d82b501a2120a860c45d07b942fe79981ad003a04ea85ec1ad027542ee27e8484a173077c8078f95042942de07e82b4a16b03e484b50b387f20f72858c6b1215f112c3b850ad80c606d406950ab8aaa1692854c38b0cf9429e16a813ea14b06d4148838305d20dc2851c4e50eb93fa60318fe8a14303340e9509f81fa120284ec2910f15426e07c8480a133133c0a65097870e0ad284ac2650cf9424e1c182910569424629c85c8a11f17741395063836a018c83146ff8d7e1bfa1d2c3a50c3d423629985c8a1173f540e046c38072035c361508985760c72843cfe11ede0c72842c40d00f9420e16a83709e5b03dc7965081878e00cc104507f88ba3d3a83ec50d038141ee1fc8f4ea0f315cc1f1507788ba11fa83ac0ed090141ce2aa865f0b49099e13482670cf941c61d38f4ea0df00cc1e3506d895e04d27cec7711f3940a681481c0a09f413c1b8506b83ca3e847ed8215047e0b54834c31506e1405e0708279202d417601d86d4a09f0a7c34250478a360762137c5dd04d909ae137867b04d540de0df9029a01a1c02813c1b5027d40861d383c6a02f078401e823d204601ba80ac5dd04e11b0e04a86c304791c5604381e10e294046360900d8dae04821d6c6750eb20de21d5c3ad075618b2800c1a30ee13f660378f971f453cae3478f2a9fa303cc0238f309f8320243da850e8e4309ec11780db00821c827dfc78110113ef6085813a860701340c1905c85f70bec31283029f5b3f041e946cb80ca1b2a38ac2790e291c8604187208d4b020c3524f8d80ba3e327d3c05d1f593d260338f488d47113c351469b80be1a6a7acc1991f4d08ee043823a9dff022480a4815811240da409c2872051204602f8fd8901f11447de480d81064002405c0511eb120160cc904e9007019c82347fb8332405a3f9c19920191fc622490208fdf020c81347e785023efa3eec66d1fa101ce02c807280df0164037407180b201c203ac05900e916ce33485b28b6b19a42da45b18cd216c22d7c6690b5d135633584d48a9718c42a54149810a052210ac05d042902660418098813b020c04e423d810e08f20a5c08502950536042814c87a7017c1e9409581060252211c08908450f4602f83d087af017c1eb43d580be0f5210cc05d0431087602e821c842f017410b421b80ba086a09ac05b026904c602d81308267016c099412f80b604ba210c0890841025e04180968137020c04d47db88e23bfa168c63305a10b3e31982ce85a718cc16942cd8c660b3211fc087047d109604484248ca718bc329431d8cda0c7226cc66b09b10c8e3368322864319b4190431f8cda0c7a32bc62f0cad1536318854c8a8f18c42a345498c62152203bc06300ed1f663fd87ee8f8f1fec3e3476b8ff61daa3dec7fb0f791ede40587f08ef7202c3bd46f790161bda00bc7f3002d1e463f987908daf1fcc36b4771900640423adc8030ee11d663ad87588e871d6c3a147318eb61cc2389c75b0e251bee3ad86fa8f6b1edc3da479f8f6e1e7a3c0c7b70f011dbe3db876e8df31edc37c43a58fce0e923e8c7e70fa11f263f387c88eff1f9c3bf476d8fce1db23dfc7e70f7d1a7e40a869e8f9720543e547c5902a1f123a6c74d0fb91eb63a687ac8f2b1d343ca47ab8f561f6a3d4c7d90f511e4e3ec87928e071f64381469d900a1a72382c8050e0919d640986749013204433a47f1901219d23f5c80f0ce91d7640686748c3f1fc430f469f8fd6187a1d2c75d0749005e34f80168d3b1a7400b500381be016480150678632068414183529f1701747c54fa38212016c7d15061832e418281cc45d20713fbe0328fee9fc318cc7f044d78cd6135a7c0c6451f0110b6048842c844b0194112442f812210ba219c091086508b6032822c84530194114422780ca089a115c0650455092e047824a87bb019c1ee414180c6050203fc06100fd04ee031813a80f7018403d4f0b811a3c2a0b0c08d02c1057e046815e87bf019c1ef43e180ce0f8279ec3af1e793ee607b8fb89e5f012c7974f0580ca3c12832c6910cf9418e14f8fde8e2b1c5411e46d58d66201436a8120a007400c0375061810a04140b48148a0bf14fc01a4fc981c23f2282ec0ed0147022c051505b835a04fe031813e8273018c0d68138a0b309f40728375055d415e02280eb1e6141562aa83c68ddf02143775009a0120d5a1f1c06707c5414e7d887468ddf0534377823e9fef0cf419a46ef9fee1bba828c0fb09011d2e3d5874a8e171c2c3f987468ef31d343bc46e990061ba2827c103025d)) (q (ReplayFast.packedGroup 6 0xb3c8bec731100219428bbc5cd0cf945c62f086869e770d044bb4df98116023c138826b0bbe45a26dac5491b5f1efc3974dad85720b3a6c2c08b011a064241ac3430116023441a4cd385723f2a46dc63b0c6e236a396c72d1fc1333e3fb872b1fc132e631d88638c5e3fb23eec7dd061d20d60e7818e8fbb1a5c3ee83430cfa006c015917d0bbe0822413c52b0a91135620e84d48fbb030c015822522ee36144138835219200a400d8129016e3cc40608831107a20ac42a8145109e218c6678cd30fba131c0ea917090c720ac05b801b1e6200ac0468daf1972084411888631b5a36d42c9820899a702dc00d8f310d2e0314016808d199e1f746fd917109520e146fc83e31e7615cc7b547dd85b208c43ee4ccf811602346678ca705b205c466983851999361641390c90052006c09480c3005608948bb8835107a0afc046883110aa0b3c0a287291b0a36247e782d9063d4326048808d219145fe045808d031d45f61a1808b011e02341358391031d45ee2ef8f54a2f3122c7875177818200a40a05175807201ba8b9c6930d1115ae2b5862ca2e3022c0468df31b1205c46a7516f8fd61aa4300516d8fd61efc2a3516b84e2030c05b82b4a2d3006c0158208a2cf19b43db51658c7645928b0c73122c1459616f86510d5b1ab4400516385763d027ffc03900e23ffc3f751619002194a8afc29503e2089a8aecf97025d456e147915683f3183c30c84b283ef07dc0fc862ca2b3021c13c86cea2af07a41135031889e0e841eb9031084942ce1d390b2a2ab04247d75153811211443b851518a0213e28a7c1b3229b0cb40af514b81f245260d780d2a28f11941f0514588ba12028a1c1af05220e1c1b851418baa443289fcf110ca544f687d85b0a277180c89cc6a90ff944de294852d1715437686e83d0a26b10b42e5513386121992898c0fb01da3502897c0390876025a896c4d3084105260cf8109029144ae7ff8094a2531ed4404512785360892892c103021234b2891c1190e6d3ebe02d8faea047408c7fe512183ca3ff288fc0550aaa082288ec0550069446e3488684a2331934316511784f2078411e51158362044c0a04fb383323ecc099511383660cb414b837086b30d641608330a2230f3c776510d8a521522885c7c50f7143f634b867ca1ef04340af46f78dee1eba4bec4c71eed25de2ef867c92cb1ef43e749558fd61aa430449498ba243c249bc6990a39245e39e8f650e3d23ee1238f5691b314cc2e14783839e0e6239fc7af0a1d16d60ac84dc86430c8434889650112020c2da873f0efe43dc49b843f88e2175c21f46fb922e0b3a29ac5370a6a00d20bbc4ed02ed16d62da895506421a3c4be869112ca1e0c3fb86fb097625223c1c3210d222594042879909ae252237dc5b512aa1bec190869112ca1394335868f12fa18bc33c865511b2192c3c1862d21fa23ec1b3868d066217842de89770b9e441444450fd810a021c19189178c2619423c1c085010e0adc160910a8df70c84348896509ca19ac347897d0c5e0214044848909b21e7c40485d7126d16d624890f706421a3c4be862f0d22259434989170112020c26e893708e2175c21f87830efe1bec3f581770cda16d287bc3210d2243f44b24c738922136a4b7c1591253124426e48c18c46136a190c3210f421d0c3ce87d1125225dc2e790f112de177c460492986421e843a185dd118319f40428087067a43da444c089010e173c2d9460b9fe20de20e6c1cd038e034a2dac8fb02b22222190c085010e23043058955126e13bc444849109ba056447d8321118216d43058955126e124426d84ef11121cf439c8345125219f42db8684925318d4321865312f9182e27389368b6b25dc49b8673010a021c27384ef12aa222424884db09ba056447d85b506430c841918347057e1a2432588d88b6b182c4b28089010e1cf439f87390fa216cc2da90f10bc2183c4b78685221a190c25b865112f9230646089550c16259463986350c8625f432987f70ef624dc2eb8928a21b1474290845b01f60efc24051058fa21faa494c089010610fc233846f0a3a13144944c738922137426d80850106021c3448685068e06cc14f84630bf616ec2db85bf126e18b433e85d70656046447d815f0cda0c840c0874318e619d2460c0850112136424589488c17444447d910d11124414339860b010a021c7aa88c1122e0aec0bb83231f9e1bd2888c60b2211443e12385c4a21b182c78d51058c1644142768f1b1111442e19188faa20b182c88288fb22130cf433e5105a20a19b404280871182201c15d8fcf0645441e19d867ca20b18cc4605103848e0cc2880cfbf21e943fe3bf879ca1ef23ec46087d385760c8a305d0fd0b9a1f4c305893721eb022404190f48c17173404480870efe43dc4b785db12ee19a42da860b0fd543de2e690f10bba25da878c089010e43c23e9d0fd0b9a022404187d30f0243da87ec4eb126d43ee39c87cea1f33fac32850f7926e43d6238843e82ef021404181bb02ed43ce26b879b0e721942878c52b0b6943be23185faa1db01743b38fc31f1e1d8c0068216a1d702242298770a1d3022c07680d29c070e9c1fb8f4e8c3f15943e4861e8dff06fc37f80949bc7013c0514db380a208226d8cdb1033e378a6d8cdb31b62069c7014db3834a06840d48db29bc7068c0d08de2a1cf) (ReplayFast.packedGroup 6 0x32405c806500c200640128cf91e56190c34786611162210c2cc82b51a06082467788cf845e20a2458c8291eea01940308cf900c6331c00c8025119e0824677822f1a060e0c68982d9116207fc46a493386fe242e2398856882f0dfc20b8899914611c444c441792163dd41bf846700ce018449986451bda105c8e68eea92673dd434b86611bda397c775490b86fe119c06380b900ce01940308019004a07646f6882f082e24cc0ff85990412242c705850d10ad24ce233806700c2105c2cc896108e224ca485c1ff0172032415a890b190a215c2838f449217019c0318061046632ec4858ceaa3cf0aac1bd51e5895236ea485c4a91215478e033806500c233d48f0ce3b046a39a2735c06700ca01841f383ed19e938f6032806119ee38f411a8e6aa3bf07fc8ed48cf8b26166446751dd845e08c468151dba282475e6d782cca3ab1a3c3304efb905e20a40328019004a082442e81ff1c7d3bae033806500c600640128ded0b3208244268829105e21740ff8dbb095238ea72fc597239937b642b8843097221326e5c2311c910dfe1bf80650032009442691d71b963a3c41482311df6397c10485991239372e1bf884d00c63bac6f691d523ae018c0328dcb019220a411990b71ba9475603280631dd6372c1bf884d23ae475434b8307239a191433085971239476646989630422228a8e6c829239a20ca775c84d23aa019c03284a91d0e3bac34b830710ae20a441984b90422210c7c088609dd7019c42684a91dd60dfc8eb882900ca019c74380c9046642dc75651d780ce018c0308d23199212a468c490b8556242a8eac37f1e5524760318067019602e42428ef51bda3bac1f584a9123904d610e86e30269474e1b991d09a0b08bc6824e4582b206321bfc37f0cbe132472251cd84222182722c68f019602e4414848500ca39148e98e8d04663acc12e91cca3a7018469051d1819202e415a51cf86b60cec1cd51c9905e3f8441c51bb80ca018c1b382c10609391603280611a423a341188e5c86ff1a3c321806500c23d7c7228411239239dc68591bb105208cc1188ea11ca20dfc8e6c2610cf90dfe0328e7700c6376c1bf8ebd05b220ca8e5c86110860f3c4264e45819602e40328061090a39dc68591c9105208cc1188ea11ca209847aa4927846608c472248cf919e084449351c980c2342c0328e77019202e415a8ea1238f08cc41451c580ce01948e1c5310b19393603380611a0e08c472651c180ce018468382331d3d46fe00c8025041146f606580b9090946ee032806306ba0bea8dcc41500fd46de35b876507d20f44004807086a7066c1a951b584f63e3234dc69b042d3dce0cf81a11ee546ce313862b03f546c619e8332a35f06c409d51ad83be46ae14482169dfb011477e5085809642128d4cf4707b9469e23283dca34b14e42e551a38af6455a8d0c0cf017e07628cfc5f10a72161a8cec3a90859466e3258686a33309fc06d8762a32f3e0c1125195867e19f28c9c4d3029946460cf81090269463602d81a70d9d42461c2838d06610ede1db862ca02702e405b83a900a600d27dfc28104393cee0bf90f69dfb03ac03d4e4f8c16195a721c345031e064c08687369abb118c2dd83b7085d30ce0e6852293071fac3e885ae92ff1f443ce435986760d624bcc063202525c603282270056034a482c7f70f76151a47ec52b0a5a30ca47cc6490d0923d62ec854691e31a647a948e3808e01f246ec6470b3e198246dc52b0a8d235e32588c386ba45ca168c8c30f7e1524307861b0ca63dec16848c38e5e1ff416888b38c26194a3e0c25521191e063c087c0915f13ac7df87da8787178c29685ae87770eec1e180348e23024404790908c0b1f7430288a50d2e190c38848a58d2e3cea396c6330e591c4645a86650992167a302c0c30c0a0d043ee80c50122022c04788a50b3a42342ef85fb04e209cc15081fd0e2122367328e750b5639fa388c0c300560894388897f11c622bc4c182110bc639fa388c8db0ca61fdc3fe872b0e223f8445988c31dfa2232452c3410fba0244045808f11ea235c46e908d0bba1724452827104e6171c29385d5054207f42f0860311de152246ec8a9018a030c45685fb0bc63b8246bc8db06821f7406280c30122023c46b8e971da2194c3fb87bb11ba17ec4bc85ab1dc12376048808b011e42342ee85c912e209cc29385d503fa152246bc0c3005608941a087dd018a024404788f111ba17ec84688f90baa235a46ec0c30056089447888dd1dc123e646e80910116023c84685dd11ae09c413982a103fa180c8a088ef8f7a1f8a46ec091011e17842f188ef11b923d6061802b044a1f744bf88e3115e23c61088e7c91df17742e348cb8c8a22d634b86628c0b0d043ee80910116023c45a88cb04d609cc15085cd0bba177c44988eb120223e429581ff0a92393c6ae8e430f7610ec2d587e10c09232e46588f10122023c8c888f9211a240433485cf11de32e448248ef8fba464447c80c5016e00b434b918d11ea23bc8c985990b26239c2428f4f11fa11cc1e78ec6a327190c3315191803600ac2a2820891e3464447a883510f213a44784f959f2a01ca8c8c4e511e34324478518f8f1a12d28c6c7dd0d32190c2638664a31711bc3005189805608928c3c2cb0c593fb6317866d1fd946168b0871ea3071fdc395871ea303))) (q (q (ReplayFast.packedGroup 6 0x35ec702819902be0c5416b825f04a2395474c900f03be0a0481142d78046031c0af831500c6019c6f280651d063aa468d8fc9046640ac3588ee31fb6453c8908e98824706140b8816700ce02e403180190246028c6a6412382ce06140b880670172019400c81230146358a091c199030a040c0b3802307e222141f6816902e2037c01d806707ca015c6618c7718ea35cc6bf8d7d0cbe344c6b88d1b1f9208cc3f9902b0d621acc16d82d71af21b748a787fb1ad6021c091890b0ee2123420f852f0749346e033802304f60a1c1408ea7229e3a52442c16700ce02e400c888490e736a433c852310e522160518d5290e736a41f881850076047c6f68885012605c468d818b1b2211cc03280671d0621cc7a2823304ba3aa2442cda91bda061408f80671ef6062c6a98d7b08e622127bdcded0cf20fc40c282671e8a11cc45182631a313d1606f803b0192031c033806500c63a0c6f28e051caa06640b48231200621cc7ec8373067e0b5416c83711dc537b60638023068a483a6c8c19901be435268dc18500ce018c6f28d4d08e605c41a288849a33346c03391e31a2f08c47234cc38172006405143f187e22132485c08703ca1a721f8c06100ce018c66183f11a2e129c68c43f1896e242c26383f09a2b11bc42443f190da18e41f8476f8c46128a1f8c6510ede0fc2485c06100ce0f948de890b1a2933169028cc49b0f0b643f94cb1a11601ba657c519237932b60db892d8d22148a390c7fd0cad061639083e50942061465780cb0172018c49683e9090222746c3492d8e4201842508caf030a018c65684af125a0f9406580b900c212042378cb09a431d641bb4d13a3f6341e8e88393872642a2657ccaf1b21340e0ef8214996b05ec0514caf89421c8244ec4af1099207e37387ad09f1207631c86508e430614032806300c2009465a8da91a0e32bc390881f08aa348444e8d031a3e331c67c80e904f612bc40e91f5231a33bc7c781df045e085416c8d131bda3ba6348851c9bdb031c05c91d52415227640f84a51099207e033806100c6345c6598cc28e43019c0318ded1b4a1c841f68de51d52129c44e472180ce24746d28063004a3ba47558de701c6112c119827b034e47d46cb803d1e8a1c847178505103e3d627a2c0c70172019c02b851d0a3e1a640e98167030635f4041901c9bdb019403183eb07d23a2c6f58ded1d613b963298f7b059d37b622a8057034e12bc40e8da781c208cc13d87711f5e1ac4002806e913b08cc44e4da3894e22726d0c6990cfa0e342904cb3894e2132657c067195e32cc6d183ed1b4132ce1f583e91b4d32be0338061196632ba65ac3e5196a4814683c0671a0e37b41f583e91da537b676483ed1d8d34860308ee521360f9c6904cb5830a32d41c991d0996b0f9465a85211bda4742772c3eb1e8937b61f291bd0706481c7728ded2417018c0308ce31a3e331c28291e9895e2502772c45500ca018c02b83e907d638cc7458deb1dca037c257881d23d1481e1f291bd00ce37b44858ee8a13701846924f4587d23bda65ac0cb018e02e41c881d92136147242bc1e51f19061665a8857240e0614908920b1e89484e6d7854c9e8b1a446d483eb07d20f9401380191e8a3bda908ccb510ae481c0c286911b52019c48e83e524211c1e1408706a17308c485c4d1b854208cc8f14185a40e215c65a83e500ce01846d481852426346a0c2c06107ca009c00c92151a4a1a440c2521580c20f941f38d2124271a44908c0270032061629281851e8b3d1433e4185804600640c281289a0f019c0308d071a1a0f9c685520f867a057a1c5c38b216d46d611791b4a41b45846d6520b804600641a28128a41305641608332a377192c8dd41f983f2158a903c4a1196945f68be871ea3d7389c1f48e249ddf08c47284721818e02e403381d503b2059c0c183730e4235f2735c613059d395e16c8ee29b4b019c0328e851cd63a0a6cbce5707da395248eceed07da3bba42bc91d10ad32d665a8d9180ce01846578da500ca365c1f2802700320f1c2aa91eb1b2136a61f29204996b0f9465a83e91b52481606580b9090132d60308cb4a407194434f87f4a40312a44264cb399660f9c658494b8eca3f0c7a58763001604c248ec4fd06fe252c1bf8473123a0f9406580b900c212142668d1ea3ff14ac2e885489a0b14c42ac4cfb9a0a33ea8fec65707e61dbe3b787fea3f7177c2d2491d923a0f941bf84cc923b11cc1f2891ca3f314a42a351f7850e40aa8fac5551b65163e39582d28b17163c310858aa37f0fac7664df58aaa46fa6a9cd531bea05bc6ad4d5382e205a46a951f38cae47c629585d1120947be36e812ea3db20643b851eb846220a28f4c2d9050e3eca4a5c4bf0972252a8eac38503b1460e1d08420a2ab067c8aa50e78fee3d7e39582cc999b07fc7f04ca9a306195a653cca7195205bc6664ca782e205a46534f458aa60f1a775d011012d3916414885d23be21826e5c015000e439a665c06300c2332a642c6431ebd24ce19f8e44882f1324421437f882e0dfc264890b108522d63238307116922664bb8208882f226434b841711ab190c33044179266210c44c8f75082e16642cb91cd1df5226644c88b186123caa44cc8b11266105c1bf86471132475406480b900320094421883f0b320ad41048efb0556372a458c933082e) (ReplayFast.packedGroup 6 0x21a604280870fa516ce46285dd0b6621a2707c4710a1d3816319866d0fd537d631283309bdb177c2ee89729bd3131428e4de58e72194a6e8c1cf0a4516ce2e686770112021c6e885b30786178447c83209bb307a41124dd18b9a19a431991049b9707fc2a448c59b9617744624dcb9b961f3c3de85cd0bbe236c45f4dcb8b9a43c42ef88be9b8f0d748cd4da9851e08aa6d2c02f003a08226d1c2e50451365e0f482289b2317542a34d7f8a66176c2ac4d7d8c1244e432b4d7b81c21a6a6bcc463053216fc2fd469b9b961a6a6b9c1e51f7d35c634886889ad7173c2eb85d51869358e07a82b49ab7093419b4cc5807233126a6c8ef0c05346e0ef82870429346607590da9a2f037422686a49a2b18b41d58d138a7a00d2683c573234d332e2aa85a504aa096432e867c998b035c895806e998747841198d16998315d41154cb3a18e0dc263bc1e9045931d6123826c923b18843138f8312170a3c11347058e0a1c22467c6370a52241432944b185723c52091c5d91e25041e2af91aa804f048c013810707ca12c41f5806307d248146f544b180c601841f28cc707ce33120c2c6b30e0a080a091cda9004e048c0318061199606146fa8cba830b018c013806102460f940c28ccb0cbe344c65f8065119e32f2091c107004e018c0c283e91bde197c013810700c60fa46f783e5030a048c6898dd08247009c031810707d201948e38dc6804f048c25b81851a2a009c32f886d23fa048c0c280270cbe21b468a84b7020e213425886510ffa1aa441483e50cbe16941f28555109248142eb8609054208cc71e489d89ba10d2442c5d50c01009e08383e5004e00641e391cb0c924712411c1df2369207e3538656903744a428a46ff890a123628b867c88d33ff438e9158879b0b54889438f82e2036437f4123879a041c1c783e907d636a40c286910a4a11a40918eb088d301948e38e8a87e312bc40f82fa879b0f9406580b9090a041c1c783e907d621342578ef4871f0e3c900810687971a44292438f871e041a1d2c37b0a2a1ed43ab438f80c2227469142138c4618ac182418580c2018c0c28cc1020e21342578d0e830b061406f80e101ae041c1f483e504263a846b784691c41084e1f280cb01721204033810707d2061406b8d7501be47ac06480b9071e0ad20c2c10707d201940c28da91cee3b5c8078df51ca1061635886dd020e0fa40c280630426376c08182fb1da9084e109810707d60f9406580b900c60e9480c8ddc874b0f9408383eb019602e480c8107113a3b6a109cda9030a018c40b86b10dba1acc08383e90076019402b8e271bb639dc4028199020604c41e583cd04261a7217dc1a705b712bc098421384261dc2083c3f105b6019c1f28185020e018c6ec848d195e3b1c07180651ce6015c76581a708960bec74f83a504f63f248f686b085f70b6c1f8818500c6019c6ec810307ca041c2468caf1d8e038c76581a708960bec06480b9212d0bee03180671bb20194739805705f63aec14382d910363eaa297cff10cad1236031806705b637647648cb31d950b6e08383f107ca019c03180270032048c16d848d1d56373c75783c70aaa3ab468c8da2891b0b6c0c283f1091a038408f806700ca015c411891d10e63a24773827b1f921ac42978ef090e73ddc78f482380760f9403392051b4a08cc7e486b30e0a37d46cb81df004e00641018545078d14be0d39152891b019c1f280631bce0fb49028de488d3032c83a42db87e20614083812307ca019c65782db1bea346432f803b00c61234071806f0d621b7423491c71b9e040c80b8ea70a5e0b5475687f3834e04ba234c3e500ce32bc16d8df50cbe048c01d806500c63714734810300c6019c0328dc501c6205c02b8d1900de1ac436e87f31d0209f40d2877108d221223f9c06300ce01946e2852f05aa04bc0d38e868a5f0e14186448d87e2041c1f28067195e048c0328e83238e3aa216dc12305b6205c033806500ae3a247768eaf1de209ec0718fc9034e42c216dc06700c637a216bc5df078d048e1c891d0820f0fc40c28067020e38940918e2305ae099468342d780ce00ec6ad80d705ae0b6c20fc6c101290b6e16b806700c636dc081803b20190b5e0338d5b01ae018c6db80651c2e031c01181671aa6057c18a82db1c560694143902b0462383c12682d685b7008c063815f062a019c8a782d79c3a01940338e1703ca0a0406b83e5004e00647fe87190d6a403c70790551c61048e1f8810700ce01948e38e16820f06141f8803b00ce01940318da902460b6c16b80b10332066c6ec8dc51bca373c1f68fc90466379c6f486b10d66197c7d08f9302420044083821522ca21b216bc3f1030a019c0328063083e3a0c6f28ea905ae3f2220fc3f1030a037c01d806700ca018c23981c10e021ad436b848d1f92107c6e2448d80ce018c6e7841f820604821d2c06700ca470473942db824621cc1f880df030a00ec033811f00ca018c1d2841f08e60b6c7398dd9033232c40c9825f1c990b6e1f2818507e2048c20f83ed05b6040c8e9848c85b7019c0318de705b637a2246c0df0076066481b441f824636a41f8818500ce01940318ec71d06379408191d106e60e0c72b8ff8874b048c41142db8cbe344a16bc10320b9048e6d483f1030a037c063806700ca018c011816702e205a40918e831bca)) (q (ReplayFast.packedGroup 6 0x491633484e724b9344e92285488a7714ec68947218e4215228c7d18f0fe943ce25d90f2a5ab1b1423b47218f7e1c82413c8270cad11a613c8468a40718ec9014f118c6244a2413cf11104d4b4e3c687f4887b43fc21e52d18d9a1ea427a4d4d8ba20aac6a68826a5431f0c3dd87590fc20ddc9508602a59f2bc42738b00a59b0c2464252cb8f7a45023ecc2b90c821f62964c14303194b1e238881aa58b07fc9624f438cd23d0a962d2071b5e209a8ebd1d7104d4b0e3ae8f650f7a0b3430d8548a07b40f430452ada55a0dda960c8ef0c114afe335866918b14af60798192a57714b431f85e3257308442b24db59b6a0b3295bc3b107c546ae31891aaa56b11bc21e52b3853a465a944c63925114ac62cc88d4a55f11cc6be52ad8d521d52879c63921e54aae14c92a6a5530aac6be52a78d261a2a952c11702794a8e3248686a54317841a38e22a53f44e4304529d8cd619a4613529b868e44aa94cc04f0321186620e8f0f0c3216bc94bc5e124214a5620e83c28fbf1f143ef52938ffa1f242b252918bc21a12947c2b91e814a360a191e0a23314c488c513da27a194a945c2b90c760b72944c52d0bc6158a943c02710854a1693783308e7f139426b84f10e7d10c690d8430a50714b42f185b0962f18ec31c8b16a503272425d89c4a12342440c9527f867e499c199927d835e063293dc62f1eb949e61998335011e49ba93bc08d011e0cd293ac4bb097e2842939c0b7018207648bf5271942a12f4517526f858e0b2401a4e0f89d6383a936c4eb1e812d6e328863b0c722d6a7a0c6331e8147868f0925ea4d70d6c1cc526989d613945105267831a064407681d8a4cb19ac3348c60a153195c39c90a90c2e1d72931c4eb09ca2daa5b9c6390c762dca930c2b90c763b9292fc69306b61a2292ec8070f2e3c3a92dc47109d63f0292cc4f10e7e3c0a333c5930ccd495e311849b0cc149562c6858924a711947a7525185820d9c199524f8472493616083670661492e3db875106f5345601a82c71a29492627684eb153510ce1d48432a437118c908c68f24213dee19d8f7b0d26486a8c0c4bb14693fae7f5860d0c2e4602923cf130fee186c7af52458c26475a921c4eb09ca309a886cdaf221905d62768174a48313ac2728c229863490427384e51861490662a84eb185148fe1878398a47b193429e862c9fd718bc7f5523b9cee08cc6855239a4722f342738bd4a47313942758bcaa46f30ac2738c4ea46b139452c4a8194fe139454050f98c5e43e2919c629066148c67888650a45f3ddc1d48053078d2ac62758ab09fd746dc3ae86131fd52ad69178a9d09d62ad2917c4ef09da30c2916c4b7245636b2557caaf09d613b454b522b823e3dda914c4ef14b52abe61584ef155d489e3268d1494cf489c59f84ef14cd489e27584ed14c11a9e3538652a44b0b0419c513f8ba244fc46d4f439e86236a910c7312441488e31b91b6a4070ae490152218c260b3290fcd3d243b12bc6a2521b86b637d22b1c3cf097a158a0adc15b06d6137431186888ac7158c32852198f8a1fd22b1c7fd0f92158a90bc5290c6e3c4a7bcc3471ef1439e8738654a42b06ec4e452118c861a12907c6850bc216ba905c6370ca5481e15c82cc876f0ed41db520588c6034a900c62309b947ae15c91eaa3fb06ec1d651fb854209b28f6c45b0a3947ae0fe82cca3c707fc88651e18c4a38aa8e9c45b085d472e2ec88cea38f0d9c8e0c64b0d1146de31990f89beb37d434451b5835606bc19a51af9eae0cc40d98160a35719a429585d123333d0c2a450e78572439a4c1c6690a5617444c15193897a19428b2c1bb1485458e0488f0909460ea40928034a2b3290c25f8a16933b06ec4ce51518baa233a8a5c34121f94516317863116a5433686685209fe30d247f8512b8d1e3daa7a6c6391e991cfe3cc873ea25317547ae5121868e0b72882c6950cf940168028650a1eb18ec32950db86ce436a878c69111f1438e3498684a1b7192c34650d58c9214c42c850d18cda18cc8b150c388c60a6486150c78c921642861c24b006610d2858c1b102260582854d0e70cad3dee1ad8f7a9cd71edc3ae87f71eca39ac32950758b2614c483a509b8a5217548b650978f9a1f843004cdd8cbe3372845c52b1b9541d632285868a5f14bc1bd505d8042082282ac0250192092a81bc2b304e93dee3498f7aa04703340ec44878a2a121c32b4f6f8fa63dbc7f05017879e158a806c5910b12165c7a74ff98e620b3a7f8c60b0ca93fae7b282ce9f9306ac0694fb380b63eca37bc28d056905d60dd85150dee05d27dfc1f1052a092a7bdc68b0d1219246bc4f6b8c861a227aecfeb0cad3d3625d90f89e8b06ec40d4cb181be32c277fc05521a11c5e0d087169deb038c8db4ee381e601fa754c08323310b462ea82d09d4f112c8a84e9f834e3d3274cc1a521851a8e07186a29b9717546e54c758bba31d274ac1a323253a1e07e91449d030a448a54e57807e438a726c5d721e908ee141823a9c7b114c77f4815889e2052408c2851021203e02f880e901b00e44064da383e6368a660c28f198138c608991ae8787173c1e1480580b620123f7c0d70fdd38ae19d8f5c9b8f1a4c6e348d98bb6236248ec56f1239235634788d49c471a3c7b54e21875210ba70ec55f0d35385e0ac84de918b056426e862b066d) (q (ReplayFast.packedGroup 6 0x18cc095806500ae20141ad8db71cf20b6475f41e3897621b2096c12b037a0b54031830f1bb904ae20b84b710da20743fb87bb099a032c6644057837a04ac0968693019220743ff87b50fea1e3439987f70f321cec395882f0572205c32080cb00ae24bc428868924be19ac272848b1e060d1c41c91c90a1e14443f684b3089e0e8c9459089091e078c073828100863e7a664c06700ca102c1df8cc910ba149c294858d10c133261df884911ea2172402c82f10da201441c483380ce018c6dc84af1c5d123e31c917c837b03240de84f1004e20bc419884310a246ec41c82bb091e201443688d52562165c7224805897618e4915917c891f032441991bb1072105c24784eb1091105e0138416891f19b40648027108621b47a683bf1092176442e41bd804e032406380b900c601841bf886d105e20cc25d8639103a235c8dd87f70fea1ffc0ec883f10721cac3c687b5037a45f47f09333091e010c09086d30db21b7435b807119ca20146644dbf8a72443a6dbc2d5061d22be2eb88ae92f7129c25285031b6d25ae76d84a91d95144e31185b4896b019c0318ec9095e37720dec8010eb21ffc3da81bd0a2603a41bd448f8206123c25a4967867e0cca4b0c45703be3eb24a0c4190b8524f62df842e8197032c324802710c2210c42483bf23962172497c4f110a1248e15d831e91e70afc16e48dfa31e2072451c0df037e3f5403840cb8c86032c325830e8197192c46f864912f6032406580b900ce0194031893d090611c47638e771bb60b642af8ebd0d063b6234fc66d05761a7a064c0c91145234e25787fa917b0afc1a482dc8193032445e8027124624bc4b58dbf128216544b085d503fe39a44b3852b23fe41243e1863b0e62234c7f091bb11e539a606485ef1cd136fe32480c892c70cf48814941925e25ac064806700ca16348e2853912c225044b3492f804e248c45e80c900ce018c00c802506fe24bc2cb8961041207fc6df91e91cb124be298806700ca4c02064c0c912d6258c0138923117a24444b0852903fe372c3e187311fc223cc8dd920711a5244626492b08193258c73485e10c6e194c3fe86a90192244415586030bae24ba064ce690196032497685fa9cd33adc734864f21aa258c31b86530ffa1f248ec85e312ce4bb473451d99b8e47644b180651d2615942ce852d12ce176c7aa5347a21e091c919510f8bba443a86ac02712460194033858b0b2a25842ea8e69218e371c29388d30c764d1a734c06500ce39a486a90c70a72259c4b0858b004e248c2cb896b128325049a5c639227d39a648882ab12c639a48ec921112d618dc32988010eb2192c1bb9349868e1a3275bd21112d539a605c80c9056a019448882ab00ce39a40318dc11d6e12a44a04eb79222258c01389230172032415a82ab2692019475b840b1cd93ade155934900ce3adc2058eaa9d6f4d242af840b1d6d4d2603380651d723abc2af8e6ea68f412445e53298b0a4c42935c69324d54b762e892dc9ba31a646e850c38b7e430a46dc5d111b531d619e8c749d0f0ffc7434e5781b2395a726c4eb1c993dae3478f6aa28b177c99450df8c664512665c407199512c631984b0a0170a2c8054fab80b63eaa7b9c1971ee543760cd90de830f03c40c3506b850241aa4a5c05b12953eb62af8fad020d3bd60cc93208e1b1c3435b806f000e085a3fdcef507d23d2c3fd8013000a43729a2c2b30562034a9a1c4e70eb93dae3218685053e3daa9a0c4c50a414cfe32485f90d0d4a7e94f8652a67b1a4429050d9a1b21a2a99dc0fb1fbd4ce634884c70a394cde0e893348c17182c329533586c20d7c069526b867649aa999c1bb09da144261dc5cf0bae30ea81bc09f206d4cc6025807c823b188c312811ca65f1bac35945838b0618b2996c343039e064a93ad26f24e94cae2758f4ca4eb49d401a53298a6e08142ac5023817a408a993c1ab0e6d4c9601a815524f14966272925897674c945d984e7174d4c9627284eb17494c8e33c8192a5f702449914cc5846a33120abc15725f53ad614682930b893a3e0d987369a47348c74782331d694c8e1d48034a643040c098531f852e092a751c5ab04790ed61da842c9a1b343475182331cf14c7614d8226829f053c0c681ad023945562579154a6370c644d24f478932136c26e842f02ae3d1a93fc15309b949d6092815524fd33f6326930d0c5933a601d8070924f33f467489271c7149c693a9270a6330c0498bc1170c594c36161931699fb4c3467e5317858a00d298ace69095e3702989ccff095e32fa44ac02711294c4614e82269b4f01746d3530f82ae1382986c235045e33ca985cd111d4a4c261198e7ca60f3c2401a812509450fbe23783ee99fb399c4938cfca60b0b2c1d55303821e044431653018b2619142c6471783ca1c5a97fc2ab18d711bc97c4b0f961e084463552fd839a034c04f8e42a5f7126426e52f98bae255297bc5d710c523161a28247118a14cc97ac5dd048e17142e4846323394bce2ee834520c94bc67ed86fca5df0d1492652ed8bba3d52975c15106694ba62ee88f0a5cf125c21752d789124b5a972d21305994b8e5f884e718094b8629588f4a5bf29042738a2aa5bb14ac2d750178bc6405a96dc6450d2a132c7bf497f92fe3c3a96cc4bb14614b5e08f84a29e9b18bc7a651d78ba2475a92ec4e7185d) (ReplayFast.packedGroup 6 0x492e2ef88f09b1713b433681bb2495355e0b78d569aa7354c6c54f4589da3d129c1c08f011a0d9c9125381811e02349c04ff7811e02347fb538186760cd281dc80f20763a528fac6490a7247d29bfc2b504d54df6019803105954dee33485d309de1eda962c5d125893fe646d913f0f86184c7fc505584e609d482a902ea46348c446d5379867a094414883370366034a9bbc67326b12a0654084ed09d22f5293cc33d24f2090c9425279806a057493c4a7b89d613bc53d525d8a6600c412382c9221e42347ab846302ba10b2921d24324ba314a9bac08f012242329b9c247067a31d413980ef01454dc633485cf21f14dbe2ea8602a6db29242388a2aa6d7118c26d4f5f9ebe186c2a553698bb2344a0f3c1df03ce0b3210cc1df04620862669c63b19a54d9e30d82cc8f1f1d7c3c753658baa344a9b1c0c914894d8681f81e2a6bf03c4836535d839e14829adc24706b13e467c88546a6af13f42414f438ba23d0a305c63b0c154cee0a0802f04594c662ee85390b894ae631f92b8a3f739f46f082d91d8544f629685e32279421e0d591e09d6714e42f785c49cab0d247838377047247ea258c6690a5612c2720c46f12a903260648eb314863904524868f136227240ff867d1caa291c8ff87c30e62290c4d889c903fe3f8419e89f29cab3904524868f019219f47598a43136227240ff85390bde17147118239068e0c944f982bb210d39064e48eb314864d5c9ad8d1285fb0bf418081b5263204ea4cbc35b072d216e31685910fb33e0c9ae40c9944619dc0648489267612444e48e41147219ac51793571d66290c318852b083a23e42f092dd0f9e1f443ec89df238e38144f940c994464d5c7598a430c923954524935f07820ee442d80c926c24c344cb862d096e149c51785470c7248c29b0c9df0c7644fc720c5dd148d265e318885b0192390498693070c5a265c29c84ef1e86291a9afce55149249c47598a430bba47cc52351f58bde161a72aca230cee3e0450a847d08de39540298055094627247598a4326b64d7a72dc5e11b8d395675986771f0241bc5118a1508de11f452183c7074e396c25b88d5094647d44d888e3139207fc67683eb1ca9396e33b8f81142a11bc72d84a3142a11bc7598a4313924d6c104935f9cba197c728535b83fe26c272dceb31486128446a91f513624d6c72d506f803e41ba9aec29b05de08929adc1ff13914d660ff8d12a6af3acc9aac5d514853ace1df8eb2a6a317bc6e3533b89ce124451c4eb39446285423793510bae3acc52492711af93ace9a88a23142a11bc23e933b1d66321490885e10c0e1f8439588a50bbe34140fe824d04ba2724184924d26a73f844f95351a6a245ec5025351855626c29a7c5df0ab14cee4d885df2676164c524859524e2195c3fe86a9142a288c2eb934d88de182299dc2ab1eaa2812960c5ef2421489e960854c9cdf19242f785889c8300cc017930d244d23ce10888f299f7390467d8cf09c83390411982311c95390672082351cdd4cce26283c6857b0af416741c38a0a070a982c05901c209e436653018cf6063a923c0330056009400f833f25093d8631c84f11ec140a608181992051135624584d48223043408884dca457023c14c933a9a9f05c40b48d4e9c3b115c70e520387221b828f6c0d700e547a614c824aa3b3394c752822f1cf9363e34993350d11363628e80fb0a41362e6c58d3c9b1336246994d8b9b1e05ac6c54d899b1205ac6c65189a312034a7f1c03d1fc5475601e80708e4b1c0c39251c58456089c1768f82a37b00b41e3518f821204c26d9cf3f1b65440e084814aa1ab0d0c0c75097899e13da451c199114542260f88575044d025601c8094a0fb09e415747238e460aba836c45b09010b5e0b0801d00620b5a824c56f0c59406e1e3803102513f8e11a806e9fab0fd41ed4fb58742113c1e94fad807201c27cfc0bb019e12027aec45b1c413b6e0af8ec9803a3b2276cc2bf063d354604380851aa11c5669b8d310e2a34d2764c031078d3afe019803126093af679085249d7739cc16c8eba9d6f1a542924e6981ce41f272fc5311fc539160f88295044937ae93381ad0319379e23083af07c5377600780151f19374e50081bb1325143e22c844d0a1d032e2ed80ca9b9311642f64db9853a08aa6d1d1ed09b5344e6d1860f1a25368e92386529af718cc9014ce58c4e13723d2c4f502961bac3d24cc988de180447788f4998f10ac26d4c7b8c5e13bc7ae497ba12e16ba4b5c05525f524ce94d8378925f157c76648a784f635ea428c1ab011a03ec7da48438356057a41cc059203520ce7c18228902f023c045826a900b15ec85947ed807604140b480df0a23052c9978070896b368c1f192b700660bb4114448f834e129c990438981e614921bfc08f052a034a0f1c44f07420f420dec105032e052a096c389070219f2095c1a720d9032e29985c480af213406580c900ce018c0de812b105e18cc15c805706fe1a3c46a8f2b0d1204b44bd812d06fe0b5401380c900ce0194419850503c612bc4218e5f1d09078e1a3837f0c82019c032806300c2379c6638dc918f60b7c6f584ab0e6a46f41ca87ed0b2e374c2ae8233114d04b606380b923a9015e06481e3025a015c06481bd03c604ac16a8067061a12d44b543a3823e24ca02bc0c9037a078c096886d105e))))) (q (q (q (ReplayFast.packedGroup 6 0x3524a2581e91a6200f403786b10d721b7439393cf20b234ea9e7c195036650bc892813085e73294a2282f3007a50fc69842f3818e12d406f819505e601bc005915c85e70164063819501be12d47ec8f891a5a0a2c0d98d3a83eb350c2538d44818f031c09bcd4701763ca2063c195019a3294063915722be08ac69894471a6a0b5411a93f51a92021c1428d371a5634e4a2682e7216e07d46a08d2f2826038c0d591251f55031e6a38ca500b2065406685750af615e46a48d3d08ae4f3c69581b5036206b469d8d2d1a5e0a2c04280df0d923f1406382251c8a077411d8d34818f031c060822327ea0bcc09b911d1a614f3e6a385751a9215ec69e8457194a513c9e78d44a89f329405d80cd044a07a469882351a6e0ad4a26cca51a7208d469b8391070607d469753cf9a7a12bc6a4855b032a0b5409986e70ed240641eb806d001e004c7d5828b050a4f3c69d544b819a5126a058226a11f32940ca81e91a6200f4a23908f1a7606bc0da81b31a5e34ac8928d4501be129c0378f970261423e65281e9288e07c469a81f3068e423c69781ab1a5a4c6e19c931aa11f32940f494471a6200f406f806f0d721c9c82cd059211d511e6988235211f351c8478d36a84f0baca13544588ae11342298d3d1a8234fca21c3fd1e79402e8058d36a03312bc1ea4f598822406225ac2d51c8a34d41428087019a08940f48d31003e08ac05d8f31194a3d646a384570af634f20facd47194a037c69d8195019a016425a82d51bb20894722822b1a6207d40f98d350af615e42ba862d1a7a352422b93f90d6a47541f5849b1a8512d66a38ca501be34ec067943f1a6208d469b8d39211e3524a218d3d0af612d2847c0cf017603342ba82b50bf6457c1a0908ea88706541458457243a252c7d980872883003c69a83d70ab6457aa1fcd47223f07a488f543d9f4634b2a1dcfe31a6150e672280871a691b2e0848085032a0334365543785aa0892a1ac0e3107150ce90e8d2aa8633cc4652542fa81600cc9d1921ea81f0a146a482791a6e502ca07542d836a05029e7d3cf1a6950ae13e828b1a6e352407e845f205950a67228d34a84f0894017813ca84b0a3c8ad822b27ea34c2a11c0f91fd15086005812ea83f351c0798f28a83b156ca0e8d41052a34d402d80d1017a4fe47e18d470af634f41ea83e5090150761478d37053a4f6209ac00b001a04d28c8c21d0dc64642a0dc3750ee21bf4367874b05aa0bac1a990671a560c546968fab275a04049fe54198332066ca0bcd2b282b0bd469d5317822a4c5aa07c0fd1a82504c07a8ca501fa350407c8d2f281e34cc05e94171a7a5054113541781f234bc07a8ca501fa350406a921d0ff5505601980bf07c5504e2238449282334fc6f38d3ca81f021c1408231277a3d62a06c4af27c53c169e68f05281715d46a354099a82501e1ff8d46a80b169c125540380c203d40695401849a34d29ffc31527fb059c0af53fb833609f43b853f9810e0a0c3b1503384f60a0469b90331a694fde89893bd8892111c2268d3d1a7e35249de8de6a7eb08c469c82eb1a6544761d5911ca7e701947f1806f1a6200dc0f483ab00694fc669c93ef85d634aa9f6c11302753e667cc81c4a7d734ac7188d2ca7d3103c998508984ee09e413d827f1a6a34cc8448d48a773012c1f2807ca75302fc7948d46a0634f4c02f8d3701d208d401e80730d623e848188d3304f6077c9e182151a920b542318d451a7e454c99dc1a703464ee46955031a7a634dc0748235007a01cc358875f088a40c42ad93e51a92118c6a28d3f0112078c2578d2b267638c417a8d2d1a7606849d453e58bfe34da818d01f1a7e118c9ec4cc181e644c465293d3046a00f49ea4221844207cc0f881e904d60cf419890b503e207a419e82730bba07cc7ab826b1a6a0884111855b006600bc032819302c2133c6608d4101fa474c8c48d451a7e117c0a08d491a5616ac2579030998307c40178d2f1a6a088c18a81dd0892039c6608d49050a4f92660c1f103d209ac1118cc11a8d4f9e1c18d38a7cb017c0438ffd1f8a1b240cc93e3828234aa9f0c4031a8d4f7e7a780bf00f54f7622a8d44a7b7104c03f53d98bfe35229ebc5ff1a8101e600e8078a7ab038c03953d387d20f9c6528f2f1a854f461758d38a79f39149e6c2e71a714f2e1d08d3d27930fec03f4857810e215a9e3cd35222634b27dccfb91a8d4f1611782331a8e34c465285ff1f7235029e1c0e9051208cc9e0c3e91c394efe0d48d449f2b000c0068f94a77b15cc6a3502ba05634aa9ddd15f1a694ee688a8d2ca76f065409f53b5a1a6351a48bc917124515ae2b8856aa7670fe468353b1868a027c0c94bb78cd22eda9d7c5290acd4eb606f81bea757007c051826a976f19ac3368bb6a75309f441c532988ca4ca42c2803307c54e9e0cc84a902654e1e04393869fff035c7ff53a585aa20429d1c46507c50e9627683a4a7433ebc4a5939f80260f429cece531cfa08c4688539ba6fa18b29ccc1fd18e94e5e4d889a7037626129cac11902bd4e4e07a807ea48b174c92252c789d64b1a9c8c66d0cd224027b3c4710a29195632a8f671e0d4e3e26284a2a71b0c4c17f538b8116023c80a538989e23f029c3c2831f551c462ee8710930718c44c151a58122023c8d245878c4a18a42c351fd89da47f29c2cf6303b1) (ReplayFast.packedGroup 6 0xa40638d3305120a1c13d82811a9234ec69b8d35002e500c65280ad062a49bc19683251a5a02bc6ad8d310bf6351416d8499086a34fc807932f1d290b6e2b58d46815f351469982811a6a0a246a485bf1a7e169c1438d3b015a0cb4696831504f634dc063802904ee005ca018ca500463a0469780b3020200c42698e950dda1bcc35a8779084a00241d08d3d24a60f9468d40ad9a6609ec69b80c7005209dc00b9403194a0a1c69d80231d0234bc06990331a820a0469a82891a9202cc0538031005e092c1598371058a509c2f78d45022e4e8c69588d31a79005e69982891a92118c69f84651a7a0e846a28023206635041408d3504f634dc1438d3b016602c405780ad04ee040401785f30496093418a832d1a6234b40ef84d31d2a1bb437980170f5a00f427b8ca50a0a0b6a819c2891a92031c22f9032a84f1a0c2de862ca84b06a49db82e91a754fae0d381a327d5508609d8d2aa81700cc9fac3df27770fe46a3507f87fe41fa9d3c59d1a8d464614484af0abe46429d2c44d08ae114c6a08d3d1a7e024440153298526235c15a43559a5e066416a80d5016e34dc14e80c700d203fc69c82e71a7650ac1ba83551a8e1d1c2ba86b52373455ca1d500383320404002912527fa400a84ec1a50d6a016c1ed93f91a6a1ac40058771050e34cca05915ea133069402d83db0b0a41ec35886b50ebe1b74097800b002641cc6a493291a7a11243f893f90ab64eea83dc3db075601c41f283e91a7a351c2bd83de8b0b069402d83db00060024002803d025e34c43738fb122b61da42ad87f11a7a16146a49073889a0a2c3b1505980ba34d404386b10ee2411e9df8d3aa033031c09d4fdf8ae6379a753c41301fa01fa751c2931fbd361e1178fb91a61346e06f807084bb507c65280fd018e34cc68d82311a7234c41c8826104ba411a68dc5e11a66156c69c8f27051a4c6469a87e70b563d7469f46a18d4206a40ce8d3b1a5e4f9c84e46a187d20f6c22b805f050a021c36687710da23d2c35887691a361a842af8d3322b636a469882d5007a01cca128d2b095e4e7c09546a1810e0a1422b8d1b00be0f6c3678f8f0da21da41f480c70d42406469594251a664e9409f4d1b80be0f6c368876907d2031c2ad86a1203234ac09d813f058a045c9fa91191b4a34c24a5c5ab0bd9204e69a81dd0e1b0a1475146ff850e018c69581a505b247441b983550e8e1d247d894210d991b964a583d08d3703dc03f40c7818e351a27cc5732165031e0638d3d019e12d61d3907a87b7038c07384b485b7507c69741b58802351a063cd4509f2031c2528d430816351a09bc07100120f4a063c0c71a660b6c69581b51a760a1c09b8d41035a34bc07383db194a0fa422486ff0dca1a6c1188d311a7241cc6a346e585b634ac0da855b1a8e44ac2d144f9818e34cc16d8d2b036a34ec1438195036234b404281371a8206b469780e71a8a017422486cd0f52141427c43db8dca0f6a37fc1371a820b6c69581ad1a5e35142828d430a3e0f9c2528bf48dcb04dc6a0844905b634ac0d88d2d010a06540638d3300ba06b469780e7036a34ec14386cd0f5235143728d43094a3a9a16dd21d05b51b9620a8d4685b704dc6a086e51a5e112407387fb194a0b6c6a180bb2372351a372c1371a8211240638d33283e06ac0d78ca51a5a351469d80e3095e204a16dc1371a8211240638d3309520b6c697941f035606bc6528d2d1a76038c40942db895204dc6a083e70a1a0b6c3738795098104de09b8d4685b7031c69993a705b642621fec45507fa34f209bc137194a104c1edc0bb00fd04de6a38407026e0f6c69e43fd88b211446a486ff1a7d04de09b8d3b036634b404281af1a5e037c6a281b51a5644940638d33032a115425782fb1b4e45547a58d3705021adc69a900f0717093469841379a8e031c6998195019e02ec0668287026e34ac0d881ad1a5a3514697808501be0e2c69b86e50e1a1bf41fe470d818e34cc02e819522a61dc469f845908aa352469e83ff0dff0ebc68346e586e642da1c5c1371a5606b469780df1a8a351c0638d33032a033c05d823306ea0e2c1fec1c509fa140c24284111a850e2e09b8d2b035a34bc06f81b11a5a02146a280c71a660a1c02e81950dfa1c0c3b8870d08aa156c82c8d3c826f031c69982d9050e065406780bb019a1b9409b81331a5e037c6c38d45217234dc25384af1a7234c41c58d431a7a09841fe86fe8dcb031c69982d9050e065406686e50e963e3c68d82331a6e42dca09c37306a9346e0638d3305b206548fb8d1b1f1603849e7cd311a6a4c6e1268d36a40707dc12551a38a7216fc2c4509985b234ea847c24b086a0c5484c505988a23cc66f38d3e8d97039407084b59a5e507c65242db832a06d40d98d2b224a0b6c6a241f581c23f8a09bc1ad035650f469540c7818e0334a138d38818f031c6958f311a9204dc65281f5096a1b2a805d3cd1a750bce2bd822683eb34ac0638195019a329436580df05e6350c0fa81331e961adc03a806f07d600f46a38d3d234634c2798d44b0176007c798900b1a560bcc8478d42a01707a40f880bb1a5e34e4901826a8d9734bc0d78d3b1a8a06ac69680cd20b20894a2582d51a923e8c22c828b0dca1b2c3a580e12015416669781af1a7606ac69680c703e607c498d8d3485e7329406380df05e6)) (q (ReplayFast.packedGroup 6 0x7940d080d1002e04040188fc50dd608fc0a685a70b56157626784351a7d06e60dc8d331a720bac2bf44538af241220dcd3c503710c6e365855f104634c42ff8fb91a8106e601881b9089a115c6a08d3d20fe351a0dcc6cb003a06e465285ff1a8e3cb46a041b98342044c6968085002e02a40688031018e06e469e855f214e3e9a0dcc3e31e9e156c1f286c68343044c057cc3f1a5902a60148023018e068406980a91a5e44c418d8d4928464f92054c0a91a7a114c69f831b1a9202bc01881b9089a402c3798d410a7241fc73741b9822634b40cb855d08a634fc18d8d49037200a401180c70342034c06a80af1a6601740428017020200c401786cd0d9e3e943d588570bda34d42d3908e8abb02a469e84531a7e156c6f340a9863635240dc80290046031c0d080d301aa02a469d80af1a66044c69680170abe115c2ae4453863635240dc80290046031c0d080d301aa02a469d80af1a66044c696801708a6158469e855f0abb15f469781970ab915f606a941f22624f4c70e8ca48ac3068408b811500620f8c324862d0ada351a2aec0851f4e0b548134395862a3a5218dc1b90052008c06381a101a603540548d3b015e34cc02e81131a5a021408b8115002e0404018802f0d0618b46a281a3063634fc22884d30d9a1b447d287791d2a0c541ca824b1a6a215c2ad85fa872b169c29c90328373068408b81150062351c0dc8d3d07f23d220dcc0290046031c0d080d301aa02a469d80af1a6601740898d2d010a005c0808031037235242af93c508ae34dca018e8101fa32946978d41032e34e436686cf0d4642947d287ab1a7e0c540a684cf0bda169c21a41b98342351c0548d3b037234d408a81170ad6509c2fd41b98062044c08a8117034200a401180c701a602bc6998d470ad6234c06a80a91a7601746968085002e0404341862d1a8a068c36686d11f4a1ea43bc81b91a7e0c6e2dd889c8373068c6378c710742134c74a84250842052c18d85ad0b5213bc82084fa834302a469d80af1a6601740898d2d010a045400b8101003a00a46378c71017e11141ca81a11a6a06e42c18d3d0dda352483184631a82351469f81a309a60c941d086cd0ec61b447d28fc30ef23a540a5857d03c61094210831b0aba15847e646eda78a34dc69c8f572149160e0dc80af1a660e540d08d3503ca111405f80a91a7601740898d2d010a005c080846108ca351469f8d490346134c2d586d10dde1de418a8e3d279632941198d39214a34da0dcc0af1a660e540d08d35022634b408b85831a7a11842328d4509c634fc6a481a309a616ac0dc8b068b071bb46a080af1a660e540d08d3503ca111402e81131a5a021400b810118de31c42c18d4908c6351469f81a309a60c941d086cd0ec61b447c68fa51f861de42ae85611d2a052c0f1842508420c6c7e6c4ab0b5240d22c1c445022634b400b8582987f068c6a246ed872a068469a8445017e02a469d80af1a66044c6968017005211748318d3d1a92160e6a2855f0346215a1cac0a91a7602bc69981131a5a045c06383db0eee35046a4845d08b634f46a284e31a7e157c26983950b06329407080df1a6e34bc1c38fcd1a86129412e8c3e8b0734b41ed8d4108b634fc6a284d308ba3524a0f8d2f01ca34dc2c18ea70b15160e69983db1a82117469e855f16090e569e28d37072a34e20d0c0a91a76068469c82e9276d068622280bf015234ec0578d3300ba044c6968085002e007436686cf0ec61b447d28f8f1f861de40d08d490b06118422d8d3d1a82157c2be8015020e4f1469b93e7056915f622280bf07a61fc42be4583822634b40428017088a02bc699805d0d9a3e943688779034204040178d3f0372092c18a8e951a8915f665283e500f506e669f8445010a005c02e86d10ef2169c46c81b909a635120dcc4450062007421283a11a7a4eec1e341a1888a0404017846508c634f46a28d3f09a63a541d08582815302bc699805d022634b40428115002e04040178347034202a43bb857d1f4a1bb4222846508c61b4469e8d451a7e1de42698e9507420c640dc84248ddb02a408b811505b61bb238bc1e504751bb60548777022634b40428017034202bc699805d0062045408b88d30da21de42be8fa5068e04040178d450e2e34fc2698e95063234d437685a7206710941d087d68e2f34b444e805d0b4e16fc38b8d3491a7351422a87d7a74634f22bec031022a045c05481131a5a06840428017015e34cc02e87770d9a351422584551a7a15f4a0491a68eef008c01480c701aa0f6c069845f1a8102a60898d2d03420d1c0578d33022a005c0808023005200bc0638d4911a603541ed80d31a82117422d8d3d1a8a34fc2af84d301521f5c3bb8dc9102a06e62d386ed1a6902a61ed8d411a8a116c69f84d301523e943d4814b09ee059c27e81b91ea234ba469cd4911a6044c6968085002e06840578d3300ba402c36787ab1f1e00c46a290330abe4fd469e5033868e02bc69981150226005c01780c71b92169c3768d35214e35ca807d31b1a61402e22b84532821234e32493488de700c4222842e8ddb46c412540afa7a202ba2c1c425062a50122bfc0c7027d02be0178224802f005c13b802f044a005c0578d490516402a192c3e927723292057c01704ee00bca2440ad8afe160a00bc0a704ee0404018801d0046) (ReplayFast.packedGroup 6 0x156c116864b05fd04d60da8d3d020202a4695811d02561b9c3b48fb1020e34cc0d384af00b6005c09a8fd327f2510209ac0231a5a046c3658d37051e47142ad81b8823b041c699825d1a6e1b2c16a80a91a56069c0da8d3d095e00bc114941d0449041e0548d2b020e0b640d08d3a820f053469b81b51a7a041c6a4855f023a02a469581a7095e005c08081b9026a3f4a0d0c14d1a6e041c16a8d3907064844188411d836a34f40548d2b02020a341488d351a760b6416d812a820f053469b8293020e008c6968031005e021c0448d35023a34fa083c14d1a6e0a4c3bb8106829b02a469581a7036a34f4257801702021b2c0a68ca5283e34bc18d8d491f5e00bc04380891a6a34fc0d085bf23d10c6e36580a91a56069c0da8d3d095e005c11fc55f278a00a20d0c0231a5a06d469e80a91a56040418a832d1a760b64095905306a5053636580a91a56069c0da8d3d095e008c6968017006200bc11980290abe35240838087011234d469f8299023b118c2df824b02ba10d2083c0a91a56005c0d381b51a7a12bc0808fae805343b46ee83d6804704740838d49015234ac04281b51a7a005c0118029018e0a4c3bb814d01a603f46a0844922aa35120a6c1071a9202a4695819f010a06d469e805b002e1114231845f0da234fc6a28d410ed2053208ec1071a9202a4695819f010a06d469e805b002e34dc365856f0da21da408e846308be34fc6a28d41029b0e84257832507a1047669b86cb015234ac0cf8017010a016c2b786d10f5a1b247e2811d1a66068469c82d91a760b540a68d45063634d408e8d3303ca06d469e80a91a5612bc0838d49033e005c01880c70d0213ec26784d31a7e10d42d385b7047e0c541b8837d0cf90c6e0da8d3d015234ac0838d491a6e351425786cb033e005c042805b0ade1b443d6803109f6133c2698d3f0b7e10d20d0c1b51a7a4f7469b86cb0671053636581071a92047469980a91a56067c0da8d3d020200c4068829f053234ec69a82d90632068419c814d089e133c69f85f50869041e08e8d33015234ac0cf8085036a34f400b855f08ae041c2be8d370d960c6c1ec8ca505b20f7c69d457d820e06d469e811d1a6602a4695828d052234d469d81e505b246446a24107836a34f408e8d330abe02a46958101004600a4063857d020e03541ed86cb0372034c6a08d3705b2116c69d8d391a8a34fc1c190692075041e0da8d3d08ae047469980a91a56067c042805b002e1b3c7c7857f1a6e4f1418d8107194a001c7c4457f815234ac08e8d3307b234e416c8d3b036a34f422b819f002e021402d86d10ed21b3c3d586c90dd615f42af81010062031c1c18371062a17b40a685a7099e358c65282b5216e02fc6a08435203e34fa2bec1b51a7a115c08e8d330abe02a4695819f010a005c08082d51f5606e60da8d3d015234ac08080230052031c06a83db01a6350422d8d451d3e34fa08ec02f023a06e4365890b1a6d06e608e856f005e06e419c456f836a4f7469e411d805e047414d821ba79a089208ec0a9028604740178d4704360f6c3658d411a6e3fbc1478ea7216e0b1417f8ca50722037c697421b8ab634ec6a385751a9215bc10d83d9836a34f422b8339836a34f40548d2b010a067c0808017243a3f4a10dc1b51a7a352422b80a91a56067c042805b002e0404018802f05aa097469b86cb044a391436486cf01a234d437587ab063205342679135086a252c69f41b5815234ac0da8219834e35120dac0a91a5606d41ec8d331a720b6469d8339194a086c10c855b05aa005c018801d004600a406383df0afa34dc1c183710c9249bc2bf82311a8e34c42b6862d02360cf46ad457f805202a469581b505b234ec00b82190ab6086c19c8ca507be0b540638d390afa34dc1c188031a820f6c42b8d35222634b40428f8d03be0e2a2bec339194a086c10c855b002e00c436582330afa11947a783e51f2a1b1a2becd471a9200c42ff907f1a810f7e14882971a6e34d4365823310ad0f6610c857b1a8d0ce69f08031003a4f7a10dc21b277a350210dc031088a0ce210cc03107c602a4695801702021114230845d1a8a34fc6a081a701120f6c7d780a91a56351401884a707be0fdc6a141b5815234ac00b8101006215f4222846108ba351469f8d41034e02241ed8fd3094e350c10c81b507bd08662be8d45015234ac22281a708ba35041ed801708c234fc044805b0d9e3e3c05f801d0ab60f6403d8ca51a8e15ec6998d730436086469a8233201d15f601893bb1e9d15864028d468abb01cc00382148673501c7a742db8dc635ca12ec28f005e50da0dcc2d504510686378871d0e2d02a601881b91a9209743eb80a90372352414e8d3303420a6469a801d017a0a4c69b82db1f160b542bf42db846650c20d0c0a90372352414e8d3300ba044c696829f1a760a6469a831903ca0a4c69b86cb034203440428017020200c43848fd71f8a1bac3b1823f029a113c2d3855c84bb06e46a48117022a0b6a0dcc1a10152044c6968085022e045400b81b91a6e0a3c2b08339276a32946a3825d0aee34f212ecd3300ba115c36483db01be350412e8d2e867302a40dc8d37051e34cc0898d2d052234ec1468d350632045419c857d1a7a157c4fb457d8152034401883e28ac3044c69680a9037234dc1488d3b051a34d418c828f1a66))) (q (q (ReplayFast.packedGroup 6 0x34ec82382d927f23f5c6b9413388920be465283e907b6061402c8289026608c46988d3907220e0c6978d3b0336093469a905927f23f0c09b41b9a7ce34ea099c2f9194a0f6c9e040379a7a04cc22280d105f2329402c8017018e06e433d82b504a6098469a8d31010e07841188d331a723c9c1c18d2f032634ec06f819b006e0a0c3678da91fde1c74110823b062d06e606882028267061469e82f9194a04cc6a082f50dc2118c69f901f0ed21aec1aa803d1a6209840dc42f59a7a0be465281331a8203446a48d450d4234d41298203856a06e61c98d388267061422280d11a8e0be46528027216e116c6a48d451a7e0d04099803d1a62101c2aa826121fa1692099d0b7026634cc0dc8d31049a34d42d587e6837346b4382820282670e841be83d70ec21d947e28f4b0e920bd416a825d037204cc69542f59fde391440941b984ba06e417a828b1a750df600b80c706f9080e1d091ad03be2584384820307ca3f142a285a50e1a452c1298d3486ab0fa49ea431b863634ea0c2c1850dc235241aa8d330abe34f42ad93bb1f0906161ec83551a660ac41bf855b030a0f4c9d341859a820f946a382f9194a15140c285551a610f662ad8d470b460f4e9f3912a830b08c40ef803d030a4f521bfc55b1a8e031c0138d490abe34f422e880307fe00b41ee43558ab6351c147915b22be36a41aa8d41216e0d0413985df0b3e4e9c2088f7486ab156c8af8d3506fe35241aa8d3d05f232943508d4486ff4ca46d4437d9a7212bc9f7940c86ab0a3c08343539f06089a192d3f128190c6e1c38d2e85f3351c18d8d4905f234f42018d07004201f217cd0d31a6e42240da8d2b06323504a0f8d2f07b60be46a1841526610be6224819907ce12a417c800f27410c6e8698d3706324f5a17cc3e705f10c66209869a862f057c69642f9833212a437242f39a7a34cc17c8d3105e64f6217cc27b00be0f6c22280bf002e031c2ff8d4908c634fc6a2808907420c949f586cf0ee21d8c7c786b11f86351c1e8940d094a0b546a1855d20be3292179c27b0542118c69f8d45064a02241ed844501a2031c9d48ca5007a40c441c819d1a5d0bae6a484631a7e351419283a10112077402f83db088a005c0638c6f18e2082c0f481f11a6234d413c82eb0d9e1d8c234871d1f86445c1e883d30b5a503425684ab095e187c695831728290bae99d825d834e06a4a0b41079a8e502c17940379a7200dc69b828f0506021ca0c80df05aa031c175825d1a5635040838fb3270e44940468803243d041e07e828f018e11149d2902d020e352201bc2830472021ca0c80df05aa016406382a105f208d469c8d471a62506c0f48319006e0c6c0384037888a019400b803725f6201469f844f1a790c661ba86b106321d1418a835286370f941fe8d448633005c06386b10d6e1d143819067275a4ff469642f9a8320b5469b86cb002e031c9e68d3b06ea0c6417c8d3905d60bb41728d2b27e6400c8ae43199a7634d40468d2d244a0c6444942f9a8320b543658017062a0b041a987470e961ad47dd93f305f234aa17bcda901fa350416dcd3904bb0b5417582e705da0b9469590991a7504d611986cb0d6a01d2095cd2b034a40aa014c03d04fe1b2c70e80731a661ac40328fdb018e09fc88b8e1d1a6a0dfc6994027805203dc652825d1a6e351c69c8027026a34cc119827b0d960b6c2ad812b1a86104432f85a50aaa34c40ef82171f421ac47f1412b9a8e15cc69e855b005203dc652825d1a6e117c69c8027026a34cc11982f7114e04ac6a242db805203dc652825d1a6e351c22f8d39004e04d4699823305b6101c4d442db87ca0bdc2d1865f1a8504d605e857504560bac1aa8d2a8053117c6a380c705b6097469b827b1a8e0c6c69c80271a5e1b2c00b80c7026a350c208865f0b46156c2b98d451a7a04ac0ce8029095e508209acd471a72097469b831b27b632940138d2f0d96117c17b80750d6e1c0c20386cb08be031c2428897112a13f4069829f1a76066c09a431b88be031c09c8d330466361c652402788be031ca0f80fb194a009c11982db9a6604e614e857512e1009e19c8d4301f61b2c22f8027063634d43588fdb027234cc14e82da867303ec22f8f588637507c652845f00ea0bde1f584f91a7904e600b80c71f421c1c7c5855b05aa04e469582d91a760a7c1c285fb0b4e41aa013d41f194a03ec22f80c7011e0a649158fe900ce009c6958d3d0636350c2548075207e0bda18dc411195d0bde0f18d3f0b7e3d7216dc0c700ca15d41bf91570bf634d469885a7222d0a361d393b284bb351c22f80fd0437101c24041b985aa0bd485b94131a7506d600b901883430a3c10d414d833a454a09ac375038904ae22a8d3d07fe0ff208ec0fd1d45041e00b802b003600b40488d3f1a8e113c69e857307fe46a200bc1b51a7a4f746a2802f020e34cc08e829b286e005a054d11300471a4c47c4017820e34cc08e829b015234ac0d381b51a7a12bc0118d2d0236046400b8101005e04ac3738769026a3f4c0438089001e34d469f83d7065a156c7df822d0b820bdc3164135805e053208ec1071a6600bc69d811d026a1b2c69b828f029b06e42ad8226826b34ec09a81b51a7a04040548d2b023a04ac37387691f62041c69981a7095e008c696811900b6005c0178fd327f2003c69a83d7052a) (ReplayFast.packedGroup 6 0x2e417c8ca5001a08d411981471a6207a4699400d8052035417c8ca5036a34ac69d81a5001a47dc699400d81720be4652800d007a34c4095c1e9005202f4112400d836a34ac69d81a505f2329402c802901aa3e2405c8d3b036a34ac01480bd010e000c0068d35025634c40f58147026a1ac47d081851bb234ca0c2c2d90429051e01480bd05f2329411982251a6504d601480d505f201bc652412b817206d46958d3b05f2329411a812b1a660b64447412ba87202e60da8d2b1a76069401480d501720be4652801705aa04ac6998147010e02240058d351a7e07c44b58d31026a350407e8184826b005c0438d3503e2022469f8029017225ac698800b05aa06d469581a501aa0be46528135030b34dc0978f971fc5051e16a81b51a56069401480d505f2329402c87710ec61bf47d88147036a34ac0d2802901aa0be46528059002e031c6a0913101fa34bc69b8fa306ea437469693ff2759051e0da8d2b034a0be46528059005203543b886b1017e02e405b801708ce04d469b80ff1a720b9417681371a6233042b08d3c826f07a488e413585f20b6c652412b85aa06d46958d3b034a00a406a80bf05f2329402c91f7217208cc6988d471a6e03f46a08011806e1dc43b18fab0d623f5c002801100e208741f4855b216634f201bc087280100b61f68074805302bc095802d1a7a00dc0148d3304f60be465282330d9601641d381350ec6022469f81370ab63e5409cc3e51e7904de0168d3d01123cc209ac02d1a7a04d47a781371a8200b469e803708ca4f6209ac2f9194a00dc0148d3307ca04d209bc02d1a7a1174240802d280e34f2099cd3d280e3cf2095cd45006e00a4699827b0d960be46528233036a04ac69d802d1a7a019c063844b08b211446a08d491a7e0a7c7db410788b6086a016c02d015f005c063813b043234aa016c017018e04ec0168d41015e009e0138d48815f00dc0148d331a5609ec3658457243a08fa016c3c9006e00a4699827b05f2329411986cb018e4f0c17983e9089235240168d35011e0a6406980631a56086440c8106805b00a469982f9194a00dc11993c31a920f24179802d1a760a7c09982191a5642b404680ae826700a4699808708920be465283e9006e09ec11986cb020f01643b886b100e900b60148d3303ca021c22482f9194a00dc13d82330d96016400b80c7277e1d8c7eb8221042900a601b802d053a35249eb8029080e351a014cd47005240e469e4029805a0a5469a8087053634ec14e8d4904ee00dc36582f9194a016422b80291a7e3d741d485a701960f1c9df80550d9e34c438e9116805300b414a8d35053a35242d5829b1a76034401b86cb05420be46528107223e34c438a802906ea04dc697410785f2329411a911f1a6100b603280c7020e35047db8d3f005a04cc69e402d820e350403280c708ba034c0168d470af60ffc86041339a8a041c6a08037002e031c0138d49026609fc1d0844f01121b2c17c8ca500b2005c06387631f8604e4407832507ad04e613f86cb05f2329402c90eb0d62156c8dc413384ba069c9f141079a8e00dc083857527b1041e0838d3d006e0a8406393e5044e0bac4b840379a6e351c01b81331a660a3c083c57b020d04ce0998d411a6e00dc03380c7028e04e422684471a9234fc149809101a504e60dc8147027234d4140808705f2329469c81331a820f6c69b803700ce061402c80c70ec63f5c6b982d503be352414986e101a61f741c1938083bf34dc0c281391a6a0a040998d4107b60be465280590372021c3b18fd71ae60b540a3803700ce005c06381df1a7e02440698291040634ea0efcd37030a04e469a8281026635041ed82f9194a01640dc80870da21d344a541b99a7234dc8499046828f04e469a81e505020be46528d39026635041ed8d37006e0164222846108ca351469f8d49028e50940d38d2a828f021c367871d0e1904e617c8ca5027208c48074139826635041ed8d37006e019c0c280c71a7204e4817931b088a11842328d311a8a34fc6a481df011246b41448f8f03723e3209ccd39026635041ed8d37006e019c0c28d4705f2329402c80c71a6a021c14087071fae3e3c0a3813901a611143678d45037350948c68d2a827334d404888a9027234fa0a3cd35010e0f6c17c8ca500b20a4c1488d491a76411c83941398ada15cc2e58d490b5622b2099cd371a8e3a1c01bcd47026600dc10d413785f232941f283eb090a14646a14133806e34f40c280c71a8204cc69f81371a6a023c817902d1a6607840318d2b05f2329409c86a3050e06e209cc199034a0c6a09bcd3d030a0be46528d41026634fc80f87671f1e08ec09c8d33050235cc09b86a305aa4edc6954139847608e469e818505f232946a081331a7e407c3b08773006e351c0638065123a0a3c8c48139205a172c1ac8d49011a0a142d588151a5a1a8c0a38900847704cc69f8d3d1a8208ec7f98d328477061417c8ca5203e1d847e281e50dc21c346a441339a7a350422482f9194a0f6c01b8059002e031c048902d1a6604cc0f08d35056a1b841488d491a76411c9fc8fd71022088616a820385b24f8a0f0c0c723a240ba099c037018e02448168d331a7a11241ed818505f2329402c81331a920a4c069802500c634ac09b8d350b7e092c1ad86ff1a7504de22482f9194a0f6c02c8d390706)) (q (ReplayFast.packedGroup 6 0x357426d47fb822a50b23f6c6290c4a16241778686896718e424584f10ca24b4c259446d883a4962055c4f108da02aa3eec47308de308227dc0fb09f51f5e0cb87ec8f1f036c83e44d589ce13523c6c08726091c5601787148f070d0c81b4777889e460a27cc0fd09f11d9e34c935c8ec314e4737474f81ae3eb23a6c03923d906f60b481bc863b1a4418e474b810635420b2c1b102c91d1e0788de28e8b0cfc99247238c6642a22b1c6390ac51c5e322900c8e2b00747a3470f86be4aaa21fc4eb087d1c36161923c8e1303b46f147078c5e18cc5a743f587ea41da382c0ed19691bfe028874e8de7014c09446f1833e463a377c04f0ddb0ea41e346e389ee076c37e46cf824e049429d46cb853608aa363c99d14151a8632b87f70f761ce431782da8d3718bc3f587b70f7e1fdc329860f0a8d187e317875d21f21ef430788f48bdb1eec31784eb11ea176430a87b6874b06ec1d245c189d63d9a2d7ccc50c11159e32083cf0a5208442b345ad883231ca2d5c143125116a6239929122dd1616311925e8b0718fc479457f844e456c29b85588afb3f9440e4579a1f2194430a89048433175c10c456f844607ea11dc5d7047515b62e68f1a8217131c09d810b022e128a2b4c5e10ac344ec329455d823e4b222a5cf5d18e5140e29492b889f7117c00544f988be121225ac6770b9212b631384da895717bc234c5dd21c110f60438fdc86a703e40ec430186b617bc71142ff85fe0c0414d8352886b0a6c11644158aa6167a209c2ab1d49101e20e897f0b5d0ff67c1931087bf13ac23892f887b706ec81e43c983fe0f220efc34703bd0f66349833b132d0f4e2f0868c879b1f8c3e392b8879318cc9614393897620721c5c41108f90dfe0cc81c086fb0aec972435989ca12e49c443258aea36e218ec6490bee1a120fcc63d0f1a1f140fc431b87623d3a18bc0bd21410be60cc8cb085ef115428184a507a21e3c26042f58c921a22179d04f0d110bb622d842c85d7114489642db8eba18542a34299867a091c92e88c5235d0a562ee914a84bb04340b0423f809a028a11dc46f207906860ff81a105a50886110823b19b608c4709423b846a08bc66c42219c1a335c1198e0a80fb012403e421b8bba091c19e8272843311c430042178c663c7210ace931cc608c4694420386b644aa0f8c65305563fea0f0c6151e25077e11c831c83730aac40f41b5868a06320d0cdaf0a9506162ea9358828f4ab43014137867a0cc209ac639145904ce0488065053a4812097c5d70baa308a096d3110b8904ae1e78568818f1a641a18782817314e4299859a816738c417f40af8baa14a430088ef0a8d02ae27385d3083a10f426a403780ca04da016c5cf250500a62f18600804f0aac6904017899a128a008c405094500362ee82470b91002e14f9148800f0d0c1cd400581ce42ba001c00505aa002c69981b51a56000c01480070fca34c4a079428800f0be40038003001a00a2002c2f9000e000c0148005001b34dc07f827f004d00160058d33000606d46958029002234ec0028d35281e34c40f481a0800b004469d8005036a34ac17c8ca5000e00a406a8017001a34b47ec803d0715004601480fd1a82002c6998005036a34ac17c8ca5000602cc05880d5051616146a4806f0d6242748f7400da762453a005cd39036a34ac17c8ca5000e00a406a800b1a6200f400182871a7609ec69b8383050234d40028017049e0c2416a8fd91a5a064c8a7400b800609ec69b82812801001600182f9194a0014699827b050208c49e74005800602cc01480b705f2329406380051a7609f4a158d371a820b6c09a4005800602cc0024007800600a407c8d3704fa34ec13c8d3504fe352413d8f051a65000e014800327ee000c17c8007005203fc0058d3f27ba04ca005c4511a89001e00193dd1a7a00a405f80bd018e03f49d28d411a92111c69f83af20f2351a001c00d000e34cc0018005a79a06d4695802901aa02f417c8ca504563e1c69882351a6e351c07e80f90af635046978d3d28661fea001c0af001a001c6998003036a34ac01480d505f2329402c8f89000a00f47d58d3105aa04aa001c1b51a5600a406a80bd05f2329400b80c7010e02140558003001634d4696806f065a453c3588fbf0dba177409793b1025a420a003c037005203540088d37005a0dcc39180370052035417c8ca500de02bc0018006805b00dc006802d015e001e0088d37006e06d4695802901aa02fc17c8ca500b21dc43b18f891b4e1ac47eb800700ea085c1f283cf0ab60f8469e402d836a34ac01480d505f232940438085015634d469683cd0e1d004601b800d036a34ac01480d505f2329407c8d2f03321c3c69c82d5070600440438085278d00460da8d2b005203e4697819901fa350406a80bf05f2329402c87710d6201d40168010806f06d4695802901aa02fc17c8ca500b208cc1188d371a8e34c407e80f91a8234bc0cc80370ee21d8c3588fc3017200240028fab04221fc425a8d3c817300a406a80bf05f2329403883ed00230fa46a18e031a7900360da8d2b0052035405f82f9194a016469d81a5001a34dc07e8d41017234cc16c90b91a8e004469840b9801a34dc05c8d3b026b0be465287e51a6200f401482f7036a34ac07e8d41034a035402c8fef1c8a351c0f98d350af24fe435a907a801b) (q (ReplayFast.packedGroup 6 0x2ba2350c0190c920c746c74297849647a414b86868ce30f2456845cb8032073c72180bb019e363a2ddc2ab15d516e61558aec8b6b14e42f785ca8a7f0cf470e44b58ce219bc350444d848e48cc0064329803235446638034864f189c31084db0b76446a141c64309224844895892918e616ec695862c809b11340268055109a019e027821a809b213400c8067092201347bb90c90b721134335853f096a176c29983bd24de18b47c2864b0c86133427e869109ba4194639815b1c620ca41938429061a032c6468c95192631e464e85f5010e0a0c02f81a91242115406980d525a112d622684b500cd14fe00c86490a7217bc31682c7059249bc97d853f065e138225ac5dd048e442437684b480a31604316404d889a16d4028804d043621322dac0670b6a1134597812902ba23ec4264b2f859204a22dac0190b6a019c32190c90922113433481591c2e049c672862d24de10ac50d491f8c86131c5b145b5823e019c24885b9089a19c43378c8b1e7a247c34885b509ba056c8e38e31107212dc1868c95193a31e42578bfd1fd62cba48fc067089a25bc2668cb50b72075c640898f123e27f2645cc7300cd160600c858096c7006486484fb2235248664e8c73095e3cf464a491f8376285242ec5ef1b7d019e033868f0cd619a4602844d01731774884406790ba19ac3348c05089a301c03380b9221d019e306865310021d6433585b9178a248448f866d0cde2d8c6018ae705560ddc1bd8c9100ce0b541088da919152d8e42e866b0cd230146df844c90bb19ac2dc8bc50cd2301422685e10bde300c42e836716c5217633585e1225621746034b6396c62b9c33786150556382c95c485d8c1a19ac2dc8bc50cde15841558ae6909b19a450d45b9889a1a4c1ad868b067637d4334866b220e16e460288499ef631ca417c5ef11f120a689c82188def177433e46ab899a3dda226c66d13d5105e355851482774c9c0c940678336158494f828b089a039c80440658cd63c5a031c0f90ded0186328913911e5015e98b813a8033015c00c884900c201940318417060e20bc426928710524b6c8e680671b8212a46dd81ff10ba16646e64dc180c2212420b830700ae4a1c96d91cd1b82019477d85991d21019e00c884900ce019471d81ff10ba16647444dc180ae131c4244daf8a5a405a6d3c5d910d9340634c83431f5133b62e7927a914708642f090e2803300643498060913333dc676822f1a01083e01e88a2804b0afc107834f05b9006603083410032009444c4d23a27e273a430c5dd20c920fe1188dc08edf3d8c263876e8767384467382311c35018602b928707663ab4426885d105220fc033806500c6018496d88611a46474415593152626473411891bb239236bc8a04d23a50e3ab4265884d105220fc033806323a20aac6918da71ba90ece02b8417250e0ecc95883128767105c1d992869e5b0cfc9044f2788920f42782c5df1e353ab618984168a37177c28d4ea78bba3c6a743c6371d0d3a8e3dd872b26ce372a743c5cf0bc61582436c66b26850296052807090cf1a449514417882e21264369287109a18e41df885d1092472c4308e87227e219a74fc5d910c53a562648f2a882f105c7954e938a524a4a014c5cf0051348e03280611a453a1e03380651cdf14e4735c5ef218d38f611a8cf89c6b014c94c4e1d8bba091c47d83350c5219f4340910e9c2718c484d4acd89223c2a2c6c6370c762b322c3c6290c4a18ac2c692b30b0d383695d8e0b8fbe180a479c5d723151bfe981849f0dfd1ab61a488f30d5a482a6d5c43b0fdd259646d896525b936060468fc89adf38d46c090e51b5503a67058d7501d235ba705c0db01ba3a826aacd7702e238a2372d0e306e1003e9d0800f0dc91b1604180891aa90266223843b08ee1b1404c4ddd810e020c0448d6c9b4f12a42538eac9b0f1a4499f4d5b8c5a354624c84970069352631c88629a8f175c4b044fb8d2235c429084fb0a39351631b913c9a870034231910e9a830a849cc4d3f8bae4ad269ec4eb245134ee266922e9a730794140823c9a6f06f49978cc49a6b41942664d338bba150412285c49a630cf41239014927b118c49e4d2f810a4002696c4a70de134ae0d9832b2729348607e8d0788be1202242c0bb019e1212682c5291b95333e667865086630d6c19d833099b73df487d802c99b3016c02e8dcc99af3b844978e7c8a7f14fc21585ca8b43168476e4ccd8bba1712662c03b01be01ba660c08704f21d8a65ad271143932c6349835b000d32be59c8ba118262bb40ff910d199932960fe8fe098e307fc1be4c6f8bae201a61fc52911e92e9e3258d7096570db499f499d863616420fdc2450a8207ea4cbc345133d25fe31885d522cd25c63188f4292c311c4304494b89d22ffa48ec62f1cd51a6e2ea869a921717bc870461f8bb2187a482c01b2379234e2ca8d0483bf19e42f7919b03be4c6242bc0dd10ad22b62398f449153118c216489d835e0bca44ac5cf139d224e2ea85d717511c962ea83c8855f039415787250389223e06b917490af10ec22386a4907336340e985208df70de43a887530e561ce437d4823974e13b453b481f86923b6217fc62905fd20760ff91d690330b141dd48158baa2bca409cb5114d206ec5954811849609aa407c5d51449201614382831cc91b1e3638a469007) (ReplayFast.packedGroup 6 0x150e14d81cf09991276926830e81ff3ddc25184950275005e14d801701fe3dd434983430cfa17744d48a171382275c9628a1a81ff0a6c00b85cb068618648bf8693093a1aac86a80ff073a0acc2a140ff8536005c30c86ab21aa131c23e85cb093a0d0c8bf88e32256150c1c180fe8d57172c24e8017098e186408f829b0c860d0c349867d0b9a013477e8265000e0e741af835d0cbe465c6d98cfb15762b445728ae9057649b230cc01705361864795869b870a44aa30cc29b039e1a4c0db83430cfa173425b86188b97005c14d83430b96124424a869b031a3a3c895469b8536005c1a1820f098e12dc349867d0b9a06dc30cc04d142e28545078631258d172e32183430d2619f42e58193009e0f1c13283ab0d36001a2e5c3431b0a072c30c81910a87190c34992111b1e486c2f985f70b96150c7b446198c86013c1e3861922551a6e1ae937c8b971a6c34444b18bf61a2a09dc13b0321083e7bb84a3092a124c1e3892f009e04ea00bc4b108fa0a6c1a186930cfa0dcc0b38017024e172c3258f251fce133465a8ef71be241bc64e8ef3041e360c21d8a0e841f0c0c77e82691c6e34941078e608b97005c24f84b10536133446b8b1c802f12c42e58623002d1a6e6398e8e8b9712c435585ca8c330d7475f45cb85360d0c2e5819103263b2499345cb853602841e388c31d7d12c614d8767142e0a6c34983430cfa235c25886230c92172c6e88f9f0bba20d42e6861909ba31cc79d845b085e120470d8033017a092c13581fd0dfd18660e786191c85172e30c932c89630d0c349867d0bba20d40e784b1093a18642e5892d223631cc22f8d5d273610ba30cc2650b770c3c68044b1a65a028475f933285370a6c4fe42f986ce44aa14dc4b105360be434791950b9a18642dd4671a45e385a30cc9c1141e18c434791950bba190c30c8a1302b21244672862d056e207230cc5dd0b9a0cfc026886d09ce3d9463787970f9618640a192510d36047c6d689d68c3318643388bfa8d370cfc0c89267031a096c8da46718c32135c60645bb809a30245f784eb166a18cc2dd44b196c20be64fe829b067e12c450b82f9249a091c14d83671e5a32d42ea8b2d14390be6258829b196a0be469d8e1685f312c423e89c1061a0a6c50b85d50c660cfc0b3804d143a44a49ac8d130cae07f410087f70e5619c431d8dad023e225c596821b10ba31d477e859b054234446f08ed7200a142c17c4671a4c62d92258c9c105360cfc83285dd0962192c160836724a238c49c644b1853625bc50984b10adb139c50744b18d2215b44b78a17096212dc348856d009a18cc3ae8f650f6e1f8434886710c463ba423392910c0119c602684a30d36047c6d68b668963013425892e30a5619c42738bf316be2fa42458d7a8ce3301c09a9230896318cc026912917fa30546038b67091612c214dc29b142e302c338868f13820aec78d85dd103b304c5cc8ae5103a2fc25ccc5d5009a2e62609cc0d103a2ba25ccc4eb079226a258ec4a3024e241a338c5d5009a2c745cf867109d62e62605cb610535300e26388b096c3131c3479211267236346834b3986da361a59bc64309f64842497ce35078d241e75f83c689a313947b0429b853632d4497864b16c2285c14d85d5120e047c268922f18e5134602684d116722872483c5d51eee128c50e8495120e2cdc2f78b2c96c30a6c2664b39a4f632a45d94b37809a49ec4678c0b09ca300a413cd13104e273a37fc6ff1a262e8460982bb23b52cb6026865724f61fdc3dd88db181a1394602499d809e0f1a497c29b061a32d426685a51db9241e34686851d1e19e4748926691df413413648a79c6237aa44bd1151bd51bfe59c9217166d13460268b39165a2cc4273927a88b3189c315899c85371a4414d82f50d121a2c2cd91470c960c347618edf1d9a11646f0813f1fce44540e381b488b327f42578b9b06922d8214dc3450d2223bc2d2831309a2238c14d864b06da116405b8907112e0ad420944598d221a1425084fa8537344476f82f306e2192434180d105360a441f08ee11cfa4c2c7528ecd08b224bc45344d18d2216941898edf0cfa23bc2e68347142e01346c286ff0c960db43428ead09f60c74231845f096e32bc6398ed10a4649ec0db84d11c9e2f1237fcd850dfd3ab661981cd2086034a477c0c1019a23ba748c1b324f91bfe813830d0dfe43c42cd8edf1dc237848378f85086a3b3473e84af125e2fe237fc6910d060a7c47782f28033006437f4d81803236026adc0191ab5354600c8d5089f7006427d481980322062367c0190d9d30ce00c8c328a77006429d4e89803244724b5c01912d5047600c811c801700640054e8180324de271dc01924f133f600c8cfc8a6b006429a4d8f8032363a70ec0192509386e00c93449c23006499a4e0b80324cda428c01910a11d1600c87449bab006493a4dcd80324bea6e0c019260d36fe00c930c9b77006497e4d15803249ba663c0191a29327600c9162877700641dd4c9580323a02649c01921d1073600c81cc81a700640694c9180323c3201ac0190069323600c8f08991706ec8f34c818556351a258c641096116ee3db87e10b7531e62c0910e8afb13c42be4b6389ba4b9c26f4aeb9e7a1642460c8c12235248686584de91df00640678f9f1865213647782188b7716ec6a346ed8556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17947ce4b298c7648c24d3cb29134d398603f8efd11c64af2594c63b0ca220043ac86691ad62ca465c8e6114864aa4740c50b23cd39869ac89c91c9f13ac4e14b298c7619443fb87bb11b626ca4d3c9a70c7619443fb87bb165219a48f98bd30b9e4cac5e7908b16492ca65ef908b165138ee4c28d45135538de1bd82a1045e09b47228e149c3b188c6b84df389da49ea014c473005137c62f182189bd7299c3db4437878610dc0144317862e324a6d9d215130d309664682432365053e09e813f022a053a549cc25152536be19e90649b4726648b28a068bf343242fc4d458c664dea34fc6330d3d1ab631b86ac896712ec259409581ae02520f0c60d03c1134625d84d097df173c6a241c381ce070a598c62517dd113619e844c8e2b00c438a47fb8d222cc2362c0850d890bc617887fa85b718c416d43598cd60d626c4c08b1d0125ee2e7897a8f4b068c3d2466f8baa3c4a203c5d3080d15fe147857e83c319bc0f04d8781ca4fea002c19d0009360e2ee93729993176466441c3833a070a396c66d0e5935ee7fb8e3a9ab749dc70e4d578c7a36ba5c5c5cf1715353e2748b3c88b3188c22c4d3d897a28d269dd24311b632a69209236953732a454d4d2598e610bc0678d07a1ee24a25f7c62b17de13722c5d1e90b1533f60678a8e996717dc6c74cb1893e18b244ec89d1ae132be6548aab09ce2a6a654c4e909de309a559d249156613bc6174c9d89d61c8a64dd2d9148530ce3248d5a982b19dc33c826c8bf30c7434890f10bf230ca5f6c4c50922368c63983b9085d2b1e31d8ac6952f2a5c2778bec9827304c60a8a54984b139454a4c1589ce2962609c4ef182313a45774af3970a13b45394a5d94ba13bc5794c0f96de13bc5394c0da1b20e6a605c10d0de5302623d86a09803117c3724bfd8c7218ec5ba4bfb9b12353c6ab8df297f319b43348adc97eb18dc5fa4a6d94da439c53347e58fca162a536ca6d09da13bc5b64bf79a7a2bc42768a548a4707242914a6d94da13ac5384ab3a4922aca52fcaf509de297a558c4ef15612fd631c863b16ed2fce2778a2690071884401443f883a10fa5f8c30f018d2fbe6958d70952f2a9c2738a9697db13a46114bbb977613ac5d44be9965213ac5924bc7877a370259ac5511669200e313880322352e869d18684844f457c1134b9f8c6e30725cdc53123860e9c92a4365877a0d925ccc6991e312d966a884da844f089c147826c86cb14c41e2836496c313a42778c24825b457c0964b5f933606ec5224b35893618b2599c3c50a692cc6325836f0d112cb631b862f24463c547a084b725ad2bae1dc8dc0912f1764275889690fb19b443e4a8f9db624a2546c4910c592a2e0a2924486cb323467e436386c60d940694a85874e494a367c6270d9e128a059c2c1016646c2541c053094529d61a391fc942f05cc38f431b88ba0c6a4a5cc911dd1043e272810e89f71a4427d492f8bae21b2213c4db1ba2109c21491d292570d9c79648dd89221c341e083b9006a33f429c87149187175c9634897993646da43ec669177d20e66df862c903b0cf49a347979506230c54346ff861e3b72376c42b0b85001e34c81cf000d17c62f8919f08c243822dccaeb21c115f6318916c86f344ac0d9892884073b240b0410f897615f200bc017040629d427684e9142a247c50940178b72005c0878a1706f2225c547863b1eaa177489f8a8c86f3043c46b89d68407207450b410f86f2080c795810f0ad71a3c8e383088407005c101898f142e1bfc65a892e8407005c0878379040615ac44b85b9942e2cb450e456b802e01345478a8b150a2a1c2ea8b3484071a440ad8838821f27f43cb837904062354321868f002e013443e88dd142e18c44c785d50b7212447bb86f3021e4c0c2b585271c4636441a392a123fa1bb22dcc5b9103921f61bc88b104051e5e1bc801704062b7c3cb8a171506207602689a90e4a27023cbc87d166d16e6276894a863f32342514203802e0de41018a170c620c7c5d08c0f0b722a3a18fca1706f2005c101831f165a207427684e917ea2ffc31c8f77023e4614599431f95122a1425d879684072b7c00b82030baa2d7c18f84e9180e2cc49bb8ae6863f17543188691009a1d7440387391f9e0c7c5d0892b180e051440f8b670c9613ee27d8684863f1754318804d100e3f3c90588630c2618e409a8b9b17f2051418f834705e92d7e56f804d151e2a145438b358c72230c431420395be005c0268a8b18222fdc6008639040613a44314b2d8baa0134591c863163b18e45084adf8d2212447bb90cd09b92b4608886f2950713a42778bea94eb005c4c7492f8c6201348948a1c9187139c54147978c620134547861922510de600b8797098e285c4c7804d06f22f1c59188c315bd0de64c786310baa1bfc94d8378918713b439245b98baa16e46c54797896e005c50b85d50f2e263c44bc4ef141d207653a84ed173d1e5e026927b1439186630c86ff89de13b45f64379809a1edc3a883791e3a0aac9cb46ab88e245ba30cca8909d62a0a2a1c68b035e32ca24ec6490bde1a3214dc0bf019e074a101c5d70baa2fba00bc29b002e080c14d80170a8612722e5c265032512761a186930cfa12742c2c58502f247822c2c5850945150e14d801706b644ac00b829b06861a4c33e8543093b49ac65882530939) (ReplayFast.packedGroup 6 0x3dce9ba85f29a733f1c69c4ebd80963ccc75e4f69948210745154f5788be1a2a761cec3137133d66618cf5045e33fa5f2c471135516e629985db0c9217bc7ab85b88873134421c8f028be717d42f980d2852f2f9496741f783ee0a5a7b3c69306be4cfa7b0c5ef1c8a4c6240ac5d710291c6624888030e312a767b08aad09ce2a727b0c4ef09d230a27a4cf4913e53d668b88218958f18e45634f57819623642ca8e4523452b760a2848b080d2b6e87a921925752b5e56b8add15b637c456943db85560f6a292cc910a493d2625d89ee9e8f0efc2d14ec3936212ec4d64be589ca13ac5774ab998ce2ae40dd8be49d333a5c6cf8de11cfa3a647614f4586c2057a032c4f100c93d0e2f785dd0dd93a46348882e9cdb4b2c3ae4e499ed617ea71bce91002d33f667e84da97d3118c34249a788e62fa221ac4c71e5508b61168435134d058e0b181b30d110d567248e6c807b00f41aa46ed9c6e023c2c086ed00693cb631c8637188d3ba68648f2c974f183c7744921974e1fec538836d21de248279dc4711e893cc6335866d13e13cb62c08a8c9e4b2a0c810458b9f7e162a78bd27f01a53c562958cc89e1b445449445798c1a15e267ec43319fa3882784c159092e10ac2704dc59b8a0fac65e480f8bae203a77dc4e91def13b46104ee98c6246625afcb5f14112ee6335866d17713b6e335866d17693b4613582750bba480a748c59b19cd3a1631d80609aa70fac6a94d1d89a63472232c46521c530367088c0c9cdb283c2388a149c9311cc2378a229c7f3cf48a388d89c7b391419280ca9c7738ec6794ced80aa0f1a65accb524e233b271dce7307d239da71bc5c50b8e02442c04ddf9fde449c1cd4cef9bbe477467782331c91377e7368e3d1c7d356606b80df1ab133de6ef8cf707ce33d26efc3eb07da3a0a67cccf91d0a0fa474542d99d82377c16c8e7a9c1702f406681d4800700ec01c80029a9f037c0e24ced949212e451b4ce79a223b5c1f48ecc99c7451c9084cdd84460bf2656c2930bf531ee3498c098c920c7460491731c1614921e6c3cd043130ce6738cdd19c5213e42784bd10892a4660b84e915212a665b08a98954b13ac27384ef15492e964e184e7138d29e625e8a308e371c6c2778d4e94ef29dc27784e714f129de5d284e914ed309631c813509d2139c5484b638ff6192c54a911b1242118c2178b630062057a54ac367174d29c6325911a94c313a42738a9493c7296c2748b00934f0a74343498994e213a45be48d38cd233b216dc6530fee1ce43dd82da90d7023c045916a8a1f11c42eb82190b82383c304850f04fe06747cd4865811e022c13948219dfa33ca40fc1fd19a51f962988c328e8b0d243fc47218ba631ea38dca6109ce2992305c349103e05a430547198c922cc4316443d8cd214ac7c8420d8b9e1eda012c20d13ca08340128d3d143618ec32987f70e561ce425b862f139e28a46d6811f1eee0efc51f8da7149908361068025087a276c25e83bf13ad10f610689db0c7244fc4f0434b9eee047c7fc420d841a009431d862f0ca61fdc1a5898726f6270a1a5c63b0ca61fdc3dd88db06960efc2098d450837287c25e8a0e8827264c25e898e869726646a28a24855317442e98a24841b0094106863b0ca620043ac87f50e661fdc39d872b0f761ce41a284b70c5e0aa41a5913f1d4a272a1a5c3450572481c6d681fd023e36142518f7711b60d2c2ef83c51caa104c4f689f10ba621b2209cc8d0c563094121820b224204da1a5ca25125e28ea154c63b0ca61fdc3dd927111b60efc64d420d868a18ec012820d1d4a44fc503420d940a12ec5004025869627941a58a0b136e18ec32887f50e661fdc395802513f20d2476889ce804b0cf41a589b70c7619443fb872b139e0d3452685df20ca18ec32887f70e56193c188834b141626dc01289cf069a29342ef920703fa20043ac86c703ae38da012c8650c76194440087590fea1ccc3fb87990e76059c20989f9057e0d2440f8ff1117a195401282df06ee3dcc106823d02120aa438c871b087a3ec47d28703145204c40a581c108363c0a209c63b0ca21fd439987f70e560d1443589cf1da20d341a38a4d077a0f143a282431ab50d360ff920686970d2c4ea865710021d644d186690c9e0c442e782ab2552119c1a689891be60dec65689de869b195c3fe86a90556173c30185e11d0e278c9548345069a27842ef90650826277c23989d6869b26ec29585d103fe1c821a5c9a70c7619443fb87e50b9e18ec32888010eb21fd439987fd0d521f243fb872b0e7219a4317834b0eba37cc1a6882105564aec301837706f617841a381731b5a219c4e648219c7626821a6c9c9136236b40b991e68697173c31d8669130e20944c2882123ce3b448db82ab2552142c073834d06963a4430147e58c5e26349bd89fe882716544698edd08260fdc3f24be988de2a524d3c9a717d2173c31d86510ffa1f241a285df1db64aec9549065077e3ba40648ef388e211cc5074ee9948a11cc50c4edb8bbe0d1431d906513624dc427589aa9da318ec90386a7045e4a2a5f4c9a717d23ab61a28ea58bbe41925f4c64f134e18ec32887f70e564dc45f48dad023e48e47bb8b29877e13324d3cb29134e18ec32888010eb21ff435487c9140e35ac4d982ab25761a441bb860314960d1c2f092a29d23)) (q (ReplayFast.packedGroup 6 0x299c38d87fb15be131454746e190062cc4546460b845e15820c2c60b030a4ddc46e8a670e361c645494185930a23743058041004a061431d86530fee20043958759069a2a8c10d8c7501de0a843708ab306ed2a8e113862f14c22e9a0c2c1851629261646e860b00822d6431d8b2522c20d3246ec60b0bb24d644c28a670e361c6446e49858bb2182c9ac8041004a089c327830b130a32e464f859d1d222a8a4c2c041004a019c589866d1be1182e4c28ac50c76010457086530fee1cec52a8025157a4834033860b15a5261656084ef13092b062ec82da95670d1c40e4aa38082193c4df81d7061a36cc63e42db8c5e0b6c307860d22d92a4e8a88b4291bb176446788dc8c3f0b045464579897e17642bc861e94c317545304a6b968613bc535491d923a183430b8ee494c3175c5a048dd97e6266a40cc4a31506406a2b7caa5152514f629e856e8f07139453045238d32148a38ac5d724b5083e1a2820e8b1b432446e4329a1920ca22b4c5d518e10ace1618818851303bc6c440d995a23dda020c8d70d26089c2b4834315460d6c14491430c9e010406c838305661a0c1b0816706e6133c97690c90e2a047465984450b3a3b7c7148ed7033a141437181c285132a8c020856906861a4c3278df9051217dc5638e108513089c2b483430c9e37e455180410d060d6c1b0859d1b721e0c1448d8f0be6117c6b58bb71ba23e342c6478386be4bb42fd860588c631ca020c56906862a8c1ad80410c0a450c34980d88e2b0d6c1b083431c220234045930120a9036678d826501b2063a302c69311f20104551835b044e15a452f8bb71ad6193c2ce86cb0b760c3c2c6d1d90b190a261a181cb0f06027c98080d983260434747404195460d6c1b082270ad21a4c32792ed0e2a050455988f922860e0c0b3859d0d96181466c8e291ca639f47708de11c363c641448199088a094c1328e971aee021c02080d920392ace34988f9044e15a43278aa306c20d7c1ad8ab325da0d1c2ce86cb17ea24a40a18acb0ca61fdc3fe873b0d522b5c4918ac315812b2e18791d8958f0d0c0e5830f07392ace97681cf106a446c49686231922136c5598427085e4d7c159803310212a8e32782270ad21a4c2dc8aa3254e17846b582a10d1218d42b04aa38ad2297e2ee8f5a8b1b0a5c2c6886294bb49044314815a402438a2b4c8d706821a4c113856914ba2fdc40a8a5f15462b1c37b8bf8954720545fb83410d260d6c5cf8aa3159e19a4563cac710c52a8e40a8bf70c760b6a52fcbf7044e2b2c65c866d0cd22b640338b1094bb15a452e81850ad2297453392ed12e2273a52ec227155e29749768d6b10fa2ff44314a5d86821a4c1ad8b9f1ad60d6c55786930c5e2934334886319721edc31a8b8516de1f847ac4569844e2a8c40a8a5d0ad24ba45fc8ac710c644fc52f45698c9e0d6c1ec92a705422b1c2b44a5d902a29745658b650c763fb456c4aa39546061458b4ba7a2ce2c7a58bcb1715464ba46914aa3844e2d945fe869325d235ac43e886315462a5a5b2c3410d26193c1ad83d905422d942f08b9f1ad62ff42b04b9f848e37d25b2c35b254d2ca638c8a9687b30c3c1ec4af58bde219a559c835084e3c5a558c00d1a8610b2551c49117da33f254dcd6b10c52a6632b8a8b8ffe1ed42e04a47a302291a543c5e1103907860f08ba710c5250646d8af48b730d0c1878396844f3e3c1138f7d0b72193c1e283bd1b7e1934298831319ba0d9217fcdcd16c9089e1df822705fe3e3c327834524e60f141de83450bbe168c8a28d348d8f0ef41e290c91b7e1c5429a8a8c844f3ab417f421f843e089a04cc0dd0131184647992b50bc2250217fc2ff0c2218661df92708c230bfc3638c6d0b721a445b191c71e620efc3088c4110c618e45cf46118c5e186432986110c7218dc09a8aa317622a2c62646198c5e1ce4602886d150d0bfe3638c6d1f1e193c32b8a9905fe18645948d2485ff2a6432b86c718da3e3c2dc864f05fe186630c8ab085ff0b0432582ff151918663fe86a90fee1f341df861895331b1c63685b90d222d8c8e38bb724f630941df8a988d8f31b47ca4619953618640eb847d15661b1c93d846f18fd2ac694e862f0cae49ec55887f6953719a454d927a85ff339471882fe95632ac454942ff86260bfa34fc48b0d3d3e5e6618cf519d51496262852485ff189c17f4f958b9e175c5144d2598e63ddc1d48d249f230074093813a9f1f235c2dc456f858615ba69acd351b8137562758954975b173c5d64249849237525e3c3c5178d3e36327830e9f1313ac4314bad8bae2eb25ccc5df17313d6e3498f189be32c5c43148d391a6273a561cabd139e37c456145b98bbe3d542dc4efb8d5225825aac5d716a9310654884bd0f2d2a1e54384bd153d301639c87f70c5e21b49bd8c05097a3102558d29d1df61eda54dc43715612a66328873921f21e5c7ad8a9b15324a245484f5b8c5e13bc49780611552178c55542af84fa0dd4157406780ce360a30cc04d0c3249ea2dcc0251f1235fc71e85b89cd714cc7ad8e6a9f1718346f24f89804a31b66bf864f1e8d23be20c8c6c843f457c10f88ee9eb715cc79188d898db178446c4a7ba73a3d6c8ec482394f6208a26acc4b18b631b426a8c3691bf18e446f4f87816e030c15a938a9efb023c04580b701864dfa7bdc5ef0195) (ReplayFast.packedGroup 6 0x2e3e3478f0496cf00949278bee96cb1a3c78d4b638ac62ac2013c0270fd12d660688e028aeb2a4c1028226842718b40c8c2431525018e1f48002806f2d8c2cb803703ae0a6c8289338806f2d8c2cb803716b218ac24d8191158e018c64a8137041d06465b18597006e124c1e3803716c6165c24d80550c46083c1a2826b04ea064419686771c62199418482130aea388a5b1c49b11a900de5ac849b0926188c31389110b26495424a862b0cc219dc01b8e5e96b3188c05b80c10036164c9c2401b803600ac1048f7c96a30c743fd8b3901a52d0e3488de88fe7081c10280348b0f040c3f94003800601c2172c62d1e7e04644b5407581be01d2056c29d238a02b42ba82e50b0d09ee02f8089089e1d8a117c27b045e340a59fc593269d2cee16880249653342468784d319a12c7e62f8b8304222c2258dc5d51cd92c5e19e869306b62e7a58ac8fb0c520032589cf85171e2d9c5bd83cf06820c2c2d18ecc962307f43964ae1817a02ec1b84adf8ae6451a06dc0db19812b666698ad783fa089a569c32b22452b4636e875f095e11549cf82fa907f20fc5688ad3045e33d42548cbc95a733ac2548cba95a3330c11a823323c92af60d7912a87630ec45d0483f957a12a46de883f197d2b3e6e98a2e9597210c26e45b58b6a3cf47374ac781a240923c5c3b723a50d4e1a980cd0f152b167228da904d52b0e1db842c871301fc07b838885230a447114abd99ea391a55bc6cb1b72388a27cc4f924210bf631182fc956739cc22a8e7a954b18e48c946638b26198a29ec2430a792a8e139806304e92a86724921095134c749888e22934f269c5444a999ade37ba549c3c519192a3e70287e10efe184253bc64b0a9e29da38ac66b09e21c52545c639168d29f6651916e83d316b4457412d83d204b253bc3c5093629ae1de883894d30cf49284a5b89de390252ac4ed09ca052a4f1c1ff2355204e40989bc931318ac16182c51506128c5758128828b0514491467b8cee19ec1ce49638cda19a44fc42fd8c4e18ac17e491d88de489a409c66d0b51201e16089628f9700a43ef8d568adf2a942b787831ded02ce32583670165055e12281568edb090c923475381423e42342c5e119910ca68148de082af055c19445898b2210042c444278c46109a2ddc4cd0b4116e632783430d2648fa168c1850686193c02081fd0d2616ec2dc8f5b04ce173434284b701fe047c16892808d0b195c3fb87bb0a9916e6349834306b616e41268df48b7701040c2864f1eb609842dd4563806641722aec71f0aba248a287c7ff0f6a1ff435487f70ef63934287441d9d6639143b044138a52158a144c98909da0a221f7c9e309da48d2144c4e514dd06162a28185042f010c0f0c1fd26c906160c28a67008607f453081e0830b010c0fe821714c206140f042178baa010c0fe921714d607820c2c7190e35010e1138185144a175c0c2822700862abc20e863910c619a45268227030a010402185d7155e0a241f7841d0c72218c336866b0ea61db410b8413189d085e1138041030a010c55782890bae0fbc10b8753083a18e4431866d0eda247408f8f77096e1a1411381850086290a3b6ca5514f9107611381850bae01040218aaf05120fbc5508753188a06ec8f38afa842f085c5a343ef97a62f7c7a6866d0cd22e5c5f182df85820d9c4b14289830a089c0218a9305120b7c1f7866b189e2a9c209c1bb14ed0fbe113818517fa2abc97b42df85be0a241138041030a2ff40218aaf0bae193c1f7830d03ae368c63e43ef8c5e1d7499590f91eca48b45c242df8512089c02081850086085e5a88813151e12ec5454043830a089c02182df042e2d8c54b421785be010c10b85d71a920fba10bc185044e085c95f43ef8bae0614113862f189219a440388630f96183c20e42df8086061411382df042e2a5a16fc227030a2a4c02185d70ea628c431c8863042e295476d42178c961b82021c043044e06142eb84ef05be32e43358a3b044e06145fe80410ca61ff43b685d7004a085c144869114b6047c41784911eee4e3c25b8a4b07de005a16fc185044e2782144c227030a28c210bc04309de089c0208185004a175c58d8227030a32e4335866d1696085c5904043844e06145498bfd0bae29a45508043152e12445948ab70ca6296c3fe811f0eda4e3c00b841307dd010e0c2822714e62ff4020802509fa175c0218a7d030a089c65c866b154e085e598828880870ae4317866d0e5a0d2410b87b7251e010c1d680e50e6a40a416f4a93844e01040c28a06951f2d1c1c98b5094b706141139261181e247252ac2c11309200e34884ac8d0b06ec54c44ad8ff6192c2f98684830b06145478a5b151e2954401818514ce2cfc03389cf0cd212b23a9c62f0ea21d4c7c587b6951f089c6b5806714ab200c0c285d514aa296e9ac8bf705b5295658f8a67167e19b4256cf4d167506160c28a95100617540c284ad26b2295432586e118220b6a256cb1f0cda192c3708b3b0e363522144c21b1b0623ec4b18c75051200740d981611a8610a4256498592c63de463a4803900606142ec8ac109d613bc033898514ce4d6452d498589ce261253bc4bb153126165b18135227e32ba20ec64b0d222d8c09a841d241d200e2ec818510064d6456084ef09ce2fdc32586e114b1237653b86e11045200e0c282271582))) (q (q (ReplayFast.packedGroup 6 0x39ec23880bb017a02fc04a8e770a0a38546498d6101e633cc01c805901f2399c2808e7908960ffc06a87ef0d823f0c35a84a70e9a00f415286a509e60f542ad85550816167a000ce7b000239cc0048d61009638540798015013239d200ac05701f2399c0798cf30106017c04a8e7708960ffc06a80bf01760e7c73283a9233a09e421785a7002a3f1438e86c9231a068c6e193ed1bed005613c83a900be08f488b81dd002a38e44b5849901e2036c0d181a71bee044c6e140f19f861ad41e884a7095e3bfc039d0071b85012e02b808300be025473b844b07fe035405f819d00e600143b186c90f0a016c7e2847719e610ec07a8e751cce012c73e840f01e101ce02b80951cee112c1ff81db19e603d4733827d04f239c473280730f121e1c7e18773073e39d41d0843b03c60bac21084af1bee133c6e1832d02c90e7e1d4893c80e70ffc04a8e7701aa11dc21d8e7d00e639d20edc19d012a39dc22583ff01aa02fc02d87890f4e11dc21d81db1ce9015e04a8e7708960ffc06a8e7f00ae399c07a8cf3073e39d421d847700b61e221cfce7f00ae399c07c8e15033a03d467980951cee112c05f805b0f4e076e27b80b1899e467202dc3ff0d6a1d3a02bc0950bfe39da004c0011ce639ec04a8e7701de399c00480570bfe39fa02bce7b1cea0e840768e15033a03bc73380eb19e6017c04a8e7708960ffc06a80bf017a015c732827919821a8c7e1855b07a217ec73e84a5211a39e4205801680af39d40768e1501de399c0758cf3012a39dc02b8257007b33cc493803d1c71015e1d0808900be025473b844b07fe02fc05d80bd0d621d7c6c3901f07a239c42ad84af0bf6370c34185bd00ad00260768e15033a03bc733805f012a39dc22580d500121ac435a875f1982016c2ff8e65073e24f473f400981da38540ce80ef1cce017c04a8e77089603542ff8e7d1cfe01cc7328cc100123f0c02d4073927a35e42b883b6801303b470a80eb19e60ffc0048d1a80b70ffc04a8e7701de399c2ff8e7f089635740768e15033a03ac67980bf01760f443f884af0ab6370c6bc8e650f1a1ea427b84cf076a10b431680310c960502000ce7b000201cc73a80b11ac203bc02d8e66816339ec00080731cea0ebc0588cf301ea399c13f82791cfe24f473240b180e639d405880951cee112c20186b103b6425c791440387fe1d3a039c0951cee112c1ff84030f121ad40398e6701de03d46088d60894f4c243a6440387fe025473b80d508ee10ec6b080ef1cce01ce13f84028003025473b80011ac203bc73385ff0805016e04a8e770bfe39fc7ef8e7c8003025473b8e7b08960ffc06a80bf010600046e1805b034e1dc436887850f5a11dc21d8e751e46133c27a84a71c0639e2000c0951cee39ec22580d5017e02f405b80011c2a03cca118cf31cce016403985bf9a5e38c46fb44039cfe0a3473e407380720ffc04a8e7701aa1ac403985ff26120a3473f409999e600e404a8e7707fe0262000c083012a39dc73d844b07fe16fc00280010806026473a440380b233cc79e84031cf916fe1ff80951cee0354358878508ee10ec73a8f3d07f63eb467943ff812a39dc05f83e507fe39e41f390711ce50ffe1ff80bf1c05115e2ff8e6687ff0f9404a93311c7503c61d4893d085e0f1c73285a70aaa445c71c409581aa03f407880fb01ee399c6b08e1519e6020c01c805908ae39fc04a81f500e2223c71c83e5181e0ffc9848d0d0b7e39cc620855519961afc2d28e6517ea09e473a844f0d9116fe22b8e7f01fa399c07b8cf301e2358404a888f261200e406a807107ca2b7a04ac4571cfe03dc67980fb1c2a03c46b0809507fe39e462f8c2487ff0fac73e828d1ce5025607d8e15181e115c73f80f701fa399c06a8c4d012a1ad467980591eba16fc7328ab31981025679e83af0d721c9c35986bf08ae39fc07b8cf301f638540788d6101fa399c1ff847b261624f473280950f1e059c1b99396989b39d46268c7d9faa39ca626cc4d1cf21ac43af81e318e3129473d4c4d989a39d46388e7a989b03c46b080fb1c2a317c6ca9443189931c607d8e15181e035407e8e6701e2358407b8cf318be365435b87030d62016405d814d04fa09e47388e6518e206fc0b3816b1bee04348a64c7181fa0a9c7334c5f8d661afc72b4c4d9ce602ec3588e7b15a23ef46e14c118e9e33ca22bc0fd1cce09fc07b8cf300b203c46b08039010603ec70a80d51faa39cc22b8c111cf20fac68d86b1181e1dc2608cfd51ce6115c07e8e6704fe03dc679805901e2358404180fb1c2a035460886c90d7e310672b8c2589423652608c0fb1c2a303e0cb81990a5f37dc7188dc28a0f303c28585070a5d303e3398d7d0a1240f2602cd51261e00d2137c65f1d55055e2ee834504ea09bc0508156974319143304215842a2e8467d4be79b2632dc1188d9897873dcc2fd4b91804a2f9c5c8834917852fe62eb8f3a8abb0d1c6ad453f82b214fa1d6c6330cda175c63783ad0cea3f3c0db87310ab92fde319916697eb3c7c836847d20de3b24809897c97e7037c7ce42339d163ac41198d1e907f20fc6774bed89962cda5dbc6371d26482a5d8ccf719f12e9e3178ba68ccf19143334ba78cea48844314137856e04da331c6450cc5019e4628066853b14c42c9864524aa3764068829d1e9e41d25d0cac71959) (ReplayFast.packedGroup 6 0x11473d40698be631e2022c0691cee01d46b08e79083200f46ca850100ee041c09c817b1c2a06741d480e703821c047d88791091e370c0d8811301e20464048800101a60114217413980ea358420c80691cee346403b410780ea358420c80691cee01dc0b38d1880ef33cc0718106808b169c13b8045006a09040ee8d331cca08f4978807680eb01d40b28e1480eb106403a81391cf501d603a816b80024f2203ac03d10e639cc73c803d1b2a39dc031816702d6370c73d85010892069c03a416b9e7224dc79a4165807a36540b8887300c504e667980d7020d04c601e8114820f39e473a803d1b2a33cc01d80eb1cee0fb403886b70f26041c08cc5011cea118473984a50981041e01e80f59eee4672075c001020e39f204dcdcd0b85018e01e8d95013639dc01e8d95007e018c73c80eb01e203d467986d50e9d03d600093c901e904567bb8f2281eb39dc0318e7901d603c401e8d95007e39cc09086db0f2a39ec2528501098103c61f381391ce503ae73b80dd007a365401f8e7508763baa031ce7701ba00f46ca803f210a33cc0318e75202244ba031d08519e639dc06e803d1b2a00fc04980951ce61b5403140e5824200f46ca809b82060414297409587ee3cf203dc16702e21d1c6b0407785260a7c7338e7101ca411203ac10307e101a601e887280af00f46ca810508aa12943d284cf1e3d012e5688e7a807b015c73b803d1ce6128473c8f2119e60fac02b8e771e4233cc02587471ac200f4739874f0d6e1e4c2508e79012a13f463884c080af00f4739806919e6128473c83e700ae03ac6b040699ce6128473c83e718e2014e508840f1cf900f60298001007a01a4679403d807a3f5473b403d80ae35841d38075087639d4230803c80eb128473c83ed1ffd01a61fd807a80af000411f804b809635840c18e1502fe37dc0cb818902ce025402b8fd500d201ce7908cf280d339cc27e80df03821c0438186b500d238e48ea81f507d6399c73c8265091901a612f82571cce3994559878c80af012c6b081831c2a05fc6fb8197010a059c04a84fd1cee039c0e087010d6a01a4739805f08923e7402b8cf31c7601d48ea82a50135015e73b80691ce611240258d610306385404a84fd02ce039c00080571cf20f9c03b4069800201a49e48cf280d3012c6b081831c2a05fc6fb8197012a13f40b38e7701ce070438086b5031201a4039807523aa38e4134910504be4c2c1fc90aa80e7045473b404b812a059c27e804b19e601cc70a80f51cee03c408ac3ed022903c606b874f01e21ada07ac04b19e603d408ac4a11cf103d60b38fd51ce60fac40640738096059c04a8179038e073c6fb8073033e03d428c8e7b1cf234b436f86eb2206133c2698f1f1ce903d667980d700b2020c73b8e7d022a03d422484471ce639d41fc8f3c822b39dc67980d70d7a1ac4897874f1cea0f9479e8e3a81eb067c36e86e90ee23e8c0a48277069e0b5418a83711ce1012e0258f21012a015c0db851e80ef03d403b8dc281eb06641bf84a900261bf2078c703181e0702009c75f0dba0f440098130813738e412f8e66812b025473b84a11cf203c407a8a15012a39dc250809b1cf103d600083ed1cfa3ca467940f19cfa0f942508e79012a39dc20783f919e639cc0758d61060638542868c71145d03ae638874f0d6e1e4c260809b8a0239ea04ac001012a116c241409588fa102467983e500020fd473984a11cf239d473d83a1094a0bdc04a8e150606358204ac3eb012902661f584a9012b4d843a7405b890a0752025cfd11c29011e2bb8e7c8073102c73e4009a17a370a000c0091ac203ac679805901de399c73d80471c2a067404a8e770a0a00e4225800107fe035405d804b1cca095c4938075055e1ac435b8e710e062b4c0e28df7054e34ba025c059033a1414225878d19821c0c35a81c5055601d2004ce7b008e385404a8e770a0a112c1ff80d5009611dc3c386bf0136016c6ca80471c2a00e405d816702d6002202dc0951cee39ec0238e150a0a112c1ff80d5007e05c402592d5012d012e01c80951cee02fc21d804a808f011c36080bb017a02fc6498d6101e633cc01c80951cee36ac025d19d1ce9011e05d80bd017e324c6b080f300b633ca01cc4cf1252012c0b380951cee39ec225800101760464695815f1ce20cbc0d48e650072358407580ef01da33cc7338e150f1a14141ba87031a9d00e6000804b02ce34ac73881190176057c1978e651cf606a404a8e770896035401c8e6701ea33cc02c805b27f100e6000804b02ce046405d815f065e39940438d2b1ce2201473d81a9054200e467980f31c2a05c40238d948073025473b8e7b0896000431486250c560ffc0348059007250d442b892705ca39d2025c04b1ac2026470a80f319e60ffc40640db822a42f204cce7b033a025473b850501aa070473d819d012a39dc282844b0dc5012e04a8e771cf6112c00080d501d603bc0768cf31cce385402c804b05e239c41ba827d038616fc37e404b812a39dc73d80ed1c2a14140778e6701d60ffc06a80bf1b860dfc38086fd0d6a2b440258e730bfe42cc2b98e7e808f011c5974057881a238a025ccf307fe1d3c03a8d6101de4c2a01ecf4f002b0fe473e400984ba37da000c0951cee02fc73d80010a0239e40048e731cfa100456f83e108b215da004c0951cee)) (q (ReplayFast.packedGroup 6 0x81c92e842b006901ee275927a80f3084400040778c72271203ac9c309d6446c4e440739b66479c4d0407185562682031c9c31902268202fc05509920f1a02cc0a104e1015e3e492ba80a717541558725254218546e5404f83fa476a025c5d503fe0f2430b91da808f178c1558e0c808b0fe47c2403d8556141a01cc1cd002b446c14f8d7080274e8c9be92b6801333ec1fe8eb91a5208d473140059d1a3be42af8eec8003000c00a8000800700041d38f4f24a63e140028e150012000c06d905b05fa011a001c0011cf63f5473b8e7f088a156c6e180030072115a001c01319e6038c73f80031cea0224732888d050a46343d58dc8807339ec6e181a7002633cc0718e7f019e034402c80051c2a000c73a8089007a365401c86b10d6a1b7437490730b0e39c416a838701520dc41ca8df6807339ec6e181a7002633cc071803d1b2a00ec02c80051c2a33a401c8e71051611bc1288d171ac100e606890b4802705ac000c0450072001470a8013035a000c73a8001217a015c00e811703aa37dc73d84e30a323ccc2698e3b098a284a01cc0051c2a004c0d680031cea00f46ca8167007233cc01d80450012015c09f8df70096146473d8e771c76068c26980e30a21012e0028e150002235c0ec4045800a385400981ad007a04fc17e84a28073001470a90bf002739cc6e1804b0072004c01e8d951b86000c73a8e73000a385402781e3008a1b7c3b986bf0eee133c73d84d31bee014c0b3817b1ac200fc04e4053800a38540d583e500f20582022ce731b8600f46ca81030089013e01e8d9502061d947a580448073370c73980031cea00f46ca8cf30076013c029803903c5014e027803d1b2a33cc0098dc30206000c73a8e730742113c0028e15011238ec1f58e791cfa0ce473f8e7b034e0bec36f86e70ee61da421183d7111a17ac7d780e101ae018c733404f9b8639cc025c4af1cf500e63b287691e961aec05293208027370c01c8e771ce6004c6b08e7b034e001470a804b19e63cbc73c84a9081200f46ca80031cea113c02f800126423ec473e90d31cce1204754845f1cfd012e0018e750096026473c404b800a013c70a40139b8600e473b80031cea39cc22780051c2a00f46ca874702f637dc0cf804b1cce3c84679803b01c2004c73c804f880a4312009c3eb095201c400986b080971d1c13281868073000c73a80051c2a10ec6b0804f0e121c140b38df7033e00f46ca8103000639d401c86df0dd6052c2698e7a807300f46ca8103008a39ca002c0730096358401c800500b22082002ce7b00e639dc28280e7000639d4228819d011200f46ca8053000a1d8c3648f9d0dfa3ec47e2816702d205cc0e28df700ea01cc0258d61009e39dc0018e7b007a36546438c89074e01ec6e1848f00ee39e473f8e030bfe17f40678e671e3a432c12882630ab901ee039804b1ac2013c04581132162435c01a8d7b062a0cb40ee8ffd1cc9014e01c80531b86025403a8a851cfe09fc03d8e6680eb00e4039804b1ac239cc03a8efd1c7501d60018e7507421ad47e180731cee039c01e8d951e4e01d46748cf2812b01cc0258d61009e022c73d8e770a0a039c0ce8003007a365438081c1038a059c0b482a71bee399c128825f022642c417f91b309b5014e13b80731cf639dc28280e7033a00040298e6700f639fc03b8fb10e023e6203bc03d1b2a040c01c80771cf501ee039804b1ac20a141288e6480a701cc73b85ff00a639fa03bc2fb150a39ca029c03d1b2a040c73d80731cee1414073819d054e39f40e2828d0e0239cc7d882fa807300e400a8e7280730f94039804b1ac239ec73b819d000639d400083a1007239e42528f270eca1c0c0298e6880eb39ec25290851cf101ce73d819d007a365403a807b1b86025477a8fb11e961c0435b807304ee029c0df83731e4233cc03b8cc4812b12bc63e407b9e4201ec6fb81b7012a01ce0018e7500e63c84679805907ca01d473d8451033a02245f984fd08f9025608981b1011a00f4000827701a6117c73f827f05160a147338e711cca42dc8a7834304a2064a03dccf301be00f46ca805900ea000c73a8e7b08a2067404484d31a6e06f47d286e90d9a1bf413b81bf06e601de15190b71ccd01ce03a80771bee023403d81b100e6000c73a8e7b08a2067401e8d950002016401d80df00e21ac435b875f0eb6053438182770382034c22f845d1cfe39cc1d081e31f6a13c42f5842480f739ec01e8d951b863c84679803b01be01c43588ad118f901de73d80031cea00f46ca84d30fae01ca03ac03d00f63652031c2511ac1014e0b38de2809700f46ca817100c5011617d8e7a801300f46ca810102060022001c045007a36540298d61012a39cc0758e7700c603740b8816f1c2a37dc7978cf31c76000c35880570096370a02bc1132179014e022803d1b2a000402780a302ce014c679803b00ae0f942028e7701c601c43598f9301c9015e0278001014601143778f0500ae39dc22d851708fd015e000804f01460ea4377803d1b2a014c679803b02ce011404a8e7301220fa407180710d663e4c09081010206041401a8dc31bee45140d88a770281014e02780010f46011601e81151cf639e473984a5008a00f44398e7701e2014a022ce7b008a37dc03a8d611cf2106400080771cee116c0988e730e8e059c9ab8056808b) (q (ReplayFast.packedGroup 6 0x50c58a40e58c66009a06dc063099213145248011146e13c4520802712de27ec03dc66d0c6631cc20c88af1455004603184c9098a292425b899f156a0efc527863100f612444948c730286106406d8a530bba3d54515936d141a075c0dd817517f2047c0088c7e81b717543188669130617842f18a510c92438c3468a75141901ee03184c91482018c26484c5149228dc27883bf149e175431884b70cd62ad49b68fc080c7131403183bf148645449b14063896e018c03d83bf01b5038666989da812b1a4c04a40db8cae1fdc39580271fc24d944fa8cd305be278203dc4b70cae07f43fb87ff0f6a01ec1138a31004e12dc3178a25101e010c27585c10e2a2fdc7f581b714760e8c4fa407b83fa1754031807b096e036c8a88a3313ee19b49958a2681b717543fe86a901e20384072852901b5039663a82a112c2289a070cc75054225844ff40db804e20043ac85d518ea261415082b70a0e12d459640ab8bae327203dc063077e01ec29c84b70bde192406d80ab0b11036e03180db068e127206dc0270baa192403185390bde162410584b700f618e432887f50e661fdc3cc928b01c2036c24e40e1804e0b440c289d913aa21741a284eb075a274a06dc649004e14e417784ab151a4d6420c8f03135d02ae10580270c7219443fa8733093a0d1c94589e126a2281c0dc89b280f7018c29c84b70bde009c50f84eb0bae195c3fb8bf7221e27ba031c4b700c6287c51a85cf0cd201ea031c4b70c7219443fb87fd0fea1cac39d87cd0f921aa403180ab01c2009c06d867309ca13b4300860308d611d427f8a291112211c513899124d200b41e1852d03f2124413c84190eee159470b84e10eea1de44f681431fae1b4415d892306a208bc16640db896e018c0558f9501b5038625b8063015628a42f18a2681b73d343348a28815718e432887fd0d52175c2758471043213442f0802701560dcc7a6802521b6258a055c4eb0fee175c5fb80ab147e282c42489f881571ff435482190fee178c6a2885f01b5018e25b863900c619443fe86a90432178427585d70c92228c346802506ce258c87c40638c720efc0314075820e0092031c4b70ca21fdc3dd8a251452009c84589aa80c3290c4fa8a2509d61cb2013c02700c6272a013c06113a2190c01389111ec601d44e0847d06aa27146719111139901d64888074804f01844e880270b32164c89589cd13420d6c1b389bb00070c2455b82110005009e2aa89c300c227442cc89c108de164c05580e5068e009c1ae8ab706c20d7c4e689c11342190c4e28ce3079e1b9474183191a423e5a013c9a10bae26fc01380e081cb270c03089d10aaa02ac2cc89c10b2627342eb8e230bc2271431e812b0f8e1f8c0708219137e492c4e440ab8b2627344d08211137602ac1ae912a815726842c989cd042226ec10585991382190c2eb8831137e03843f187e90ed61d643fc8347138a338c1e293e9077a0f3c7808dbf1f2e27241828ff5021501de34991ce80eb19142c98f630b2627144e489c3138248442fb92c1139e191441880ab138e0de42988a8d078a0ef45cd8e21125234540f98c05272901c62c98ba080c7018c4e88075022601c2039c67512aa1d64233837b036e3ada038c06313a21a3c32189c900e644cc4e4806313a21a3c32185d50c6212dc03881670992270c1aa89c1138a13ac40980771c1e13c44b789c680ef13ac2ea87af0f621ecc3dd877b0ed61aa42a684430b5e0fca038c06313a2175431880e51392261c0eb89bf1b6612dc23988ad19060e2c63f406380ee193c03182d10baa4d446e389cd0bc2268431b92170c162eda031c9c313a217544df8101139a018c31b89c908e201c494f41018202272427589d10baa0b6a080ce910201044e03189cd13864b6c4e0891f138e2e943358631137e4bfc4d040638a521a444e1806313a2040431b81230bba07f478d804280c7044c4e086911062190c26586650612018c256847b1685044e4df89c30bb230fc3dd87e101c311bc038860880eb151407089c280c7273c031852b1062270c90885e119922fb44e040739c9e13f403189cf05be17744de866d09fa26fc34786310baa1edc3a88f1b00e5018e4e4864b0c6219a42e881130bc2371c03a89bf0f6e1f8403141139392393c4e485d10cd218c43db87e10432270a083c313016504064e8807780ee348a078d35b05a1038e75a904a81c3038407189ca81c3272c4d080f111ae26ec07089bd057e190c2ec8631138a190408089c925d2131c3b38819139e122421e4101938226f433686930bb218c427585a881c320c40708bed139103863498f81139a14a432184eb079a1784343834701c103c64e585d913a20b4402081fd242e27349a889cf0a5601dc78940e381c603ae325925e81c726ec16889d101c62682072c4c91381038e1ad8e230bc2176434980e3139a3e0418089c11e2a273a071c503221647e2070c9bd12fe1cd42c189a081bb1f7c95d406180c2059c75689c50c72270c2eb882d13924a0432880db0ffa01c477d4061877e270c4c384ef138a18e42eb864f0c5e27042378aa5097a1fdc3fe806122ce1aa42f089bd0c120a8403889bf1b8e0f6206dc4eb0a1d035e3218f6281533da452940a780aa1562052cd5f1ace08c4655409da04e1a2204ccfe7254a053a04ac5db220d0036299800d040a) (ReplayFast.packedGroup 6 0xaac09b8a0f0bae045c8328a14826f04dc0a3c5d7141d04de1a2898f02a6002450d89fd0556009c16f89eb0c6601346c58a15000e131c3cb807280130024074d17b002d002600b800902a627f415585cf02e601342c98a190bc6180c3f087e90e561d64013863323ce1edc074833d068a27ac50b898e81d303a40b9400982a627f415585cf02e6169c0c18a190a5a178c30187e10fc61cac3e687c70b624aec11c89d70c8e009c0a38017068e4cc400481fd1fc20b3409b89ea8013177c9a782150c4e15fc0044183802e21148a2818306ca0c220c1cc8502e505e60ff802682eb07fc0a94173943a01340b985cf164505ce0b9856d142505ce0038a1509d6283a0b5cad7174d05a63dd81ff1ebd059623485911f7e08946ec93aa82c3058444d814e82c3001c27388a1029d057e1b691c082b71a14908415382a602ac4d584eb09ce26c448f89ae815702ac008815f000e1332055c15b0156009c4d989b9136e0d2c0afc153135e139c4d5415b9372054c3398027015626cc68981fd0bba054c4d5804309d60d1483289b082a702ac4d989ab0bb2054c16d89b882a71a3c05589b313561764013815b136a3e044d48971136e177442e80f71c0a2692055c3bf0156054c4dc862f135a26a45528739000e26bc49789aa82a7054c055c0ab171e02ac4d889ad02be24444d48473004e18cc1ac89af1356058414189b682c302ac48889a9136211cc0138633135a0d644d7866903d1057e2eb89aa81573b0c4dc80271362089c0fe80ab1355056e0a989b117ca4a5c05741539056053e32184c709f5053633b8aa32645052e0fe8ba6801b4dd40064059868a01620a0cd97158904e61a28752826714c459f413183662b4a096c08f049104ae735876081af164c06b412395da048c0fe8227002d048e55d8aed15ca013409185d7174d048e57284eb09ce2b9c0038ae88233164c08c8531269d04661de829c822f11c46ea41159b4a0582088cb0f171103de2eb86a90efe1efc47a85270c2103ce2ee8b6481d31a3c4bb400d801a019a065cac7213d02d60fe8042807317640ff92130699007640f8c6c802b164c966400b981625f2003c00b0e32001a005c0070d2220bc2fc800b0c5602d2005cc73000e17e4348882f0c921e2a003c91f0072002c496801d0d22001c32580150bf631cc37085b71e35001e0038db90071001e005892d267a001c20885a2800f002c4968691000e4d0405d906d18e5001e003830d00721784005892d003a4cf425b90c9023a032c64880d301ee4c2c4d189b913523a144d540cb8072002c49680150bea188c05acf5d09b500e6348868b14e2001c88d862309ba444c310921100720c3426d8de70d96335c5288ccd004900e601c9211001624b499e84110b3500e653880070d221a2c88d862309ba444c26d800b125a00740658e20803b116c22f88c080174324348800b003a05e426e84df0c462fa401c401d801604440038691003a02d444e8623159502d6864869102b61b8431184db09ba02d428e8d8d10a20da434585f30a9502d6250800a80bb089c50e401d80161a443fd91c71a0d002e0058a710c96432400e8605007100760058691238e2cc43258921064e2a32005c01d000e4324348800b225635c434586230bc2136c26e8419222a06ac07985f30266017405a8467004a2944074859d23f503a64f2913712f502d6895830a80bb35c431184db1bce0464348868b1ae2188c26d8463022a09dc00384dd035643242f980250266445420c85e12256133c0e98117061a056402e8ec105b204ac5c8405d8002017407484fd0246376c6a58dd70896020c0d480b48247000402e80e909fa048c75d89e5025725945c64123834e1154257894d25a103ce0058d710c461a4426d8de72256007400380fb01e60c346f48e3680170464003800b017a02fc0768ae10246446c311862109b6443c71041239a6217ea005c1af000e4324091800b053e118c1b88e1703a5048e0d7801d0232001c88d86230c42136c26e91130246034408b8ccd04d6158c2174123a236001c34885430a26074a08cc007219204645638c94823303e43488d710d16188c14984db08c6045200ec0070d22007407c8977067a450c34582931e0a0a6c08a401d803a31ca08bc17b062d007600e86910d16001c88d862309ba444c0658e2101a20a6c0ac8542803b43242318d79003a07342fd85b7022a03ec07980ed123e3c343488d8d000e43241868117044e31dc0068ae11bd2168c9858e98822f045c34186e0822f001c1868f0d0d2219f4299826b025a131458985a323f504568648d810016387426e401d88c617d4710400790921a441a08977022a001c08b84db0232033c22d842908c6057c496868b005e00743828387263e369413541198d22001c86483410dee0462003d0c91ba204540a9800706be212446b81231c36340448f830e8247109c60041198d22212408a811709b60d04217803102be210c05d85230d42303208bc62309323d1434441158d22137426f8815092e118c06d842e800f1a440038f571c35044e3928b088203316c0ff8b0881b70d0437b40658b4e18cc52080a909160192031c1ff1371004625b84c50992018c06d8a2b26da00440138a490bae383c3d784eb17ee27ec3198a370202294c29f8715148104062eb84eb0c6619a47e040f18832))))) (q (q (q (ReplayFast.packedGroup 6 0x11942b9801280432adc7b3822480171d9c79580570016008434b89370a420e340e4851b0405015e3b38f2b00423dd434b893712523634290838507220e3428d88190c46189c31584930cc20c6c19982ed0b3e1204068845f02c9008634b8521122207440e78f7525b6015c0108229003e028c0a040578d2e3af2010cf751e56003c0a992db0d2e033c1c880f70042009c1c68385107e44140fe82590b9a036c1e08d5b015e3f841be872f13c2293402b8a4a804300cc010856304523ccc41f40f7874e4b6c1f18479126d033e82d8520819b39146d4826c80b7190c1d8400f82a63dd434b8027001e036c02d92c513b5016e5bc8039183d003e00786970c8a19842c98a30801f3dd402d800f1222016a007c3e5004e276c519800f1461016e0138f7513b6016c6d6872f0f7e06cc682917b1461016e0d98f7513b608440d28993023e4cc47c2819500b61d1c0a08d6502e205bc70c8dfb035603da02dcf2b034a28444c9811f266206cc7ba89db0422193c0dc8195019a033c1c2905b1b6206f46e293210dce1e5426184fd00b506f67958f750456382c3b784151b4106567ba8a11156e2ec2067ca1113264cc4066874703790336508811f26623dd4327911501ee033406781950456371499086e70f2a42ec26141bd823e354c65341b99eee02f405d822b17621d1c07d8bfb1e16128a0d9cb491eea2ddc60e8039114a311a0d8c5390ae63c8c2e141a591aa06947ba8a330b26009c4ed8a1f007228c20d2c55b034a23542cf86970bbe3c620d2c8d50b3206c47ad400f84220ae431f852903fe372c3dc87c30e661f1438982dd05c215949d78237034a0a2c2f482ad001d06c60138f750bba06c45ba8b69226e2de46e587670bc621344ef41b18bba009c0d88c4918361d9c29685e3079a31120d8c5291b961ee43e292bb146906be2ee8f1883531b2c6d48396834f3254344419799ce000a0b5ce1314a102d60d48669034e065c05a8c9b044e07f42e78ba7250102d60d48669034e065c05a800314f2173c0b58026816b069c0d483bf055219a40cb81b1016a06ba0d8c3bf0d2206a433481a7032e12dc3b38f1b004a17343fd88631a923cb44a381b0835f2e9c54588628353069c69e8a4d077e000a0d3c1a9034e28fc3358197035e18e474f8a28835f06a40cb8ac1183d06a60cb89708167192c059925f0625069e32781a7077e06a40038c9a835312dc7bb8929021a047c0d488db0f861cc400386f32502056438f8f488353001c52341a7800e32d20cbc197000e06a40d384e7035d06c659c894a835f28a49a58a1e835b29e400b41a9834e139c20d83bf034e139c51241a7834e04d489f8a3e834f069c51d83bf109e12dc11381a915060ef42aa91451b8106a64278574834f06a40d381ad195e18e432987f70f7602d48ff41ad834e06b40d48a6326ee295a0d4c1a7035206b454f84e7152106b627784e9182d06a60d384bd0f2e0efc54b41a7800e065a0d1c6731a25065e25b81971eee047c0139271148e0efc7fc8c9a832f065c51c84e71445067638f89f2832f13ac25d8a1e831315cc908418785260a420bcccfb02a5056e7778d0a829f088441f8ace81ef2b3425140f38c8a3dfa072c4eb18dd02be05789f3008e20f40a740af81ca03dc4fc85cf12c602bc4c584ed008e1a3c32185a9000624444fa815301ee27e4057898b09da03ca07bc04701ee235400880f7000611cc27e8047258227dc7c289ef08fa444207bc9ed008e03dc4fa8599000611cc27e847d02b6197c64c817882b7011c07b89f50b324cc40ad4179815e262c2eb804701ee27d42cc800309fa11f4239859313ee13b434786430b5227bc71f83cf1941056e27e804701ee27d42cc847d0bae000c23981530b2627dc057898b0d1e190c33283db13d20c1c4e98e3d04223e145d840f7815e262c27680470c6203dc2cb89f702a627b40bc8f3102b505e629485d518e610643ed87810a8d056e0bc8b1a81ef27b400185d50c6202bc4c584ed008e177407b87eb05063cc2079c9e3004d02be05789f901e6011a057c15b015e27da0adc04702b627d490885e10b9e011c2c9866909fa061c001847313da11f42758a7c830f2444023415b93da14ac023868f1f02056c00140af815e27ba0c1c01115d505d690d842e815f02bc02389110f96000a057c9f513da11c42f180ae82e718bc23881170c1a4a7a02ec63b1bc9011e4fd805d000e27c431789ef0c72194c39c8046821318bc49782271eca47aa02ec9ef00ba27d4013814b13f6089c0fe89f307261fdc3cc872b05a60b3408f86171eee27b44f88439265501764fd89ef0c72009c02e89f31e92052c08482d113da0c3444b410993de0e4c3fb883b106e04244f88f77023e05d42c7414b80221332084c2d507261fdc3cc872b1e0613c4879810f091612cc46f83a11f46042436f86eb20c20b4c15e82010d39017631c862f00ba194a0a3c4e71971017639c800713e2011e49789ec807b173c02340098baa2472001c027028e005c0018a1d009a00240a5800300b900260018a1d15ae054c0048a1b0bb6000c50e81730cfa1a4c34889fd007a28520b9c003143a05cc3988801163a194a0b9cfe1067a27aa09bcf650e7222cc16640038012286c14a81370012286c9608a1905aa000c0a9413793ae27f401386330012286c02685dd02a6) (ReplayFast.packedGroup 6 0x5dc0dd86f90eae24ca0a0c11b10de039443b80070d1e0cf4443812d8cfa04b42d9411b81ca209408d813b800e216208dc11b02ee1bd47e7813190d2009a08dc0c7108103960728007023624fc09d80890106256c09884e70f3a1dfc3e88141130223144ba85d90881050608d8167132e03944a48ea512e904ee08d89030236039409d87410f3e04c4003895a8263046c0428089129a122c0a040e5823625b446380e512b605943d08743026221a44814131823604c447088c712da03944ad84e50cd618cc0b2879f10120b7c61d4165810a135c4a640e5823604c447080e51256240a072c11b118e18cc4b6866d01ca21a2098c11b118e046c4b6813109d624fa098c11b0c6604c44c08669127e174c8804131823604c448188c50a7e25d44ad866b10ba384c19041318236031c48d8633010a19b41a48ed901cb24fc7e780e48237031c07b80890106021c0b28183032a06746b686c5225648447b58e8f026200bc08d94270495067690d818302ca06743a58643225604c4561419d832a060c8619210832b060c0b281950c86486c2188ac3048e0674195874a833b086c462881d1aba2d8a0cac165010602240438d6d0d8a0cb4895418382ca0d140c181590a7e1b140c791a11c41060e0b283450305049e09386ec8307124404180870c861a3c1bc86f703ee37740ba868905e60edc1718d6882cb0594494868f02ca0d140428089010e3c6c37b825b086237f20bfc8fb048e0b2419a836b00d105be4728869116d0596347817b02fe0d147538f050cfa096c0b286ef08fa02240438e1f1d3616cc285893108de24920b2c4c904b605947bb843282cb02240438e1f1d3a16cc2848f771262139c4a740f7898e020459b40c781ee031c0a3c4c70015031e06388f101ed031e063888b0b6613bc49f40c781ee031c9748980818f231c063816512ea25243ea874310d2051a0b2cb9901ed051e1ad8902818f231c07b80850112001c4ad894d0916031c48188690e821e7c0a0c4d909ce24fa063c0c701d62382063c0f71b6e031a09dc869118d04b627684eb10fd03de42c8f550b6613ac42540f1921e001c48940d18a8a0164068801701e213ac2bc40f18a8a01641688b3b030a3a9c1a2906f1d9203c406885d9119e17745b989f30ca61fdc40087bb0e761d642a681fd01ee2f8472a8b8681ef03442a2805905a22cec0c28ea7068a49cc01a906f1d9203c45b986530fee1eec47a85270c92461a068c18500b22cec2a28ea71d9241bc07880d1002d03c607886ef12d6086a078c2470bba113434085c681a3061459d82d1068a49cc01a864f00b203442668a8281a3061402c82d10a8a2cec1a2927301a212fc8378ec90bba37342c085c30b92178411c80f1082603dc0968bab0caa2dc2096c4ab167503de2f78bd081e32f245d1865516d100d631384950922124c0308ab1027200d2068cb730ca61ff43e48c1916da03442b38af081a30b4459d8b730ca620043ac87f50e661fdc39d8b6d179a169c61680ef10ba27ca02cc0d100b20b4407884bb140903c6168805901e203dc2758a0481ef0b4402c89fe81e30b4402c8b5b0fee03dc5e680f117262c942ea8bf681ef0b4402c8b5b140a03dc078c18505a22cec06787f70f32034402c8a0321e603c478140f78bb20344327932b0cda011a068c05905a2280202cc0d113b603441688185167603dc067833f24e6277c4ec81851676018412385dd0c720162068c0f7030a03441688b3b019e009c51185d926b22c042ec866b028d03460c282d101ee0cfc9398b3b01a2091c09640d18276287c07b8185028604ec31d82d11676033c1c990f310021d640688b3c827718ec1688185167603dc067833f24e601842ee824700b104b61e0833f066e0b1c0c140cf867e49cc06740598bb211c494f82a100b2060a07bc64f008e04b44ed866d01ee176431d8f89025a03dc2ec802726b22be2096c0f70bb204b4336932b119e4d8a096c64f008d03de8a88a1f13da2cec31c865310021d643fa87330fee1cec2d389d901df3c1c45e87450fcd034659d818503c2091c2ee833f18ea086c4c28865054203bc05082c90d4e01a41a392ea819f0f047848159025a345419b40a39622010a04ec0270e3e02ba047c19d004d018601985dd0a820182022c08f008902662ee820903de0186122804480af015410440458b8a22a42e44021859a009a007d27b0c2e003a009d353004d003e16688d28017002c34b88d5001e154c78c400f9eea003c34b801301e62ada009cf75001e41bc010400f9e561a6c7ba8f2b001e011434b80f3001601c402b88d50cb224143678ec9068601843158a83198e0e9c9f4801302a6026441f83832255018665883ab133a064a02bc00b008a1a5c03880f3120a1b3c79588d50cb23dd4764906f059632c410740459e5623549f486590026002c7ba800f068602640a98697008a20fc00cc3830d11004e00583430d2e004c2ab867c80273cac8b485631b4a002c1a1869700aa08240f581ed03de235432c8a8d0032099c848813a8017004c0fe8f2b0d2e015402b86590aaa158c1e380f30015015e009869724ae128c40585572295002e40780270016484492f85e1015e018415d8fe11b6a1cbc29486a9148a0864513401382a6003c79586971eea2354321912b2422497c04e8383064a004c9f4883e8027)) (q (ReplayFast.packedGroup 6 0x8dc7f081e7050e0d5c385821c80f33b8c82b8341272601f433d827480cb4dac345401d8c86192c187801d0d260e5c1cc80f90d261a2c49486050526360200ec6930c92192c0d483990c86007482d80650b3a47ec00682d113c10196925801d8d26192432581a900020e5c15086430c6a019434585e101060b440428027010e00742b085d716d9007600e85610b9e334c63481fd18d9007603c8e87003a2c32043cc63161608445c240858c96192434981a900ca0e6432586490c86000404182d1036e416c8bd859d23f62dfc0878b748107294458f811109e22dec03c8afe80cb45ec032407b8c8619243108f47269d019632186490b3a3b7a031c35b0d16047403b405d80c616b40068a49145601745298669004e18cc457406380ba294c0068a49145613ac2e9802700ca28da006c05d000e02a45208a2b00c6267c277800d141a1a6452988712496293c295807b002228dc2458c0914a2178c56e8407251a011a03dc0031a7e1e046c8406380c600345cc8a0c80c7001c03d811f00ba294c0068a0d039e0d0c51585d325be02a4031818f012611043be8f6523c20272031c05d149e294c0a180630f361ef446d406380ba2904515806314a501ee0068a0d0686073c0c68143265a024c51b800700ba294c51585d314824b7c054848b088243fc7874063a2f228da02ec05d149200349748a0c80bb018c527805d133e009c03d80af0cda18cc2768a2b010311c42eb88af11de45ba03dc063149e003404a8a0c80c700345068693105e009c03d89e70572018a03dc00d141a009c9a8935b14a202bc15d91df1371018e52891df015501760068a5f141900360318a4f00ba294c006802725be020405489830bc2178c34888f914a1018e02e8a530b9e0034520866b004e18cc51592df0f6e1f8405582ab269a0efc50e405d9372003496f80270c6629043358a2b0bae1edc3f086750eb2017402382ab0ff2180c1a38a8680bb003496f8a2b004e017452785d900c61cb202ec00d0bb614cc96f8a2b004e0efc00185d717ee2a3a006c0071492009c3198a2b09d6003452986690ba619d43988a2b14a6174c003805d004d003603d804701060034527407b800e292403d8026810728ac2ec8007149213ac1b980270a8a020424880830296128c08f90d1008e033c3384083800e052c06c4081949e18c452985d1149228ac27586690cea1cc402eca2b149213ac5298a37029601942488f7712522a0c08f810d0252056404e402d8e36234a011c023018e00b43fb805d0ca618e40418085010e0b7c476889f128a039445d40238106176c063802d0fee01743298637064214e431a80811ef6242c12280230b2a0acc05385f10fca2b0a011c0c7005a1fdc3298b1d0106031c01687f70046194c31b83210bde18e43a8808910ce0d1c3fc889e8113031c01687f70cae12fc32986391285017601687f700b900b6041808905be00b402ec0c700ba194a044c02d0e76031c3298639117621a4476402d804e022439d8869018e1cac041808111d203dc1669207056e23249b4802d0a66089c1e28205191a192c31640f78e7621a404480c703fa089c01681ff11210226041872b018e0cf42ee8081011214fc33e804303fa015416682b711f60574774867f18f1022601188010eb2020c04481fd130a18a497a408981061cac06380f10f320b3430d861d0c2619bc0428089126a04b44a840f180ce07f416682b7001a0a62041c0f70fee042407889390bb2031c0118373004a02140448083010e1eec39d877b119e151c22083210a4e186c273864d0646255c30f88fe825b139c26c40f18212031c4a487cf0e7203c2084c12d064203dc3fb873b018e021c0988bef021104c6096832101ee1fdc3bd80c7010e2fbc6f6833d20ca25a47268938825b03dc3fb87cd0e76031c0118373004a192c0968973005a0d9c1e98888825b1cec063802306e600940408131025a0b0488c8191249a19e417a41318e76031c0118373004a0d9c096411b8cd2083202ec11b018d008e063805d0046046e31d863911a1008e06380230ca50176063802300ba03c49a886530c6e0c82072c1ff1edd00b645f886911ed008e3fb805d018e039416880230d2637b47a940238f9a021c01688890642178401140e580ba1fdc07285d50e761f344a4811b004e031c43493591121046e063935b139e4d644554109939e21a447f40e58fee45ec3e6873b117e21a447b935b12e6396c444405d81ca017408440e5823621ec06389190cd2173c48680b51a9237cc072405d85be0172084c1090fee1cec0b7411b82121fdc3e6873b068a0174063808102de0b0416f92ef12322d9c12189490642245454991188213031c32986391219017645b88cd018e009408d891500ba1cf40b78909001a0424487411b818e233431d8025010a02240c2865312121fdc39d879902de14fc48784e709b2122c48640f7818e03c605a865681cb13a407840c790de0394044811b0d1e03dc0638883110e21d444084e51e0616cc3d0874310d2442443b40c78236214c06380f710de1a3c04484e90b6604c4489890d1e061e843a1910902dd04c627485b301ee21bc013868f010a02240b28943091613643d0874310d244244f940f781ee21ba096c131015d046e08d886f01ca031c347813b0282239419e812c8283050409d886f02cb) (ReplayFast.packedGroup 6 0x190c00586931ece484446b912b0bee0e048a183851926198c75f805f09363b42025c14b0b0900768bd801c807f00fc0cc838e803b235c0318073011e012c05a81b705a2007434986890c92195c3fb87ff0f9a1ed40498c4f1856319494a8c6281271704512404b80e6235c2dc804a811f297c025407380961a4c0d7835b0096235c03180b50cae1fdc1688343003a193c349917700e6052c5fe872b1db603fc08f8a5d011d01ce03188d705a2007404980730fee326c32b40739ad61dec013807319522fda039c9f3176a2efc21f8ba880c7012c6e888d7009620d43b3864f01ba007434981cf00c6390c039804081bb0d845f840db808607f4395862f0f6e29847f0889280974bb446b804b003a0b4454b8bfd01b5012e00e925f0c4a38ac1988043049a012c08a40db9db62a6a067d33119cd007634980db003901962eb8b6e803b16ac013801d22f6235c16880dd0c4618d432480b50ca21fdc3e6873b0d26136c20c80cf12460d1c0328e2081bb009c00e88d705a245ec00386930d12438c1a385e101ba1814864834705a200748bd80071c22072c9d8811f122e27cc5ab8ba90c7620a432940dd80862abc06e81fd19a62e2a06ec87d0c5e19d43a18cb912462d5a00ec35b067600748b940d98bae01ea06bc64f0dfd033e5de83c3177d0336395866d1fc237aa065cd391ae5031e33590a2817b0dbc89540ab815614c432682c10c5a4e0c54982050a7902ae01380a90fee1cac11381fd1fc202ac05e9375272224044758879016a1c8205ec227040a0d92055c227040a02ac9ba836481570efc1a28227040a009c05487f70e5607f47f087fd0d522eb41b288e711d637e423782a10c1102a632986570c6a18e431b80b5015202f45a48b47019602aa05ec6530cae02a405a86390c2618d405e8691018e4d4457a834706ce032c5e98baf15f61bdc3fc86af03bd032e57a831d000e17bc46c812b05de2b0a063c0a90ca63cb405e8007026a18dc31c862f044e07f409b892f183902f60548657193602ae30c8656815302a432986390cae02d431b8b490bde43c494040a98cae02d4054885d0baa4d6432b80b5015217bc8d284b70ca6184c306860f1a6602ac167811f0afa0c7c7bb8139182502ae39787bf1b2102a62ea86530c6e18e49ac8afc814f081c1134083897e4aba03dcba70c1a185c7e5402380461b32039c51704cd01b62eb863309d61aaa035cd97019900a606e80288073002451d80d7028e300c3478643002e0f9467184351406215451689af147a0aac1e78039158e069c78282f902c63cc403584c7132a005c01386331c5e381c0b68c6b144101ae321868f028e300c00b83e519c610d45018a3d145a0f3c01c8ac710aa069c25b80cb1d6d00e600b89af0556009c31988550ff613f4347864307ca00e47578c8f096e042c1c48dcf144233fc2eb8a5b047601ac0369029078a0ef42a78d9b1b7e32c201cc26f1d5d002601380091406235c4ee8a21007226ba004c02700120aac4d74009802e288400481ff135d01661558abe809b002c458404ba10e01da00bc04b002e01cc02c80530e0e0efc0268bc517fe048c5f582ab07bd0166013813500b20efc5ce82bb0ca61fdc3958ad7059901662ef8dae802f014c0258073004e005c02c807b067a1a4437b807480f701ec10b83450d221bdc01287fb010645fc0af852481071a441a286f7004a02d409a81b70106047c05383472381020e1a28d850105029e8be86fb1729028e05e80bf1b7501ee4a9807b176a308c2eb8083152e028a041c4c50d223a9c012864b09f501ee19e8a9510c2009202cc05300e6009c383805917ae313c0418c232482175c05392bf010a49ec155807a814f175c16f8b7f02e635046694083989e3b6c61e8c230bae4caa02cc5d505b6005c02c808317660b7c05a86570fee1eec69d40838baa009c9ac8b01004e17549ac866d00f60a5c788407b89762bda039c02700a601cc02381350576194c3fb872b059a07f40204073804e014c1ad8b1700e6235c16880e917e201ec1df8c5880f704d405a86510fee0b441df8aa71a8a308a039c0e9162e020c92f8625066202540398f5100ed01ce32582d10c920a84126807b00e6315c5bf8adb18b1025631283310e1e19241ad86930961020e92f835b1fee03ac1688b170eda189432483311c5602d411c81550776316466d8c568097012c0298027180e025404180110ece2a72041c08324ca25741df801118b631ec0b5409580a6009c603808324ca31842e7870718621d743de83bf18b6422c5844083877e316c58b8bb925d230c4089404b80a6301c013804b0105022639580f0810f158c1e0809880972c242ee83bf18b6012c04480868097012c3928a5110ba2ee2041c053180e009c63083bf18b602545ee8b0905563534962908b0bc61f0c3ac87130e62479c3fc819b010502560298027180e0efc0804089868a2a72043d065186101ce5838e871609014e509802700a6244409740538992002c3478f811222014c4d782ab17b22f5c8ef82bb0572021a029c4c91e56002c2b584c900a6002c571863315aa19b457781171602058403940538992002c3478f811222022462b8bd903fe014c95091ff18ba3a9c5b08aa8811313240058089122228ea044d1df23c60aec15c92a1010f2e5417c8b5c810b313c08b8c228107))) (q (q (ReplayFast.packedGroup 6 0xe4027807300a607f453686570fee1cac01390e70e463f840788b5480b312fc0138ad913bd014e01c80730bb64dd4027864f068a081483284cd178d013e11380388093061497980d0808f12340674039803a009406880390309009600e8a0713c2007432780250c76011c02491590ca219543fa82390e6622f410585b5062216ea024c047003a000c8ac863b0ca203a40b3802500922ebc4f98b2108e613445d480630011011e00e80e900734bcc0124017877a0f146df4015813e086a006c1ff01b9002600a800d00121a3c7828a3a802b005c02e800d044e02641a285df10d600540128551014d005e00b805d0132005401280a90fee1eec4e78b4b25c22cf200bc05d0132005401280a90fee1eec00b8bd717b64b845e5401780ba003404c8015004a02a43fb87bb002e31644ac8c270bda30fc629803d18b9005e02e8015001a005c04c802501521ff43e485cf0072254c61e8d5718ae00f4627808305562c0a01ec7fb16a2041c05140398b9e017404c8015004a02a43fb87bb26b24b84577401580ba005401c803d15922b6455f403d80ba00e400a8099008e2d7487a87f70e56017400688c5044e07f401e404780ba00e400a822703fa011c31d8cd303e2082c108812b1699011e006805d044e07f42ed8b19026e1f8c1a2906516d632045be403980ba005401c80d125e6003201cc01516062dfc02e90f510021d643fa87330fee1cec31d809917ae169c01c8bb50d5a03ba01cc00d0092017200ac00d01320d147c3803900ba02a440087590c5e00545eb8b0305560ddc1a388071db6023c0978084802b003402e80a90fee1cac462822703fa005401ec099164e3f845ca401580ba02a43fb872b044e07f401e82ab002900f655f8fe115a9005602e80a90ffa1aa401e8b3d0bae005201ec05d044e07f405487f70e563f8402340398a8a00e42d28003013200341a285dd00ba02a40308f870ffa1aa401a803d0fba0b7c4428ec9027217842c0809a807b003400183450a8a017405487f701320c4c7308d11007a123476b846f167a05a4577403d80063b7479291be80730f9400b4015a69a005a006c03d002a00e4006403d804e265402181fd144213bc06c40298692105a00ac01500da280a00aca39002a29945a2801708e612e402c83a4802b005451c89950c6613b40dd8009002e11cc07f8029007a0e9428a82ab0f5e046c56a8b03160e19b40408aee807b11cc25c8af719160aac3aa86a9252e181a014c473037613b43198bb90052040440d40298bae30a200ac04f0112005458080290012313a014c06d17aa009c014920703fa019c0998c53007a3142014c06d17aa1cbc39586a90ea21fe41a38e2300a617844798c20802b01b40278009002a2f5c57180170d1e022407b92cd0b262f6401480b917b50056027801707ca002403480f700da00542ad81090b3e4b32084c069002e013c08584ed03760424319811b147e01a40448017009e042c0dd81090e56481c0fe8066821706ec55f82ab04762cf200ac473002a2afc5a683db2582225200ac1bb09da18cc084811b147a005442e8c58802b01b400a41098ea224ca044c06901ee01b458c8b5d05122df4564863319161d44395811b02d22e040788b7e809f01a407b806d0212013c0858b1916ba2df45c18c8b030a1d440448b7e821703a4084804f00da01a45ee8b4f18aa322c3a8872b02d203c462d410980da1c1c03480f7004a49946308bdd18aa173c00b88ad020312e4621404f80d203dc036804f17ba03a45ae404f802e013c1448b7d170606ec07fc473097e121a027c017004e0ae407f80e918b631542ea81bb08e640f4150885d18ea013c52840ff95b22c22034c0f714de01a40748aac80d303dc5378a5901fe29940368a7f0d1e4b045548069068e0cf45cf40ff80da29fc52c8a6f155600f45548009002a2a9a07bc36701ee03fc8958c5481ff03dc07f856f06ce040417c87070236201c63041018f5e005c239836705be040452c81bb0a2a12e48958c4282031f843a884730556479c30481bb0b9e2aaa07fc06d05f22f7207bc06d0c5e02a43fb82df01ee0404540811b17b503de317806d01521fdc16f833d004e03fc6298b6701ee05a41f74101816a005c05487ff0f6a1fdc3178473020219cc95483ee8203046c28a81bb155503fe08d8c5280db01b404c40f798a202ac627406d8016131c51c80270c86484492f85e11e6201b451040eb808607f455781a314cd03a602181fd19a6009a072c33d0582192c109924c81bb17541558ea30e4a1d443f08e810c11027e04f80a1100e0b041b188fb1a8605542c040a7814e192c1138205191a29aa04cc01d00b90206319808080f7392c9c98cf080d318fc3fc8f711ed90196669806500f5012619f80730b4e059c00e864f0bba231429f824710ba01a4698827322b6167418585631d2e35dc000828103ca1b0c6888049013101a619f808b013e02840bf815502a201a204ac02713e64d545fb409390fa1eda047c2df0ff6001c051880280ef22547f08bac80e7007401240638ffa1aa43fb872b1a8e481c03182a103fa055a031c04323d629ca025c07724be012c0e790870676188c3128e2b000e0974832938f05ad012e02f804b1ea24bb41ad8693012a1a2202fc64324be002c264805f22560e1464283810d26105433e405f957a) (ReplayFast.packedGroup 6 0x1e202ec0391c59016e6198ce10006337a024c049165200f47658dff09a63b1202cc2f90165015e3258838804b0244012404980923b3a029c07b1cba00f472c404f9a4e347466a40499daa134c7004045877e11f2021c00f09450106007806880070f9c001403d87d2000a01cc3eb000500d61f6800280630f3c001402d899e1cda004c4dd00110096270800880471a3c02d40218baa489a00ece250cbe38ba00acf830459004e79f8056800f001c02e400f89220022003c007003a008400781530c9e17741a28f1b1f0e004c018830b00d600d41e083bf0b3a29ec02b8d330cfe3cfa009c007068a003c2ee90650c9e004c266800700260054007801d068a3e1c01181ad0042193c18985a0804714cc0534013877e001c007801d068a193c18985dd20ca008400a859d1936004476e40078026003c003853326ea029c0184013877e001e01180a90ffa1aa43fb872b001e0b7c003801d004e054c00a804303fa004c7f080408047001c0748027002a2bcc0118042800f003c00a8007005a00940438042805b003c2ee9065067a001c004802701521fdc39c872b0086329401c402383fa0192010c00f0bba008400a8023004a10747b083f91cdd008e00785390c9a00b4315802315ea17bc348800710b61fb42ee81b0807300543178ba9112621b2011c02d058200e405487f70042005404a800f0bba0b1416182b70ffa1aa40a9801d1d66242c11c8023008219b401e80da80832ea46408b96807b1cec19181431c6a373201cc02d058a0b0c16082b701521fdc39d8021001e14e400a8aaf19522eec0368057068a00e411c8f430646050c71a402d801e1c4429c864d0c5a1254546804500c23a24021402384aa0d14021402181560efc018400f805a00840078073003a054c327801b068a008c348917700a6001c004807301521ce43fa80150c5e01c44368b51175230d45a08c1b11fa019a011c0b5003a005403980a910021d643fe86a905aa193c6328bdf12be173c15591e725521fe4301819b01ce17942f380230e920d5c18a8058805b0084007807301521fdc00a862f005a3194557811a805b0084327801d00e602a43fb800700ea00543178d6b152e024a010c021008607f401e8007005900f60398021008607f400780a90fee1cac01e8012805b002433580b500e602a43fb872b0c96193c317805300ee00b47f088dd0f6d0086007807300820084113404185820d9c9c1896702aa2ccc072402183fa02a43fb872b1d5a004a007c07301521fdc39580b50042089c0fe803d00ee003c03980a90e72192c31780c70d8e0022007c07301521fdc395807709fa18bc0668823001d00f69c1804e804302d427e8073003a054c00a864f00422f8c02c8be30b9e19a45e984fd00c62f3a010c073016a008405487f7002a18bc08d8a4c804302a4400875923ce19cc28592a8802b18bc01e804101521ce400a84910041011624884930c4e17740228034802b0054020c049167500e62ee826d01c609ca010cda70011005600a8081016a02a43fb87bb007a176446d88f5139e183c30a81ff236e13ac273803916190056020864f062600840218015010602a401e8ea72396010439c85d90c5e02144368009068a17742d382d5029a087c00080cb1d2e09440ab40858106128c2ee864d0be2380c8fa40838a8a193c86785a4802b008402183450bba219400a80a90fee1cac08f809c810300f42ec80b5104d01060208021807a176405487f70f7607f42a4861b0e56008201ec01d007901b602b8040807b06141a2803d16762184068403d81521fdc3dd803d00da236c4e7406d81521fdc3dd8169128100f605487390fee0d142ea862f0bba419401e8009018e009c0b48af0807b0d142ee8ea7007a0b14161862901521ff4354854500ae055c1508eb520964dbc0a685e1024d00f605487f70f761ce41a2862f010200f49398083006a192c036862c81071754617864b018e00240368a8c807b02041a285d50c9e020c9b281fd010a02244678007007a30e2044c081068a020c9b281fd011e021649d85dd10c9020e4e788b9011d02068f880a880e302ec051406d8a4e3642034c4db0011019e31c869e80ab015484040598b9e169c86f80591896311460d80a909d6024c3fb40598b9e19a42d3864b00b22d0461b8c2b175202a400e80b50c723d343fb8bcf199e4904283873b03fa0a8449481430fa6248c11c8347182a1a2202cc5cf0cd2169c02c89f3004e319c15d80a9016a18e487c8ee50fee1ff40758ca9023e1f343548f77086e318c2c684cc80b3173c33485a721be11c4275805900ce11b40f4800880cf12dc05a8bc121a2202408f879f1eee1354278800880c70be42388a6902861cfc004892b11ae437c9958ab9118501662e9866926562d4a029c01d020d013e2a880e4808f484426380470d2a1482023c4c72672117c0238695157a03ec7b58b3722d201c45e14047898e011c02780fd01f23ada027c047030e131c00582b4808f131c40b8b368073001c0044031809e01f400e864f0622018c02c803900e64dd4029804f040e08140338031008e155425080d6808f13f49ba8003063e15546888d9f0076011c79e80cf1f3e1d1c28c813f1c5235646aa8328808f176c00188d90f82494c0234067877a1fca031c04f000612f401381fd01c1016601c800300b2)) (q (ReplayFast.packedGroup 6 0x5e04885dd011d004e0488009000a128c31385c9011d003e038802880130164009811f004e02bc04e872b0ea2003c00b8079068e245c0a18008802f01e40138153008e005a007c059013a1cac3a88027015e054c023800f00f2005e1a387f900be012c27285cf21a100563fc80608027001408f801100ee01bc04d8fbd0026003c5418025002a005c1dc898900ae0c14028852706ce0494023802702a602bc40781a10cda0aec5578f40802f167c0208e6e802b001403b800f00de00942a780171961004e24f8001000a01dc038806f00f20b8c316854f06ce047c75380470f0600aa008c01d0001002e1a28080800b0004009908502a600c402380710022126c2508015008200dc67d8be705420254048809f00d6024c01083b3014a009c0b8805303fe021c6bf8033005e32b4002800a802b00042508013210a054c018801b00f20004023807106ce0b9c67d809500420ecc00a80268037000424d8013210a054c0188d7f078a0ef400d801700ae446429b808919f60244047401b80020ef400980311afe025c02380450942004484282d5011a022c05b80c101860314701801b00d225e454c4013800201bc24d801301422cd201cc09f010900de00082e7015a01ca01ac03b000100ae01380af101e434200dc04f007a3b9c77884d31c11005601580868003005400d801108fa0d540004015802a006a019c06d007e470a017cef3134d007e998801f00e2006c8e3803a803f007c03b402b8ad202ba00fc047003e00cc015804d1b7e01bc017906f0aaa14d401a8cb1008500d600f802b005e02fc019803507ba11f46df80bb005a02c40248079011e0b9c0fd4035806a011c23e4035809a088c00f8033005636fc03b802f0a7601b401b80bf00f617841e5862d001e19ac01f80270c66020c0648d6b00c9001e02d8035007a001a01bc0ed007200dc386804c806f127c01b403980ee011c038859f1e0a019a001c039000633ba01cc2331f2e00e444c405d99c2017471940a185c601e200ec2e700f1001e00e800680b7016c003409f830e001a04dc0bd000d002e0058b5e8047008c003409981e6001a04bc175000d00de003800b006d025600583528127002c825409180162b1a047caa1000d02265448006810f002c6d140858016358a041d2c1000d02060059266809b0134003407b8e2e001a03cd12b000d01de46a800680eb002c85b40739c46001a038c68f000d01be323800680db1914003406980160762033c00b03ad0186005898c80bf002c502404b8016282a01fc593000d00ee00583088063197c003402984a6093c33e4021868a42540c94001800e3a54000401b9e56001a000c01b1da600040188ec680033e14003802100363b4c3228f370cce19940a986791cc2342c01c8ec7074e15ec0008ced02b50086003800b00363b4c01380291c4e00ec3228f370cce19940a986951b4607fc728807d1a1600e40108ec70af648ea01dc03b1f0a3b1a01dc01b1da600c601c93311a1500a6005800700363b4c0eb829b0d2a199432283e11d8e00e47718d0a8037001c005801b1f0a3b1c26384a11b3a12dc01f865d0096342c01d805f036e46840eb902302ce01a40188a4514120184700810502421b4c36e86e900ce376c0cf8fa30292295401440678016019c0eb40698016075c0b390232342367401d8a2f00c2380408281210da61b743788ddb00cf0d14453406182ce06dc64b8c991c6205ec6c0817d1bb635d406a867d02061734090881b0dae13ac360809680bf001c005801b1f0a3b1c2638e2700be059c567803116bd017e0038e270942006c7c28ec7098e017c0da8007098e006c7c28ec71c4e017c250804b1a16018406f8d9d007600fc32e8e310302376c33e8553020606642e586ef02423a8476786d70db209ec38086b7037e0a8c03740619c4e037c6ce803b1aea05c402f818b1c62376c08181210dae107a02fc00b159e00c44cd404ba7d200fe64280068037001c64280070016126c32284c7094212dc01385932662054c0098d0b003639440ad823503fe00047508a0714863fd41a98ac7051e0e9406993b1133100660c48006802b131c003400380063e5a005c0070016018418384c9002a0464764813d0cb6126c009914b0cbe01a499884a1028e0dcc00c919700be05e4132815306aa0ecc0528be7007e37ba00cc0070016018418384c9002a04641a0865b0936004c998865f0096051c1588e0b00ce05e200ac0070016126c030865b0d2e0c1c00a84c92662197c8bd805502a6006467d4061800e0d0400590fd00c2132420a8c8480c3001c03088ca80d713e40034069800e002c264814708f9019e00386971f06377a02fc05f000d019677984e522dd012e003834321fa177c2ee80070016132424d80670cb6004c034806b0686019445a804b20de241c050826b1da22d642c54069800e01ac1a1869700d2017c1cd406b800e019c00584a106860e442e54069800e002c033865b0936019445a883309920d0c730838302a633ec2ab805480cf001c00584c900ca232c7c28343028e398423e819680cb001c030800b09921052031c0070016075c0a74047808e001a012c08d0049010679e804080c3002c0a3838b00be0d04005849b0b2e018432f81470d2e19141cc839d21fa018c130800102a60d540ad40638fb2114a030c00b0cbe) (q (ReplayFast.packedGroup 3 0x1c404c8b2b00b2000c82b803900fe01f400f881080070164057866d008e00040648153004e002c0028071013201dc01f8b2b0006025403a8009001a001c02e400980e20004002809900ee00fc02c8009041d0036043800d0e4a13b40304003808e00040a9800500e20264008800b001e11f4001400f800a01dc000803f00e2026402a400b800a000400c8076800301640008009000a011c02184a3092a01e41b7802d00150006002807727d201e40138059015e0aec0a983470012001400081fd059a1ca43958fcf0ea200540a280428003000403c82e30046054c17480470012004400280630122003c00b80f50025) (ReplayFast.packedGroup 0 0x35002200040058e6f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32500 : (runProg 6 (evenMask 217) (s32500,get4 s32500 0) p32500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h98 h102 h106 h107 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z884,(R (R (R Z4829 u12 12) u76 76) u107 107),Z884,Z884⟩,⟨Z1852,Z5681,Z1852,Z1852⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7357 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z194,(R Z4087 u107 107),Z194,Z194⟩,⟨(R u7 Z1141 7),Z4984,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6335,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 Z3246 127),Z7598,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z387,Z4408,Z387,Z387⟩,⟨Z1391,(R Z5165 u84 84),Z1391,Z1391⟩,⟨Z2459,Z6834,Z2459,Z2459⟩,Z3471⟩,⟨⟨Z686,Z4715,Z686,Z686⟩,⟨Z1635,Z5484,Z1635,Z1635⟩,⟨Z2656,(R Z7029 u52 52),Z2656,Z2656⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3973 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R (R (R Z4851 u12 12) u76 76) u102 102),Z956,Z956⟩,⟨Z1893,(R Z5725 u102 102),Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z7434 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4160 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1182,(R Z5023 u107 107),Z1182,Z1182⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6633,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3322,(R Z7692 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4483,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1471 u30 30),(R Z5334 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6876 u52 52),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2716 u84 84),Z7153,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3999 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R (R Z4881 u12 12) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1949 u34 34),(R Z5792 u107 107),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z3034 57),(R Z7499 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4295 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6754 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3375,(R (R Z7738 u28 28) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R Z4594 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z5367 u90 90) u102 102),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5575,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2764,Z7216,Z2764,Z2764⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4030 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1115 86),(R (R Z4941 u90 90) u102 102),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u71 Z2016 71),Z5833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3118 u122 122),(R Z7562 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4363,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R (R Z5116 u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6788,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,(R (R Z7768 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z647,Z4650,Z647,Z647⟩,⟨(R u127 Z1589 127),(R Z5445 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2633,(R Z6961 u28 28),Z2633,Z2633⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R Z4807 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z5633,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R (R Z7255 u28 28) u52 52),Z2825,Z2825⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4833 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1857 98),Z5687,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7381 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4103,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z4995,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6411 u28 28),Z2083,Z2083⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7616 u52 52),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4427 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5170 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2467,(R Z6842 u28 28),Z2467,Z2467⟩,Z3500⟩,⟨⟨Z695,(R (R Z4736 u12 12) u76 76),Z695,Z695⟩,⟨Z1642,Z5492,Z1642,Z1642⟩,⟨Z2661,Z7055,Z2661,Z2661⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4855 u12 12) u76 76) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5730 u102 102),Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4172 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1199,Z5031,Z1199,Z1199⟩,⟨Z2198,Z6716,Z2198,Z2198⟩,⟨Z3335,Z7713,Z3335,Z3335⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4495,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1481,(R Z5345 u90 90),Z1481,Z1481⟩,⟨(R u57 Z2509 57),(R Z6883 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5536 u102 102),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2729,(R Z7164 u111 111),Z2729,Z2729⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4006 u12 12) u76 76) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z4887 u12 12) u76 76),Z1067,Z1067⟩,⟨(R u7 Z1984 7),(R Z5803 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7518,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4315,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5094 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),(R Z6761 u111 111),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4603 u107 107),Z620,Z620⟩,⟨Z1554,(R (R Z5385 u90 90) u107 107),Z1554,Z1554⟩,⟨(R Z2582 u52 52),Z6900,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3610⟩,⟨⟨Z794,(R (R (R Z4792 u12 12) u76 76) u90 90),Z794,Z794⟩,⟨Z1765,(R (R Z5599 u102 102) u107 107),Z1765,Z1765⟩,⟨(R Z2770 u125 125),Z7223,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R (R Z4035 u12 12) u76 76),Z141,Z141⟩,⟨(R u86 Z1121 86),(R Z4946 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2031,Z5843,Z2031,Z2031⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7581,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4379 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R Z5131 u84 84),Z1373,Z1373⟩,⟨(R u62 Z2358 62),(R Z6796 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z7823,Z3441,Z3441⟩⟩,⟨⟨Z653,Z4659,Z653,Z653⟩,⟨(R u127 Z1594 127),(R (R Z5455 u102 102) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2638 u52 52),(R Z6972 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R (R Z4813 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R (R Z5654 u102 102) u107 107),Z1825,Z1825⟩,⟨(R u56 Z2831 56),(R Z7276 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R (R (R Z4840 u12 12) u76 76) u107 107),Z926,Z926⟩,⟨Z1861,Z5696,Z1861,Z1861⟩,⟨(R u57 Z2940 57),(R Z7409 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5003 u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6527 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7628 u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4442,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5179 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2477 u64 64),(R (R Z6846 u28 28) u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3512⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4740 u12 12) u76 76) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨Z2665,Z7088,Z2665,Z2665⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R (R Z4870 u12 12) u76 76) u107 107),Z973,Z973⟩,⟨(R Z1921 u102 102),(R Z5736 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7472 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4254 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u86 Z1210 86),Z5037,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2209,Z6743,Z2209,Z2209⟩,⟨Z3351,Z7723,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u12 12),(R Z4527 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1495 u125 125),(R Z5355 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5554 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2741,Z7179,Z2741,Z2741⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4018 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1105 86),(R (R Z4896 u12 12) u76 76),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7526 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4335 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u28 28),(R Z5103 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2297,(R Z6769 u28 28),Z2297,Z2297⟩,⟨Z3390,(R (R Z7757 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨Z628,Z4627,Z628,Z628⟩,⟨Z1565,(R Z5397 u90 90),Z1565,Z1565⟩,⟨(R u98 Z2596 98),Z6920,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3615⟩,⟨⟨Z804,(R (R (R Z4797 u12 12) u76 76) u90 90),Z804,Z804⟩,⟨Z1787,(R Z5603 u102 102),Z1787,Z1787⟩,⟨(R u62 Z2777 62),Z7243,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4044 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1126 86),Z4959,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u56 Z2044 56),Z6031,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3182 62),(R Z7588 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4392,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R (R Z5141 u84 84) u102 102),Z1379,Z1379⟩,⟨Z2402,(R Z6804 u52 52),Z2402,Z2402⟩,⟨Z3447,(R (R Z7830 u52 52) u111 111),Z3447,Z3447⟩⟩,⟨⟨Z663,Z4676,Z663,Z663⟩,⟨Z1600,(R Z5459 u102 102),Z1600,Z1600⟩,⟨Z2644,Z6985,Z2644,Z2644⟩,Z3661⟩,⟨⟨(R u65 Z849 65),(R (R Z4818 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5659 u102 102),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2863,(R Z7288 u52 52),Z2863,Z2863⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R Z4844 u12 12) u76 76),Z941,Z941⟩,⟨Z1871,(R (R Z5718 u102 102) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7419,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4146 u84 84) u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1171 71),(R Z5007 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z6551 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z7668,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4455,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5319 u90 90),Z1461,Z1461⟩,⟨Z2498,(R Z6866 u111 111),Z2498,Z2498⟩,Z3521⟩,⟨⟨(R u7 Z710 7),(R (R Z4745 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,(R Z5521 u102 102),Z1655,Z1655⟩,⟨Z2706,(R Z7105 u52 52),Z2706,Z2706⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3994 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4876 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1927,(R Z5743 u102 102),Z1927,Z1927⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4272 u90 90) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z5045,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z6748,Z2247,Z2247⟩,⟨Z3357,(R Z7732 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z540 u76 76),(R Z4539 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1499 u125 125),(R Z5361 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),(R Z6891 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩,⟨⟨Z773,(R (R (R Z4766 u12 12) u76 76) u84 84),Z773,Z773⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5564,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2749,Z7198,Z2749,Z2749⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4023 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1109 86),(R Z4913 u84 84),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u7 Z1997 7),Z5824,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,(R Z7550 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z336 7),Z4351,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R Z5109 u84 84),Z1358,Z1358⟩,⟨Z2320,Z6780,Z2320,Z2320⟩,⟨Z3417,(R Z7762 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z635,Z4636,Z635,Z635⟩,⟨Z1580,(R Z5432 u102 102),Z1580,Z1580⟩,⟨(R Z2608 u122 122),(R Z6936 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3619⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4802 u12 12) u76 76) u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1797,Z5627,Z1797,Z1797⟩,⟨(R u62 Z2789 62),(R Z7250 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4068,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),Z4971,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R Z6195 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z7593 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4400,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,(R (R Z5158 u84 84) u107 107),Z1387,Z1387⟩,⟨(R Z2426 u63 63),Z6814,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z7848 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z679,Z4696,Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5477 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2648,Z7002,Z2648,Z2648⟩,Z3670⟩,⟨⟨(R u65 Z856 65),(R (R Z4822 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1847 98),(R Z5675 u107 107),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u127 Z2869 127),Z7325,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R (R Z4830 u12 12) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1854,Z5682,Z1854,Z1854⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7367 u111 111),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4991 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6343 u52 52),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3255 127),Z7613,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4415,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5166 u84 84),Z1392,Z1392⟩,⟨Z2461,Z6835,Z2461,Z2461⟩,Z3472⟩,⟨⟨Z689,Z4716,Z689,Z689⟩,⟨Z1637,Z5486,Z1637,Z1637⟩,⟨Z2657,(R Z7032 u52 52),Z2657,Z2657⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3974 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R (R (R Z4852 u12 12) u76 76) u102 102),Z958,Z958⟩,⟨Z1894,(R Z5726 u102 102),Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z7437,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4162 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,(R Z5024 u107 107),Z1187,Z1187⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6681 u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3326,(R Z7693 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4486,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R Z1472 u30 30),(R Z5340 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6878 u111 111),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3547⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),(R (R Z5533 u102 102) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7154,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4002 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1054 86),(R (R Z4883 u12 12) u76 76),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R Z1950 u34 34),(R Z5794 u107 107),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7502 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4296 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R (R Z5083 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6757,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3378,(R (R Z7739 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4595 u107 107),Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R Z5368 u90 90) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2556,Z6897,Z2556,Z2556⟩,Z3596⟩,⟨⟨Z782,(R (R (R (R Z4788 u12 12) u76 76) u90 90) u102 102),Z782,Z782⟩,⟨(R u98 Z1754 98),Z5582,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2766 u125 125),(R Z7217 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4032 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1116 86),(R (R Z4943 u90 90) u107 107),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3119 u122 122),(R Z7566 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1368,(R Z5119 u84 84),Z1368,Z1368⟩,⟨(R (R Z2347 u111 111) u125 125),Z6789,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩,⟨⟨Z649,Z4654,Z649,Z649⟩,⟨Z1590,Z5446,Z1590,Z1590⟩,⟨(R Z2634 u52 52),Z6964,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3645⟩,⟨⟨(R u1 Z821 1),(R (R Z4808 u12 12) u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1817 u107 107),Z5639,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2826 56),(R Z7262 u111 111),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4834 u12 12) u76 76),Z917,Z917⟩,⟨(R u98 Z1858 98),Z5688,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u57 Z2935 57),Z7398,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z4996,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z6443 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7623,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5172 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2469,(R Z6843 u28 28),Z2469,Z2469⟩,Z3501⟩,⟨⟨(R Z700 u110 110),(R (R Z4737 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1643,Z5495,Z1643,Z1643⟩,⟨Z2662,Z7061,Z2662,Z2662⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4857 u12 12) u76 76) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,(R Z5732 u102 102),Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7454,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4175 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1200 56),Z5032,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2200,(R Z6729 u52 52),Z2200,Z2200⟩,⟨Z3337,Z7714,Z3337,Z3337⟩⟩,⟨⟨Z509,Z4508,Z509,Z509⟩,⟨Z1485,(R Z5346 u90 90),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5537 u102 102),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2735,(R Z7165 u52 52),Z2735,Z2735⟩,Z3756⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4007 u12 12) u76 76) u102 102),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1075,(R (R Z4889 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R Z5805 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7520 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4316,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u90 90),(R Z5096 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2285,(R Z6762 u52 52),Z2285,Z2285⟩,⟨Z3385,(R (R Z7751 u28 28) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4614 u107 107),Z621,Z621⟩,⟨Z1558,(R Z5391 u90 90),Z1558,Z1558⟩,⟨(R (R Z2584 u34 34) u52 52),(R Z6907 u28 28),(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,Z3611⟩,⟨⟨Z798,(R (R (R Z4793 u12 12) u76 76) u90 90),Z798,Z798⟩,⟨Z1767,(R Z5600 u102 102),Z1767,Z1767⟩,⟨(R Z2771 u125 125),(R Z7224 u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨Z157,(R (R Z4036 u12 12) u76 76),Z157,Z157⟩,⟨(R u86 Z1123 86),(R Z4947 u90 90),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u56 Z2038 56),Z5845,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7583,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4380 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R Z5132 u84 84),Z1375,Z1375⟩,⟨(R u62 Z2362 62),Z6799,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7824 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u127 Z1595 127),(R Z5456 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2640,Z6975,Z2640,Z2640⟩,Z3654⟩,⟨⟨(R u65 Z843 65),(R (R Z4814 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z5655 u102 102),Z1827,Z1827⟩,⟨Z2838,Z7283,Z2838,Z2838⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R (R Z4841 u12 12) u76 76),Z928,Z928⟩,⟨Z1863,Z5700,Z1863,Z1863⟩,⟨(R u57 Z2941 57),Z7412,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4136 u84 84),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5004 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6535 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7632 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4443,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5313 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2479 u64 64),Z6852,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3515⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1650,(R Z5510 u102 102),Z1650,Z1650⟩,⟨Z2694,(R Z7093 u52 52),Z2694,Z2694⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3990 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R (R Z4871 u12 12) u76 76) u107 107),Z976,Z976⟩,⟨(R Z1922 u102 102),(R Z5738 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7479,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4256 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u86 Z1222 86),Z5038,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2210,Z6744,Z2210,Z2210⟩,⟨Z3352,(R Z7725 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),(R Z4530 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1496 u125 125),(R Z5356 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5559,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2743,(R Z7185 u111 111),Z2743,Z2743⟩,Z3761⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4019 u12 12) u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u86 Z1106 86),(R (R Z4899 u12 12) u76 76),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u7 Z1993 7),Z5819,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7529 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5104 u84 84) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6770,Z2310,Z2310⟩,⟨Z3412,(R Z7759 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z629,Z4628,Z629,Z629⟩,⟨Z1574,(R Z5406 u90 90),Z1574,Z1574⟩,⟨(R u98 Z2598 98),Z6925,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3616⟩,⟨⟨(R Z805 u76 76),(R (R Z4799 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1788,(R Z5619 u107 107),Z1788,Z1788⟩,⟨(R u62 Z2780 62),Z7244,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3808⟩⟩,⟨⟨⟨Z164,(R Z4050 u84 84),Z164,Z164⟩,⟨(R u86 Z1127 86),Z4960,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u56 Z2047 56),Z6053,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z3191 62),(R Z7590 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4394,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,(R (R Z5142 u84 84) u102 102),Z1381,Z1381⟩,⟨Z2408,(R Z6808 u28 28),Z2408,Z2408⟩,⟨Z3449,(R Z7838 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z665,Z4679,Z665,Z665⟩,⟨Z1606,(R Z5474 u107 107),Z1606,Z1606⟩,⟨Z2645,(R Z6994 u28 28),Z2645,Z2645⟩,Z3663⟩,⟨⟨(R u65 Z851 65),(R (R Z4819 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5661 u102 102),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u127 Z2865 127),Z7294,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3915,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R (R Z4845 u12 12) u76 76),Z942,Z942⟩,⟨Z1873,(R (R Z5719 u102 102) u107 107),Z1873,Z1873⟩,⟨(R u57 Z2946 57),(R Z7421 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4148 u84 84) u102 102),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u71 Z1172 71),(R Z5008 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6555 u28 28),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3318,Z7673,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),Z4463,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5321 u90 90),Z1464,Z1464⟩,⟨Z2500,(R Z6867 u52 52),Z2500,Z2500⟩,Z3522⟩,⟨⟨(R u7 Z713 7),(R (R Z4746 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z5523 u107 107),Z1656,Z1656⟩,⟨(R Z2713 u120 120),Z7121,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3995 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u22 22),(R (R Z4877 u12 12) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1928,(R Z5748 u102 102),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z7494,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4279 u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z5076 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6750,Z2248,Z2248⟩,⟨Z3359,(R Z7734 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4540 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩,⟨⟨Z774,(R (R (R Z4784 u12 12) u76 76) u90 90),Z774,Z774⟩,⟨(R u98 Z1741 98),Z5566,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2757,Z7202,Z2757,Z2757⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4024 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1112 86),(R Z4914 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u71 Z2007 71),Z5826,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3107,Z7557,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),Z4352,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1361,(R Z5110 u84 84),Z1361,Z1361⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6782,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3420,(R (R Z7763 u28 28) u111 111),Z3420,Z3420⟩⟩,⟨⟨Z641,Z4643,Z641,Z641⟩,⟨(R u127 Z1583 127),(R Z5434 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2613,Z6939,Z2613,Z2613⟩,Z3620⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1813 u107 107),Z5628,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2803 126),(R Z7252 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4071,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),Z4972,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z6219,Z2074,Z2074⟩,⟨(R u126 Z3208 126),(R (R Z7594 u28 28) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4403,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R (R Z5159 u84 84) u107 107),Z1388,Z1388⟩,⟨(R Z2427 u63 63),(R Z6816 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3458,(R (R Z7849 u52 52) u111 111),Z3458,Z3458⟩⟩,⟨⟨Z680,Z4702,Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5479 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z7017,Z2649,Z2649⟩,Z3672⟩,⟨⟨Z859,(R (R Z4824 u12 12) u76 76),Z859,Z859⟩,⟨(R u98 Z1848 98),(R Z5676 u107 107),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2874 u120 120),Z7328,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z897 86),(R (R Z4831 u12 12) u76 76),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u98 Z1855 98),Z5683,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u56 (R Z2901 u52 52) 56),Z7378,(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4993 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6359,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7614,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5167 u84 84),Z1393,Z1393⟩,⟨Z2463,(R Z6837 u52 52),Z2463,Z2463⟩,Z3489⟩,⟨⟨Z690,(R (R (R Z4733 u12 12) u76 76) u84 84),Z690,Z690⟩,⟨Z1638,Z5488,Z1638,Z1638⟩,⟨Z2658,Z7037,Z2658,Z2658⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3975 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4853 u12 12) u76 76) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z5727 u102 102),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z7446 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4168 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1189 56),Z5029,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2194,Z6713,Z2194,Z2194⟩,⟨Z3328,(R (R Z7695 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z473 106),Z4487,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1475,(R (R Z5341 u90 90) u102 102),Z1475,Z1475⟩,⟨(R Z2506 u110 110),(R Z6879 u52 52),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3548⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1680 u34 34),(R Z5534 u102 102),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7156 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4004 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1056 86),(R (R Z4884 u12 12) u76 76),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1977,(R Z5796 u107 107),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z7512 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4299 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R (R Z5091 u84 84) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2279 106),Z6759,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3380,(R Z7748 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z609,(R Z4599 u107 107),Z609,Z609⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5382 u90 90) u107 107),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2560,(R Z6898 u111 111),Z2560,Z2560⟩,Z3606⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5590,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2767 u125 125),Z7220,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4033 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1118 86),(R Z4944 u90 90),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u71 Z2022 71),Z5839,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u122 122),(R Z7568 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4371,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5127 u84 84) u102 102),Z1369,Z1369⟩,⟨(R u62 Z2351 62),(R Z6790 u111 111),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z7787,Z3428,Z3428⟩⟩,⟨⟨Z651,Z4655,Z651,Z651⟩,⟨Z1591,Z5447,Z1591,Z1591⟩,⟨(R Z2635 u52 52),Z6967,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩,⟨⟨(R u1 Z823 1),(R (R Z4809 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨(R u56 Z2828 56),Z7273,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z919,(R (R Z4836 u12 12) u76 76),Z919,Z919⟩,⟨(R u98 Z1859 98),Z5689,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u57 Z2938 57),Z7400,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4128 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z4998,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R Z6455 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7625 u52 52),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4435 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5174 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2472,(R Z6844 u28 28),Z2472,Z2472⟩,Z3503⟩,⟨⟨(R Z701 u110 110),(R (R Z4738 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1644,Z5497,Z1644,Z1644⟩,⟨Z2663,Z7069,Z2663,Z2663⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R (R Z4868 u12 12) u76 76) u107 107),Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z5733 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7469,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4176 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1201 56),Z5034,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2206,Z6731,Z2206,Z2206⟩,⟨Z3339,(R Z7715 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z512,(R (R Z4518 u102 102) u107 107),Z512,Z512⟩,⟨Z1487,(R (R Z5352 u90 90) u102 102),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3566⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5538 u102 102),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2738,Z7174,Z2738,Z2738⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1103 86),(R (R Z4890 u12 12) u76 76),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u7 Z1987 7),(R Z5807 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),(R Z7524 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4319,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5097 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6764,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,(R (R Z7752 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4615 u107 107),Z625,Z625⟩,⟨Z1559,(R Z5392 u90 90),Z1559,Z1559⟩,⟨(R (R Z2586 u34 34) u52 52),Z6910,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,Z3613⟩,⟨⟨Z799,(R (R (R Z4794 u12 12) u76 76) u90 90),Z799,Z799⟩,⟨Z1770,(R Z5601 u102 102),Z1770,Z1770⟩,⟨Z2772,(R Z7225 u52 52),Z2772,Z2772⟩,Z3803⟩⟩,⟨⟨⟨Z160,(R (R Z4042 u12 12) u76 76),Z160,Z160⟩,⟨(R u86 Z1124 86),(R Z4955 u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2041,Z5858,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7584,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4387 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1376,(R Z5136 u84 84),Z1376,Z1376⟩,⟨(R u62 Z2364 62),Z6801,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,(R Z7825 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z656,Z4667,Z656,Z656⟩,⟨(R u127 Z1597 127),(R Z5457 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2642,Z6976,Z2642,Z2642⟩,Z3656⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4815 u12 12) u76 76) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z5656 u102 102),Z1836,Z1836⟩,⟨(R Z2851 u63 63),(R Z7284 u111 111),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,(R (R Z4842 u12 12) u76 76),Z938,Z938⟩,⟨Z1864,Z5703,Z1864,Z1864⟩,⟨(R u57 Z2942 57),(R Z7413 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4142 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1167 71),(R Z5005 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6543 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3302 126),Z7636,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4447,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5316 u90 90) u102 102),Z1447,Z1447⟩,⟨(R Z2480 u64 64),Z6864,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3517⟩,⟨⟨Z705,(R (R Z4743 u12 12) u76 76),Z705,Z705⟩,⟨Z1652,Z5513,Z1652,Z1652⟩,⟨Z2695,(R Z7097 u28 28),Z2695,Z2695⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3992 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R (R Z4872 u12 12) u76 76) u107 107),Z982,Z982⟩,⟨Z1923,(R Z5739 u102 102),Z1923,Z1923⟩,⟨Z3018,(R Z7481 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4260 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5040,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2212,(R Z6745 u111 111),Z2212,Z2212⟩,⟨Z3353,(R Z7727 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z519,(R Z4531 u102 102),Z519,Z519⟩,⟨(R Z1497 u125 125),(R Z5357 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2541 121),Z6889,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2744,(R Z7186 u52 52),Z2744,Z2744⟩,Z3762⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4020 u12 12) u76 76),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u86 Z1107 86),(R (R Z4910 u84 84) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7547,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4346,Z334,Z334⟩,⟨Z1341,(R Z5107 u84 84),Z1341,Z1341⟩,⟨Z2316,(R Z6777 u52 52),Z2316,Z2316⟩,⟨Z3413,(R (R Z7760 u28 28) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z631,Z4631,Z631,Z631⟩,⟨(R Z1578 u63 63),(R Z5420 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u98 Z2602 98),Z6926,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3617⟩,⟨⟨(R Z806 u76 76),(R (R Z4800 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1790,Z5625,Z1790,Z1790⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7245 u111 111),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3809⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4059 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u86 Z1128 86),Z4967,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u56 Z2050 56),Z6073,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7591 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4396,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R (R Z5144 u84 84) u102 102),Z1384,Z1384⟩,⟨Z2423,Z6811,Z2423,Z2423⟩,⟨Z3451,(R Z7843 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R Z675 u30 30),Z4687,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1614,(R Z5475 u107 107),Z1614,Z1614⟩,⟨Z2646,(R Z6996 u28 28),Z2646,Z2646⟩,Z3665⟩,⟨⟨(R u65 Z853 65),(R (R Z4820 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1845 98),(R Z5673 u107 107),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u127 Z2866 127),Z7300,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z4847 u12 12) u76 76),Z943,Z943⟩,⟨Z1879,(R (R Z5720 u102 102) u107 107),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z7427,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4154 u84 84) u107 107),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u71 Z1174 71),(R Z5010 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2166 106),(R (R Z6559 u28 28) u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3319,Z7674,Z3319,Z3319⟩⟩,⟨⟨Z436,(R Z4478 u107 107),Z436,Z436⟩,⟨(R Z1469 u30 30),(R Z5328 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6872 u52 52),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R (R Z4747 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,Z5524,Z1658,Z1658⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7132 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3996 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R (R Z4878 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1945 u34 34),(R Z5790 u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z3032 57),Z7496,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4286 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2250,Z6751,Z2250,Z2250⟩,⟨Z3372,(R Z7736 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4546 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5365 u90 90) u102 102),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨Z778,(R (R (R Z4785 u12 12) u76 76) u90 90),Z778,Z778⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5572,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2758,Z7204,Z2758,Z2758⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4026 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1113 86),(R Z4915 u84 84),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u71 Z2010 71),Z5828,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3114,(R Z7559 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z338 7),Z4356,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R Z5111 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6783 u28 28),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3422,(R (R Z7764 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨(R u127 Z1586 127),Z5435,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2629,(R Z6949 u28 28),Z2629,Z2629⟩,Z3627⟩,⟨⟨Z811,(R (R Z4805 u12 12) u76 76),Z811,Z811⟩,⟨Z1814,Z5630,Z1814,Z1814⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z7253 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4076,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z4973,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6311 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7595 u28 28) u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4404,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R (R Z5160 u84 84) u107 107),Z1389,Z1389⟩,⟨Z2454,(R Z6829 u28 28),Z2454,Z2454⟩,Z3469⟩,⟨⟨Z681,Z4703,Z681,Z681⟩,⟨Z1633,Z5481,Z1633,Z1633⟩,⟨Z2651,Z7018,Z2651,Z2651⟩,Z3674⟩,⟨⟨Z864,(R (R Z4826 u12 12) u76 76),Z864,Z864⟩,⟨Z1849,(R Z5678 u107 107),Z1849,Z1849⟩,⟨(R u56 Z2881 56),Z7337,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z909 86),(R (R Z4832 u12 12) u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u98 Z1856 98),Z5685,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7379,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z4994,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6409 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7615 u111 111),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4424,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1427,(R Z5168 u84 84),Z1427,Z1427⟩,⟨Z2465,(R Z6841 u28 28),Z2465,Z2465⟩,Z3498⟩,⟨⟨Z692,(R (R (R Z4735 u12 12) u76 76) u90 90),Z692,Z692⟩,⟨Z1640,Z5489,Z1640,Z1640⟩,⟨Z2660,Z7048,Z2660,Z2660⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3976 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4854 u12 12) u76 76) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,(R Z5728 u102 102),Z1908,Z1908⟩,⟨(R u121 Z2961 121),(R Z7448 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1191 56),Z5030,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2196,Z6715,Z2196,Z2196⟩,⟨Z3333,Z7698,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z484 106),Z4494,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1476,(R Z5344 u90 90),Z1476,Z1476⟩,⟨Z2507,(R (R Z6881 u52 52) u111 111),Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5535 u102 102),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2719,Z7163,Z2719,Z2719⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4005 u12 12) u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),(R (R Z4885 u12 12) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u7 Z1981 7),(R Z5802 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),Z7515,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4307 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R Z5093 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2280 106),Z6760,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3382,(R Z7749 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z615,(R Z4600 u107 107),Z615,Z615⟩,⟨Z1553,(R (R Z5384 u90 90) u107 107),Z1553,Z1553⟩,⟨(R (R Z2581 u34 34) u52 52),(R Z6899 u52 52),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,Z3609⟩,⟨⟨Z788,(R (R (R Z4791 u12 12) u76 76) u90 90),Z788,Z788⟩,⟨(R (R u98 Z1761 98) u102 102),Z5591,(R (R u98 Z1761 98) u102 102),(R (R u98 Z1761 98) u102 102)⟩,⟨(R Z2769 u125 125),Z7222,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4034 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1119 86),(R Z4945 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R Z3121 u122 122),(R Z7578 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4376,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5130 u84 84),Z1372,Z1372⟩,⟨(R u62 Z2356 62),(R Z6791 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z7821 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z652,Z4658,Z652,Z652⟩,⟨(R u127 Z1592 127),Z5452,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2637 u52 52),(R Z6969 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3649⟩,⟨⟨(R u1 Z825 1),(R (R Z4811 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,Z5648,Z1823,Z1823⟩,⟨(R u56 Z2829 56),Z7274,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,(R (R (R Z4838 u12 12) u76 76) u102 102),Z922,Z922⟩,⟨(R u98 Z1860 98),Z5691,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2939 57),Z7404,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5000,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6507,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7627 u111 111),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4439,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5176 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2475 u64 64),(R (R Z6845 u28 28) u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩,⟨⟨(R Z702 u110 110),(R (R Z4739 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1646,Z5501,Z1646,Z1646⟩,⟨Z2664,Z7075,Z2664,Z2664⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R (R Z4869 u12 12) u76 76) u107 107),Z971,Z971⟩,⟨(R Z1920 u102 102),(R Z5734 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7470,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4184 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u22 22),Z5036,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨Z3341,(R Z7716 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z514 u12 12),(R Z4526 u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1490,(R (R Z5354 u90 90) u107 107),Z1490,Z1490⟩,⟨(R u57 Z2524 57),Z6886,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3568⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5553 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2740,Z7175,Z2740,Z2740⟩,Z3759⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u86 Z1104 86),(R (R Z4892 u12 12) u76 76),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u7 Z1990 7),Z5817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z7525 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5098 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z6766,Z2295,Z2295⟩,⟨Z3388,(R Z7754 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z626,Z4623,Z626,Z626⟩,⟨Z1564,(R Z5395 u90 90),Z1564,Z1564⟩,⟨(R u98 Z2589 98),Z6919,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3614⟩,⟨⟨Z800,(R (R (R Z4795 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨Z1773,(R Z5602 u102 102),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7241,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3805⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4043 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1125 86),Z4958,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u56 Z2042 56),Z6029,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z3181 62),(R Z7586 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4388 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R (R Z5140 u84 84) u102 102),Z1378,Z1378⟩,⟨(R u62 Z2368 62),Z6802,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R Z7828 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z657,Z4675,Z657,Z657⟩,⟨(R u127 Z1598 127),(R Z5458 u102 102),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2643,(R Z6982 u28 28),Z2643,Z2643⟩,Z3658⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5657 u102 102),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u127 Z2862 127),(R Z7285 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3895 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4843 u12 12) u76 76),Z940,Z940⟩,⟨Z1869,(R (R Z5717 u102 102) u107 107),Z1869,Z1869⟩,⟨(R u57 Z2944 57),Z7416,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z269,(R Z4144 u84 84),Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z5006 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z6549 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4451,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,(R (R Z5318 u90 90) u107 107),Z1458,Z1458⟩,⟨Z2497,Z6865,Z2497,Z2497⟩,Z3519⟩,⟨⟨(R u7 Z707 7),(R (R Z4744 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,Z5515,Z1654,Z1654⟩,⟨Z2700,Z7100,Z2700,Z2700⟩,Z3733⟩⟩,⟨⟨⟨Z35,(R (R Z3993 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1926,(R Z5741 u102 102),Z1926,Z1926⟩,⟨(R u57 Z3020 57),(R Z7484 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨Z2242,(R Z6746 u52 52),Z2242,Z2242⟩,⟨Z3355,Z7729,Z3355,Z3355⟩⟩,⟨⟨Z531,(R Z4535 u102 102),Z531,Z531⟩,⟨(R Z1498 u125 125),(R Z5358 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2542 121),Z6890,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3579⟩,⟨⟨Z758,(R (R (R Z4764 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5562,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,Z7195,Z2748,Z2748⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u12 12) u76 76),Z88,Z88⟩,⟨(R u86 Z1108 86),(R (R Z4912 u84 84) u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u7 Z1996 7),Z5823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7548,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4348,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,(R Z5108 u84 84),Z1355,Z1355⟩,⟨Z2318,Z6779,Z2318,Z2318⟩,⟨Z3415,(R (R Z7761 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨(R Z1579 u63 63),Z5425,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u98 Z2605 98),Z6933,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3618⟩,⟨⟨(R Z807 u76 76),(R (R Z4801 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1791,Z5626,Z1791,Z1791⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7248 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4067,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z4968 u102 102),Z1129,Z1129⟩,⟨Z2052,Z6075,Z2052,Z2052⟩,⟨(R u126 Z3201 126),(R Z7592 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4399,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1385,(R (R Z5157 u84 84) u107 107),Z1385,Z1385⟩,⟨(R Z2425 u63 63),Z6813,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3452,(R Z7844 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z676 u30 30),Z4695,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R (R Z6999 u28 28) u52 52),Z2647,Z2647⟩,Z3666⟩,⟨⟨(R u65 Z854 65),(R (R Z4821 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1846 98),(R Z5674 u107 107),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u127 Z2868 127),(R Z7322 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z954,Z954⟩,⟨Z1883,(R (R Z5721 u102 102) u107 107),Z1883,Z1883⟩,⟨(R u57 Z2948 57),Z7428,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4155 u84 84) u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1175 71),(R Z5021 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z6563 u28 28) u52 52),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3321,(R Z7690 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z440,Z4481,Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5329 u90 90) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6874,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R (R Z4749 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7135 u28 28) u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3998 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z4879 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1948,(R Z5791 u107 107),Z1948,Z1948⟩,⟨(R u57 Z3033 57),Z7497,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4291 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z6753,Z2259,Z2259⟩,⟨Z3373,(R Z7737 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4547 u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R (R Z5366 u90 90) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5573,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2761,(R Z7213 u52 52),Z2761,Z2761⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4029 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1114 86),(R Z4917 u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u71 Z2013 71),Z5830,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3117,(R Z7561 u111 111),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),(R Z5115 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6786,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3424,(R (R (R Z7766 u28 28) u52 52) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z646,Z4649,Z646,Z646⟩,⟨(R u127 Z1588 127),(R Z5443 u102 102),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2632,(R Z6957 u52 52),Z2632,Z2632⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R (R Z4806 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),Z5632,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R (R Z7254 u28 28) u111 111),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4079 u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z4983,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u102 102),Z6331,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 Z3242 127),(R Z7596 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z386,Z4407,Z386,Z386⟩,⟨Z1390,(R (R Z5163 u84 84) u107 107),Z1390,Z1390⟩,⟨Z2456,Z6832,Z2456,Z2456⟩,Z3470⟩,⟨⟨Z683,Z4704,Z683,Z683⟩,⟨Z1634,Z5482,Z1634,Z1634⟩,⟨Z2652,(R Z7020 u52 52),Z2652,Z2652⟩,Z3675⟩,⟨⟨Z879,(R (R (R Z4827 u12 12) u76 76) u102 102),Z879,Z879⟩,⟨Z1850,Z5680,Z1850,Z1850⟩,⟨(R u56 Z2888 56),(R Z7355 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32500 ok32500)
