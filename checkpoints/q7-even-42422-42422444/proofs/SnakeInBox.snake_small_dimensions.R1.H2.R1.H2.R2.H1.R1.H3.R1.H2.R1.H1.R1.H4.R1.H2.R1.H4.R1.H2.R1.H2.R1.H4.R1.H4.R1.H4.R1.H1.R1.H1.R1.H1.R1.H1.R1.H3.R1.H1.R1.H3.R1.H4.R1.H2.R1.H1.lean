import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s36958 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490145) (lf 7969849206241004863510) (lf 155653)) (node (lf 6778298403) (lf 10469605404) (lf 891820485338775620) (lf 6778298403)) (node (lf 125907571875973) (lf 139653412798566) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 8781559980984648679432) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 1144000076588236828) (lf 792721502327144480) (lf 106507)) (node (lf 11068532857727317475340) (lf 1026915279752052780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175256455500821782538) (lf 134702523695130) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1007667) (lf 7453232280287582666764) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 1116994971229945914) (lf 8781587017975575740452) (lf 10403094675)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 5682227753418909384712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310388927) (lf 7674539170375017906196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164980977407000588) (lf 125353386082390) (lf 101166881767472) (lf 10478164980977407000588)) (node (lf 69823216705591) (lf 119860189937736) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 6493992579054663139336) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 8191246162823429537812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3309935) (lf 972859989864153110) (lf 1335431)) (node (lf 3691307043) (lf 1035913683047989276) (lf 999917871512141912) (lf 3691307043)) (node (lf 127007083520195) (lf 8486511200076538052698) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293082253) (lf 1026915282369413164) (lf 936836690403262496) (lf 95118293082253)) (node (lf 3288719403) (lf 8043618185729653817398) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 134701181108260) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 1035933476472012864) (lf 882806693175001126) (lf 85771907383428)) (node (lf 105015642841255) (lf 8265123232001670463546) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644776136) (lf 6493920521460625080328) (lf 16644776136) (lf 16644776136)) (node (lf 3178765) (lf 6493992585651732906004) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 1026943867054456843) (lf 7674755358550294872112) (lf 8117288054694580748428)) (node (lf 864796144299327662) (lf 8412724213885960978504) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025212121) (lf 7674593206973476683784) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277119) (lf 7674539171474529533974) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 7046832167) (lf 819749695282135084) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 1103458883646619656) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 7010438364923710062604) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695883) (lf 981884783385329718) (lf 7010528450110397169700) (lf 1695883)) (node (lf 16040452267) (lf 100061330112566) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 7674737324360576057356) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214764553) (lf 1138764) (lf 7453376409769309945894) (lf 2214764553)) (node (lf 136352328261814) (lf 981890277923455040) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 828744803935240200) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375385) (lf 8191102047635353419796) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 1144050654123114616) (lf 107764488405060) (lf 4362346525)) (node (lf 106115691323553) (lf 125351037157452) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 8191147077034557440008) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 7969732112650693017622) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 837755301926486044) (lf 7969732118148251156512) (lf 581639)) (node (lf 11745468587) (lf 900814489246040108) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 1103463281961631756) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718383) (lf 828750301761896460) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 900822189384204346) (lf 7305766427282834440228) (lf 9731940489)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1103496271203270726) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007707) (lf 6272568606372032331796) (lf 1007707) (lf 1007707))) (node (node (lf 120409073885339) (lf 15301927012) (lf 7453277332776530870314) (lf 120409073885339)) (node (lf 105015911211163) (lf 8412724209487914467392) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 7674539163777948139528) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 999900282278887444) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 8264979100320919928860) (lf 7305793463174249873470) (lf 2885984291)) (node (lf 13624713411) (lf 15435874390) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422339960868) (lf 7305793433487435923464) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342673) (lf 828759098526138390) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 7453367393773962166294) (lf 286731)) (node (lf 303109) (lf 1026906483658948636) (lf 972885278631592004) (lf 303109)) (node (lf 1026930679425286276) (lf 1117012562409111638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846534) (lf 8191327221019652587528) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155211) (lf 900814488306286603) (lf 936849888300892192) (lf 1155211)) (node (lf 103915460059301) (lf 8486484153190006341676) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 134702523744288) (lf 14698504387) (lf 14698504387)) (node (lf 13651140118577370775602) (lf 828755799320117260) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013723795) (lf 1144016569262653498) (lf 8781650068370359042084) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 12482871354) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 6493884492663606050824) (lf 6510288983) (lf 6510288983)) (node (lf 140204243271870) (lf 6493974571253223391252) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86322065875085) (lf 139647037456470) (lf 7674701315354766327856) (lf 86322065875085)) (node (lf 96114251527134608588390430) (lf 136352864600136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621479630) (lf 7453223270889304653832) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473717) (lf 8191264177221939052564) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3424627) (lf 828750302701420570) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9150566931048665137180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 9371972930014716657754) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196222757368004680) (lf 7305577262904345001996) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774698310208405636) (lf 1144008871808172043) (lf 1071944679627227168) (lf 774698310208405636)) (node (lf 3154468903) (lf 7379562420672666271798) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1103492970520854566) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 936849886958714892) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 1144019867529101376) (lf 972878685722574886) (lf 5838921751)) (node (lf 135802505322663) (lf 8412724206189379584058) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7305577260705321746440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7305649324896429572116) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 1117015862219309152) (lf 8191327243009885143088) (lf 8117414157133615890572)) (node (lf 1144019321196298414) (lf 9150611991234194735176) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025179297) (lf 8781397851398063046664) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375425) (lf 828750302432985110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 936849887898239002) (lf 11074084997)) (node (lf 7046733833) (lf 8412535047308448284716) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 1103469878763061256) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493358686254) (lf 8781325796003048243212) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 927837190414745734) (lf 1008906378532012043) (lf 7010555471708161441828) (lf 927837190414745734)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 134704671424600) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 7674755338759085572108) (lf 2039929) (lf 2039929))) (node (node (lf 1261056276323024916) (lf 119856096297036) (lf 891803992664358950) (lf 1261056276323024916)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 7674521149379438624776) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 7453250299084138692628) (lf 3195163) (lf 3195163))) (node (node (lf 6510092321) (lf 774704903586414620) (lf 999907981276201030) (lf 6510092321)) (node (lf 106115288670369) (lf 1026940568519524428) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 891813890416492552) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 828753600967917590) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 900805692213133323) (lf 6494001599448057430048) (lf 1630343)) (node (lf 12550758563) (lf 9371846803936382615596) (lf 12550758563) (lf 12550758563)) (node (lf 114912455598217) (lf 1103464382010146836) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 7453205258689818394636) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715081) (lf 12483354682) (lf 8191210142822503530532) (lf 10805715081)) (node (lf 3959840803) (lf 8486529194683838267446) (lf 3959840803) (lf 3959840803)) (node (lf 5839151123) (lf 1103500669518282826) (lf 5839151123) (lf 5839151123)) (node (lf 893021) (lf 7453160227091591118868) (lf 893021) (lf 893021))) (node (node (lf 981886983818403978) (lf 15435874315) (lf 999900283755282474) (lf 981886983818403978)) (node (lf 846779546229620890) (lf 8486529200181396406336) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034767) (lf 6493974564656153624584) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522857) (lf 7453340371076686266388) (lf 3522857) (lf 3522857))) (node (node (lf 3422904355) (lf 864776896133988380) (lf 7453376422963449479230) (lf 3422904355)) (node (lf 14161600707) (lf 125358956118106) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 8191237149027105013768) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 8191147084731138834454) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 119857237147676) (lf 8191327255104513048646) (lf 125905692565637)) (node (lf 56630687899719) (lf 1117015860944044118) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 8781650052977196253192) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 11543863340) (lf 7453340377673756033056) (lf 1155085)) (node (lf 103915728511117) (lf 8486529189186280128556) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 134700912672800) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 7674611223571009454092) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 12885426187) (lf 7010555472807673069606) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 7453115184498247565320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7305631310497920057364) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1026940568519524363) (lf 7453367408067613327408) (lf 121506572230797)) (node (lf 140200686117051) (lf 1026930672914841672) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018385) (lf 738665112659066888) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 936830093333495828) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7453205266386399789082) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9371954881531346681884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 15235375275) (lf 8191020978444014092300) (lf 15235375275) (lf 15235375275))) (node (node (lf 647185) (lf 864791193073483830) (lf 7305658340891777351716) (lf 647185)) (node (lf 7449468967) (lf 8043645207327418089526) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 134702523826218) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 7453340366678639755276) (lf 8523800663) (lf 8523800663))) (node (node (lf 100065692762246) (lf 109960223178824) (lf 7231979452087373643814) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 9372062984415078187066) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 8191020976244990836744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 8191093040436098662420) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1035953267949748324) (lf 936853188446388286) (lf 6375612447)) (node (lf 175926223028256) (lf 704588) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 8191120055436793167880) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506497) (lf 8191075027137100775446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 855768598575562778) (lf 13221601413)) (node (lf 1333122667527847944) (lf 8412553061706957799468) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 57730333810761) (lf 134702523547656) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958119) (lf 7010456379322219577356) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 792723701350400036) (lf 3288473613)) (node (lf 106114751783085) (lf 136351656640566) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 1103489673596534846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307046488) (lf 8781559983183671934988) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269787) (lf 1106006) (lf 909818391173873702) (lf 1269787)) (node (lf 11585104751532957909018) (lf 136352327729216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 6051225685288554807304) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 7969786154746709934100) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454609) (lf 819740899860201500) (lf 972888582535184458) (lf 123708011454609)) (node (lf 869299194036617376) (lf 1144037459110920268) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859779) (lf 999900281473581064) (lf 1859779) (lf 1859779)) (node (lf 3195211) (lf 7453232285785140805654) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110510650499205) (lf 10469212171) (lf 7674593220167616217120) (lf 110510650499205)) (node (lf 26941055131661) (lf 11543429164) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 134702523645972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15973613744) (lf 828752500785184780) (lf 15973613744) (lf 15973613744))) (node (node (lf 14027071633) (lf 102260353220619) (lf 7969876235535350530084) (lf 14027071633)) (node (lf 12282388627) (lf 7379562422871689527354) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 134704133898320) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 6051225691885624573972) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 16644137080) (lf 7453376411968333201450) (lf 18143888236557)) (node (lf 12685107357) (lf 13422395464) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 7305631303900850290696) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 7305793440084505690132) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 9371810766343270563868) (lf 7674755366246876266558) (lf 15235063971)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 7969885227341442498568) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539291) (lf 909828289865531414) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 909809595080851478) (lf 1335429)) (node (lf 125355399856260) (lf 136349911810076) (lf 972888577166475338) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 1144039658134208598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274597) (lf 5903624713299868942348) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 7674737335355692335136) (lf 81000833945388945089052676)) (node (lf 846773498580123788) (lf 7379535399074901999670) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928820162573) (lf 1103489671851704356) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859795) (lf 8781415867995595816972) (lf 1859795) (lf 1859795))) (node (node (lf 85771907383428) (lf 981890277923356683) (lf 7969786164642314584102) (lf 85771907383428)) (node (lf 135802505339063) (lf 139650460008506) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930377) (lf 5534689829625983565832) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 8191075026037589147668) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 1144034161180262490) (lf 7453376415266868084784) (lf 103914654638221)) (node (lf 105015911309487) (lf 8265123239698251857992) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517712) (lf 7010510420318724866056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 5903651740395191353366) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 3288653861) (lf 9371981903129110954012) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 9150621013826612281444) (lf 48933703852103) (lf 48933703852103)) (node (lf 15168258218) (lf 6051207673089068548108) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187975) (lf 12214255627) (lf 8191102056431446442020) (lf 1187975)) (node (lf 12819243183) (lf 900819986804178998) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1103500667773452336) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972877333) (lf 1035937874518523976) (lf 7969849215037097885734) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 8043681241621995257920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 6051207670890045292552) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 891820490707484740) (lf 4228112407)) (node (lf 106115691421881) (lf 15435874380) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714698912) (lf 7305703361494888349704) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178821) (lf 6493992586751244533782) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3539327) (lf 909811794104107034) (lf 1105927)) (node (lf 10994466657705893576714) (lf 8043645201829859950636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99135754527527676485877828) (lf 1103492968507588616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718439) (lf 7674539165976971395084) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 864793392096739386) (lf 909828290805055524) (lf 5435957257)) (node (lf 12953460909) (lf 1116992771199778870) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 1103496271069052996) (lf 15101206729) (lf 15101206729)) (node (lf 1121531563521802424) (lf 5682272796012252938260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957989897477251082) (lf 14630469643) (lf 8191327237512327004198) (lf 85232590957989897477251082)) (node (lf 105016045559963) (lf 8265123235300205346880) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321693) (lf 7010456377123196321800) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 891813891221798932) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453062800) (lf 837755297698627612) (lf 999917876880851032) (lf 1008911880453062800)) (node (lf 5033730115) (lf 1144050653250650188) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 7453340364479616499720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 747680008495218710) (lf 3490125) (lf 3490125)))) (node (node (node (lf 109960357789828) (lf 1008892084880637963) (lf 828755800662294560) (lf 109960357789828)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211803272) (lf 1103478675795738646) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974947) (lf 6272640659568023879692) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1026922976333217803) (lf 8191246171619522560036) (lf 1543675923)) (node (lf 20669939748) (lf 8043645209526441345082) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 1071975466825269336) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 7010456383720266088468) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 51129505521677) (lf 119852807929867) (lf 855785096081817648) (lf 51129505521677)) (node (lf 1564735) (lf 1026930672914759752) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 8191075019440519381000) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440941) (lf 882786897804951572) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 8265042150715703230492) (lf 972881980096708670) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 126459138850916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 7674755336560062316552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 101165136936982) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8191210135125922136086) (lf 548869)) (node (lf 6778298403) (lf 85767678951452) (lf 909834883848290372) (lf 6778298403)) (node (lf 125357748953282) (lf 139654620758136) (lf 125357748953282) (lf 125357748953282)) (node (lf 127008828350631) (lf 7969930263337716285448) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 819749693805658123) (lf 855785095008075808) (lf 221195)) (node (lf 11068532859376786243596) (lf 1035922479141011500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12175256455500754599946) (lf 1103492969715548186) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811091) (lf 8191102043237306908684) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1116994971498381370) (lf 8191327236412815376420) (lf 12013707411)) (node (lf 34638307581975) (lf 900822185827434554) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 140204310257855) (lf 6051252713483388846100) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10478164982626875768844) (lf 126452897726550) (lf 7231979457584931782704) (lf 10478164982626875768844)) (node (lf 69823216705567) (lf 123158724870216) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699612367) (lf 828752500516749320) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 891794097059708948) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3342703) (lf 999881587628425238) (lf 1597575)) (node (lf 6912532515) (lf 8265123215508996046876) (lf 1071978764487688286) (lf 6912532515)) (node (lf 127007486189767) (lf 9150593986731289870426) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 828743704692031500) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293049477) (lf 1035922481624170540) (lf 8191327234213792120864) (lf 95118293049477)) (node (lf 3288719399) (lf 8412553067204515938358) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 90168208719908) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 855785093665898508) (lf 2007269) (lf 2007269))) (node (node (lf 10470203524) (lf 1035933476740448320) (lf 891813892429758502) (lf 10470203524)) (node (lf 105015642841239) (lf 8412697184591615311930) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007624) (lf 828743704423596040) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 828752501322055700) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 1035951068658057312) (lf 7969903263730184568880) (lf 8117414157133615939732)) (node (lf 1144019871287689398) (lf 8486511190180933402696) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123710025212113) (lf 7969741112153366380552) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309887) (lf 8191048005539336503318) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 8781415875692177211418) (lf 4630814725)) (node (lf 7046750217) (lf 100067101294636) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 1103463281693196296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7231799293808627335180) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 981884780365135883) (lf 7453250307880231714852) (lf 1433735)) (node (lf 12819226791) (lf 1026920777310109750) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 134703463465030) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 8191246158425383026700) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972959253) (lf 9328836684) (lf 7674737338654227218470) (lf 5972959253)) (node (lf 16644513974) (lf 1026926274868248640) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 7010438362724686807048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 747678908983590932) (lf 3408153) (lf 3408153))) (node (node (lf 6509830173) (lf 7379472334386467536924) (lf 909835988728627270) (lf 6509830173)) (node (lf 106115557171377) (lf 126450683002956) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 792708308187611144) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 8191093041535610290198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 8191093047033168429088) (lf 1122439)) (node (lf 11611234467) (lf 8265042159511796252716) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614601) (lf 666609718919331852) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 7010483400919983849484) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 102263641702458) (lf 7453340379872779288612) (lf 10805715085)) (node (lf 450611) (lf 8412724203990356328502) (lf 450611) (lf 450611)) (node (lf 1728595) (lf 1103500669249847366) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 6493929535256949604372) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 15301640203) (lf 7969786166841337839658) (lf 120409073868947)) (node (lf 855787295844221098) (lf 8486511185782886891584) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123160135155868) (lf 8191047997842755108872) (lf 123160135155868) (lf 123160135155868)) (node (lf 3375401) (lf 101165002719252) (lf 3375401) (lf 3375401))) (node (node (lf 2886000675) (lf 8412553052910864777244) (lf 7453367415764194721854) (lf 2886000675)) (node (lf 14161584323) (lf 16643981398) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 7453367386077380771848) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7010555464011580047382) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 7674728322658879438870) (lf 548875)) (node (lf 827429) (lf 1116978477548535836) (lf 7969930297422576746566) (lf 827429)) (node (lf 125357547602052) (lf 1144034160575987798) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108016365720846502) (lf 972852293282758664) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 94563100622859) (lf 972878685319921696) (lf 1269899)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 101165808181280) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 7010528436916257636364) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 900825487650652224) (lf 828755801064947750) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1144016568389828666) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 7010393326728413020168) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243140798) (lf 828750302298767380) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 103914386186389) (lf 139646433148939) (lf 7969849220534656024624) (lf 103914386186389)) (node (lf 96114251522628260181950494) (lf 139651399532616) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 139653010940110) (lf 7674584199774221926408) (lf 139653010940110) (lf 139653010940110)) (node (lf 3506485) (lf 909808495569223700) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3506547) (lf 7010483408616565243930) (lf 1335443)) (node (lf 127005875298467) (lf 8412724189696705167388) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177416278150) (lf 9371981937213971415130) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 774704907479523466) (lf 837769595309211702) (lf 6494001601647080685604) (lf 774704907479523466)) (node (lf 4228243499) (lf 864791189114060854) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1103496269055787046) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 109960491532360) (lf 999900283486847014) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 8486529196882861523002) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961290) (lf 7453151213295266594824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 7453223277486374420500) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 1144037459715145824) (lf 882809992917844030) (lf 2214846491)) (node (lf 1581121) (lf 9371972920119112007752) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 6494019600652427411464) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 7305631311597431685142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 999900282681540634) (lf 13221568645)) (node (lf 7046832137) (lf 7379535393577343860780) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745221) (lf 1103472077786349576) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648386740299874350) (lf 6125012663782550487052) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 7305703376888051138596) (lf 1187857)) (node (lf 4362477613) (lf 123157516910646) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395921) (lf 134705074077790) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693419988264484952) (lf 7969903243938975268876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261056275651919880) (lf 123151745384459) (lf 7674755353052736733222) (lf 1261056275651919880)) (node (lf 34638576115755) (lf 123158187999296) (lf 34638576115755) (lf 34638576115755)) (node (lf 990912328639266970) (lf 7969669054559328321544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 7010555462912068419604) (lf 3277083) (lf 3277083))) (node (node (lf 106113677893777) (lf 8043555121041219354652) (lf 108864000032838) (lf 106113677893777)) (node (lf 869299194305118384) (lf 1117012562409111628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892579) (lf 909828288926007304) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 7010510428015306260502) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 85770967285788) (lf 828753601639006240) (lf 1122313)) (node (lf 6862972516324592599178) (lf 11543347244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502109321) (lf 1103469879568367636) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040730801) (lf 7674566187574735667212) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456905) (lf 12482723851) (lf 855774096133701668) (lf 11879456905)) (node (lf 3959840787) (lf 9371972910223507357750) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 972888578441543754) (lf 14698569923) (lf 14698569923)) (node (lf 208915397443676) (lf 7969669061156398088212) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 981886983751221386) (lf 15436177510) (lf 101166479114282) (lf 981886983751221386)) (node (lf 855786745484361882) (lf 9371972915721065496640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701915) (lf 828750301493461000) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7674701299961603538964) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 8412580074508629049372) (lf 7674737351848366751806) (lf 11208532131)) (node (lf 15235342531) (lf 126458467762266) (lf 15235342531) (lf 15235342531)) (node (lf 134155788124324) (lf 882780300735184904) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391835) (lf 792716004769005590) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 891795196571336726) (lf 1106053)) (node (lf 94569074278532) (lf 123155772080156) (lf 972886378143219782) (lf 94569074278532)) (node (lf 56630151012419) (lf 1144037459110920278) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 1071931485487693832) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 24740957921293) (lf 94567060389932) (lf 855771897110446112) (lf 24740957921293)) (node (lf 103915460010125) (lf 9150611975841031946284) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1103478676735262756) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 7969759128750899150860) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 12886040640) (lf 7305703377987562766374) (lf 1220629)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 7674476113383164837896) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 7453205263087864905748) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1035947770123173978) (lf 7674728336952530599984) (lf 88521223348365)) (node (lf 106115691372719) (lf 1035937872303800392) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 6272640657369000624136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 8191327227616722354196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3424633) (lf 7674566195271317061658) (lf 1089541)) (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 9371972933313251541088) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973761226) (lf 666609717644263436) (lf 15973761226) (lf 15973761226))) (node (node (lf 647215) (lf 900819990092513334) (lf 7453232293481722200100) (lf 647215)) (node (lf 7449600047) (lf 8412580088802280210486) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 972870986255499306) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 8191210129628363997196) (lf 8523800631) (lf 8523800631))) (node (node (lf 12215050374) (lf 109960491614280) (lf 7305766428382346068006) (lf 12215050374)) (node (lf 9076653869361651925142) (lf 900825483691229248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 666607518621007880) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 738671709728833556) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 972881985465417790) (lf 2080595991)) (node (lf 1441187619047604256) (lf 14630469708) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622460577) (lf 765686710423339016) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 720658410730946582) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 7674755346455666966554) (lf 11074183301)) (node (lf 1333122667527831560) (lf 7379562415175108132908) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 48933703852041) (lf 1103486371437723656) (lf 48933703852041) (lf 48933703852041)) (node (lf 2089199) (lf 7231817308207136849932) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 855785095276511268) (lf 5435957261)) (node (lf 11879702701) (lf 139650191573046) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 1103492972131467326) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905775325369) (lf 936825695286984716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 704523) (lf 7969930279830390702118) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 139650862661696) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869901) (lf 6125012661583527231496) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 792714905257377812) (lf 3391773) (lf 3391773))) (node (node (lf 105563922071696) (lf 8264961085922410414108) (lf 972891881070067792) (lf 105563922071696)) (node (lf 869298094524989600) (lf 1035953265466703948) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859747) (lf 101164197412872) (lf 1859747) (lf 1859747)) (node (lf 3260747) (lf 7674593214670058078230) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79174032212100) (lf 10470121500) (lf 7969741125347505913888) (lf 79174032212100)) (node (lf 24741897609229) (lf 119858310889516) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 1103500665894404116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 7010501415318493364236) (lf 15973613744) (lf 15973613744))) (node (node (lf 14027202705) (lf 981886979388424203) (lf 882795693897973796) (lf 14027202705)) (node (lf 12550824099) (lf 864793388137316410) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1103503968992739416) (lf 52232775720983) (lf 52232775720983)) (node (lf 16376365244) (lf 6125012668180596998164) (lf 16376365244) (lf 16376365244))) (node (node (lf 15944730714125) (lf 17046757502) (lf 7674755355251759988778) (lf 15944730714125)) (node (lf 12953559213) (lf 109956934762568) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 7453205256490795139080) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 7453367392674450538516) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 900805692481929244) (lf 7969903271426765963326) (lf 11476983971)) (node (lf 55530505150531) (lf 126458870415456) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 8191246156226359771144) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244383) (lf 936849887629803542) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 8781559988681230073878) (lf 1597573)) (node (lf 1026915284114751620) (lf 139648446742556) (lf 8781650089261079969866) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 1144040757645852758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 6051198665889813790732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 1026915279751708679) (lf 891800694129475616) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 837769591349788726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 1103500666968145956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 1026926274868150279) (lf 8191147093527231856678) (lf 85771907383428)) (node (lf 101717107859607) (lf 981886979388653626) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 5903624711100845686792) (lf 136354476007624) (lf 136354476007624)) (node (lf 3514795) (lf 720657311219318804) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 1144034160575987723) (lf 7674737344151785357360) (lf 121506840682637)) (node (lf 140200551866551) (lf 8486484168583169130568) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517664) (lf 7231871349203642138632) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440955) (lf 7010456384819777716246) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 828753601236353050) (lf 2483134469)) (node (lf 2617548809) (lf 9372062967922403770396) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 9371981942711529554020) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857051963562) (lf 6124994649384040972300) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433745) (lf 12214951990) (lf 747687705076613156) (lf 1433745)) (node (lf 16040468655) (lf 8043681236124437119030) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1103503966308384816) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 7674728317161321299980) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214780937) (lf 1117002668079775816) (lf 855775195645329446) (lf 2214780937)) (node (lf 136902151184567) (lf 8486403099391829803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 6124994647185017716744) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 7010510426915794632724) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 909834889216999492) (lf 6375596055)) (node (lf 106115691421873) (lf 16643981388) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976446263456) (lf 7453277314084833198088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195205) (lf 828752501456273430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 9060401163) (lf 8781559990880253329434) (lf 73735)) (node (lf 10994520702001000833034) (lf 8412580083304722071596) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455614661) (lf 1103496267042521096) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 8191048000041778364428) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 936849888569327652) (lf 3288604689)) (node (lf 11879686289) (lf 1144014369366655030) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 1103500669115629636) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531563521802424) (lf 5903633724897170210836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957989897410068490) (lf 14630871130) (lf 999890383721447462) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 8412697187890150195264) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 7231817306008113594376) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 909828289731313684) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531856) (lf 102265050841116) (lf 118759604682840) (lf 123158188531856)) (node (lf 5033746499) (lf 14630469718) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 7969849198544423469064) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178833) (lf 6494019608349008805910) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576454) (lf 1026906483658555403) (lf 7453250305681208459296) (lf 109960827576454)) (node (lf 59926403915789) (lf 136350985551916) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 134702523662358) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1026922978950807610) (lf 891802893152731172) (lf 1812111379)) (node (lf 20669939732) (lf 8412580091001303466042) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 134705073422430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 7231817312605183361044) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10477894764999764770828) (lf 119856096297046) (lf 909828291610361904) (lf 10477894764999764770828)) (node (lf 35738356244535) (lf 1035937872303718472) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 720650714149552136) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 7453376399873705295892) (lf 3457325) (lf 3457325))) (node (node (lf 15235113123) (lf 8412616103305648078876) (lf 999903577860980798) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 136354743648356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 7969903241739952013320) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375457) (lf 7231979443291280621590) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548871) (lf 3539297) (lf 855766399552307222) (lf 548871)) (node (lf 368677) (lf 981870486714155036) (lf 7969930296323065118788) (lf 368677)) (node (lf 109964384813188) (lf 1026940568519524438) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805726941351) (lf 8191291192222633558024) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 837764092583575563) (lf 891813892027105312) (lf 352267)) (node (lf 97318390292645) (lf 8265123224305089069100) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 909811795379175450) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 747674510937079820) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 972867686445547556) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 8265042167208377647162) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348809) (lf 6124949611188743929864) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 6125039689778361270292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223397517) (lf 126453166162006) (lf 7305766433879904206896) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 125357748158536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373646) (lf 7010501413119470108680) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391797) (lf 7674755343157132083220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3482023) (lf 6125039693076896153626) (lf 1204363)) (node (lf 6912598055) (lf 8412697168098940895260) (lf 6912598055) (lf 6912598055)) (node (lf 927851487757353094) (lf 8486529214475047567450) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047258185) (lf 7010429357724455305228) (lf 7047258185) (lf 7047258185))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 972865487422292000) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 8486340043499488362550) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1103478676869480486) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 882806691430170636) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1116998269764829248) (lf 909828290939273254) (lf 1237015)) (node (lf 100617327796375) (lf 8486484160886587736122) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007624) (lf 7010429355525432049672) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244301) (lf 7010501419716539875348) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 1117015860944044039) (lf 909823888732012592) (lf 8117414157133615939724)) (node (lf 1144019871287689390) (lf 9371954905720602493000) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025212065) (lf 8191102041038283653128) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326271) (lf 6125039690877872898070) (lf 3326271) (lf 3326271)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 7453277323980437848090) (lf 9463472261)) (node (lf 3288637449) (lf 819749695953223724) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 1103464381204840456) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 7453160222693544607756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 981884783653765174) (lf 7969759141945038684196) (lf 1695879)) (node (lf 16040452263) (lf 1144014369366573110) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 134703731900490) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 891789699013197836) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972860937) (lf 119855827861580) (lf 7969885243834116915238) (lf 5972860937)) (node (lf 136352328261814) (lf 1144019866924712000) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867210) (lf 7305586267904576503816) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424537) (lf 6494019607249497178132) (lf 3424537) (lf 3424537))) (node (node (lf 53328528777233) (lf 774704902915325980) (lf 936857586492899398) (lf 53328528777233)) (node (lf 106115557171361) (lf 139646433149004) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876195) (lf 855785093397463048) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 738672809240461334) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 864776899690758172) (lf 738678306798600224) (lf 1237127)) (node (lf 12550774955) (lf 8412616112101741101100) (lf 12550774955) (lf 12550774955)) (node (lf 119310502125705) (lf 134702523580428) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 7231844329804901122060) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 102259682131979) (lf 7674701308757696561188) (lf 11879456909)) (node (lf 483379) (lf 8486511180285328752694) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 972886379418288198) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 828744804740546580) (lf 1007725) (lf 1007725))) (node (node (lf 837755303000948874) (lf 15301959780) (lf 909828291207708714) (lf 837755303000948874)) (node (lf 855787295844221082) (lf 9150593972437638709312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 6051252706886319079432) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7231979442191768993812) (lf 3408169) (lf 3408169))) (node (node (lf 3422871587) (lf 7379562406379015110684) (lf 7674728344649111994430) (lf 3422871587)) (node (lf 15235326147) (lf 17046683734) (lf 15235326147) (lf 15235326147)) (node (lf 134155788370116) (lf 7674728314962298044424) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424599) (lf 7453277321781414592534) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 882787997316579350) (lf 286739)) (node (lf 6778363941) (lf 1144000075715411996) (lf 8191291226307494019142) (lf 6778363941)) (node (lf 125357748953220) (lf 1026943867054456918) (lf 125357748953220) (lf 125357748953220)) (node (lf 1071983720075411622) (lf 8781623031379431981064) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1400971) (lf 11543830572) (lf 999900283084193824) (lf 1400971)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 1103500666699710496) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7305676342096147333132) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 12885426183) (lf 7453250308979743342630) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 12482953274) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401673) (lf 7231754255613330292744) (lf 5973401673) (lf 5973401673)) (node (lf 140203706269886) (lf 7010483405318030360596) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 121506572230805) (lf 1008926169741606923) (lf 855780693203468336) (lf 121506572230805)) (node (lf 106115691405495) (lf 981894675970048072) (lf 106115691405495) (lf 106115691405495)) (node (lf 139652943790286) (lf 7969732104954111623176) (lf 139652943790286) (lf 139652943790286)) (node (lf 3522869) (lf 8781559987581718446100) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7231844337501482516506) (lf 1597587)) (node (lf 127005875364007) (lf 8486511165991677591580) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035941177349128326) (lf 9372063002007264231514) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251))) (node (node (lf 774704907278172292) (lf 837769590141796363) (lf 828753601907441700) (lf 774704907278172292)) (node (lf 7449468971) (lf 105565330604086) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 972868787232243750) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 101164465848332) (lf 8121147447) (lf 8121147447))) (node (node (lf 100065692762246) (lf 13422878792) (lf 101166210678822) (lf 100065692762246)) (node (lf 135801968320663) (lf 9371972912422530613306) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 7674512142180183867400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 7674584206371291693076) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1144037459110920203) (lf 891817192172601406) (lf 2214846487)) (node (lf 35738356162593) (lf 9150620998433449492552) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961617) (lf 7231889363602151653384) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440961) (lf 7453205264187376533526) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 7453340374375221149722) (lf 10000375941)) (node (lf 1333122667527847972) (lf 102266124582956) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 48933166948361) (lf 1103475376321282056) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584176538181550126) (lf 6272586616372495335436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 7453277329477995986980) (lf 1140957193)) (node (lf 4362477585) (lf 125356540198966) (lf 4362477585) (lf 4362477585)) (node (lf 101553310987325458780586000) (lf 16443179112) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 8191264172823892541452) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261056276323024904) (lf 125351037075467) (lf 7969903258232626429990) (lf 1261056276323024904)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 8191029983444245594120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293467) (lf 7305703368091958116372) (lf 3293467) (lf 3293467))) (node (node (lf 123705863938193) (lf 8412490002516081475612) (lf 1071965575314260038) (lf 123705863938193)) (node (lf 869299194305118368) (lf 1026943867054456908) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007363) (lf 936849886690279432) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 7231871356900223533078) (lf 3490121) (lf 3490121)))) (node (node (node (lf 139273) (lf 85767007469579) (lf 7305658338692754096160) (lf 139273)) (node (lf 1417261) (lf 981879282807177260) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 1103472078591655956) (lf 119311039013001) (lf 119311039013001)) (node (lf 1949904) (lf 6125057699778824273932) (lf 1949904) (lf 1949904))) (node (node (lf 14026940553) (lf 12483387450) (lf 7305793448880598712356) (lf 14026940553)) (node (lf 12550856883) (lf 9371981917422762115126) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1103512764146368586) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 8191029990041315360788) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 16644104312) (lf 7453340383171314171946) (lf 1286173)) (node (lf 12953559227) (lf 9371981922920320254016) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701911) (lf 7010483398720960593928) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 7969849205141493235732) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 8486367050803601473564) (lf 7969885257028256448574) (lf 11476967587)) (node (lf 14161633475) (lf 136354072559706) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 855785094336987158) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 7674755344256643710998) (lf 1138821)) (node (lf 125355869642914) (lf 125354795368476) (lf 999907975907491910) (lf 125355869642914)) (node (lf 56630687883331) (lf 1035953265466703958) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 5534689831825006821388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 981879282806915079) (lf 7305793446681575456800) (lf 42334217805837)) (node (lf 846773498580123812) (lf 9371972904725949218860) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928820162629) (lf 134702523777060) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023635) (lf 8191120057635816423436) (lf 2023635) (lf 2023635))) (node (node (lf 237589) (lf 105562176667712) (lf 7453277330577507614758) (lf 237589)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 8190984947447971807240) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 1117012563415990362) (lf 7969876242132420296752) (lf 103914654638229)) (node (lf 140200686117047) (lf 1117002666804428872) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 6494001586253917896712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 972858890352525332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3449251) (lf 6493992588950267789338) (lf 872488965)) (node (lf 1035927981531652230) (lf 9371972895929856196636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 9371981940512506298464) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973761194) (lf 8781316788803793485836) (lf 15973761194) (lf 15973761194))) (node (node (lf 81605370723245044590002182) (lf 100060658843659) (lf 7674593222366639472676) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8486367065097252634678) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 134702523875376) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 855760901994168332) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780949) (lf 981894679258415176) (lf 7453340380972290916390) (lf 2214780949)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 5682272789415183171592) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 8781388850795878055956) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1144039658134208523) (lf 999903583229689918) (lf 4228112411)) (node (lf 1441187619047604256) (lf 15033172044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714764496) (lf 828759097586614280) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 7969903251635556663322) (lf 13221666949)) (node (lf 1400875) (lf 864785691555921964) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1103489669972656136) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958095) (lf 7305604284502109274124) (lf 1958095) (lf 1958095))) (node (node (lf 2214731785) (lf 1144014369970962486) (lf 882806693040783396) (lf 2214731785)) (node (lf 12953460911) (lf 1026920777310191670) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 972881981371777086) (lf 14027448521) (lf 14027448521)) (node (lf 136905708437720) (lf 8781650055176219508748) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85231410240267290920763402) (lf 1138774) (lf 8191291208715307974694) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 1026926274868330560) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 6272586614173472079880) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 855785094202769428) (lf 3440925) (lf 3440925))) (node (node (lf 123156108116112) (lf 8412535038512355262492) (lf 999913478834339920) (lf 123156108116112)) (node (lf 1597507) (lf 1117018059967332428) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7231979435594699227144) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 7969741119849947774998) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900799099506311300) (lf 85770967367708) (lf 8191102054232423186464) (lf 900799099506311300)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 972858891627593748) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1704112) (lf 7453223273088327909388) (lf 1704112) (lf 1704112))) (node (node (lf 7674638256168252833928) (lf 1008908580172857402) (lf 7674737337554715590692) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 105565599039546) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 999917872787210328) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 6272586620770541846548) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 17046683659) (lf 7969903260431649685546) (lf 18143888187405)) (node (lf 12953559197) (lf 981894675969966152) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 7674566185375712411656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 7674728321559367811092) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 109961632350236) (lf 909831585313407038) (lf 12013854883)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 891787499989942280) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277151) (lf 972878684648833046) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138823) (lf 3260783) (lf 936831192845123606) (lf 1138823)) (node (lf 125355869642884) (lf 981870486714236956) (lf 972891875701358672) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 1144050653250650198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 6124985642184786214924) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017453136196747268) (lf 1026915282100977708) (lf 7674755349754201849888) (lf 81000834017453136196747268)) (node (lf 846773498580074636) (lf 102266795671606) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 972867687720615972) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7010555458514021908492) (lf 1728691) (lf 1728691))) (node (node (lf 10470203538) (lf 1026926277217255488) (lf 792724800862027814) (lf 10470203538)) (node (lf 135802102669479) (lf 1026922976333447226) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163400) (lf 6051198663690790535176) (lf 15034163400) (lf 15034163400)) (node (lf 3547567) (lf 6125057704176870785044) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 1144034161448697946) (lf 7969885249331675054128) (lf 121506572181645)) (node (lf 140200551866543) (lf 9150566955237920948296) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738332016672) (lf 7305658325498614562824) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522875) (lf 7231817313704694988822) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 7046750245) (lf 7084369473998944649260) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 9372063008604333998182) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 6272568601973985820684) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 100064618528822) (lf 6494019616045590200356) (lf 1695889)) (node (lf 11745452199) (lf 9371846809433940754486) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 134701986414640) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 882782499758440460) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959255) (lf 1144024265575612488) (lf 7453367402570055188518) (lf 5972959255)) (node (lf 12886417590) (lf 9371846814931498893376) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066955) (lf 6272568599774962565128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 7453232284685629177876) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 1144040758518464614) (lf 936856486981271620) (lf 6375858207)) (node (lf 106115691389105) (lf 17046683724) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013430876934635680) (lf 7674638242969750470664) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227973) (lf 7010501420816051503126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 819740897712504843) (lf 6125057710773940551712) (lf 188423)) (node (lf 10994520702000933650442) (lf 900814488574951468) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119310502125765) (lf 1103500665089097736) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 8781343810401557757964) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 864793392365174842) (lf 101166076461092) (lf 5436088337)) (node (lf 12953460881) (lf 8412697182392592056374) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 972885279906660420) (lf 14027399313) (lf 14027399313)) (node (lf 136905573990584) (lf 6051207677487115059220) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 102814874558611) (lf 15033491552) (lf 8781650069469870669862) (lf 102814874558611)) (node (lf 105015911276715) (lf 8486484164185122619456) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 7305604282303086018568) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 936849887495585812) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 837755298369716252) (lf 1071975470918910040) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 15033172054) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134568226422340206628) (lf 8191210127429340741640) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211601) (lf 7453250300183650320406) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960827576452) (lf 1116978478555529244) (lf 7453277327278972731424) (lf 109960827576452)) (node (lf 11068262641749675245580) (lf 139649520484396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 1103492969447112726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7010510422517748121612) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1035930177937129530) (lf 909817291662245924) (lf 1812127763)) (node (lf 169328146415636) (lf 8486367067296275890234) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 5460866824533992112136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 7305604288900155785236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164982626875818004) (lf 123154362794070) (lf 936849889374634032) (lf 10478164982626875818004)) (node (lf 69823350956091) (lf 1144024264971223112) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 6125057697579801018376) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 7674737328758622568468) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 8486403079600620503068) (lf 7674737355146901635140) (lf 1351717)) (node (lf 11953940561512800755716) (lf 139653278580836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798886) (lf 8191264170624869285896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408225) (lf 7453340372176197894166) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155659) (lf 3375461) (lf 7305793441184017317910) (lf 155659)) (node (lf 6778363941) (lf 1008892084881031196) (lf 936856481612562500) (lf 6778363941)) (node (lf 1026930679425286276) (lf 1035947767908483158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 936823496263729160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 864785690750451723) (lf 909828290536620064) (lf 614411)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 972862190162477082) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 8781397853597086302220) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1144016568389681163) (lf 999889284209819684) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 9371846811632964010042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 6272523563778688778248) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271902) (lf 6272613642368306118676) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506840682651) (lf 136348502523990) (lf 7453340386469849055280) (lf 121506840682651)) (node (lf 96114251527134608856825886) (lf 126457259802696) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 139653010940122) (lf 7305649318299359805448) (lf 139653010940122) (lf 139653010940122)) (node (lf 3424565) (lf 7969903248337021779988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3359091) (lf 6272613645666841002010) (lf 1335435)) (node (lf 6912663591) (lf 8486484144393913319452) (lf 6912663591) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 9150612001129799385178) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 7231790286609372577804) (lf 8121032777) (lf 8121032777))) (node (node (lf 702640716170477700) (lf 1144008872412823596) (lf 999887085186564128) (lf 702640716170477700)) (node (lf 7449485359) (lf 9371783759039157452854) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 909828289194442764) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838725143) (lf 1116998270033264704) (lf 936849888703545382) (lf 5838725143)) (node (lf 105015642742935) (lf 9150566947541339553850) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7231790284410349322248) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7231862348601457147924) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 1117015861950873696) (lf 936845486496284720) (lf 8117414155484147122316)) (node (lf 1144019871287656622) (lf 8486529204579442917448) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025179345) (lf 747672311913824264) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 6493974572352735019030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 909828290133966874) (lf 10000343173)) (node (lf 7046832165) (lf 8264961094718503436332) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 1103466580228128776) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291503) (lf 7674521151578461880332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 828759099465662500) (lf 1695919)) (node (lf 16040583343) (lf 12214517814) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 134704134553680) (lf 1712209) (lf 1712209)) (node (lf 1144050661371723958) (lf 8781541968785162420236) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5972959241) (lf 119852807847947) (lf 8191246172719034187814) (lf 5972959241)) (node (lf 16644571321) (lf 12885606464) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867162) (lf 7453160220494521352200) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490073) (lf 828755799856988180) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 972886383511928902) (lf 53330676293661)) (node (lf 106115557105825) (lf 1008926169741606988) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 882806691161735176) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 6494001593950499291158) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 8781388857392947822624) (lf 1368199)) (node (lf 12550791339) (lf 8486403088396713525292) (lf 12550791339) (lf 12550791339)) (node (lf 119311039013061) (lf 1103486371706159116) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718415) (lf 7305631306099873546252) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 102263910137914) (lf 7969849213937586257956) (lf 14026940557)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 134703462809670) (lf 5839151171) (lf 5839151171)) (node (lf 1007709) (lf 7010438369321756573716) (lf 1007709) (lf 1007709))) (node (node (lf 981870491076804746) (lf 15436144742) (lf 936849888971980842) (lf 981870491076804746)) (node (lf 855787295844155546) (lf 9371954901322555981888) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 6125039683181291503624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 7305766418486741418004) (lf 3457321) (lf 3457321))) (node (node (lf 6644097059) (lf 105563585773596) (lf 882809987549134910) (lf 6644097059)) (node (lf 13624729795) (lf 123159932829786) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370084) (lf 7969876220142187741192) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490135) (lf 7969786155846221561878) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 7674737329858134196246) (lf 548899)) (node (lf 125905692565667) (lf 10469687324) (lf 936857581124190278) (lf 125905692565667)) (node (lf 1630279) (lf 1035951066443415638) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 999873891047030792) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1663115) (lf 11543085067) (lf 101165808025632) (lf 1663115)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 1103503965234642976) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 12886007872) (lf 828759099599880230) (lf 14161240211)) (node (lf 105015777091763) (lf 119859250413626) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901719) (lf 7305541231908302716936) (lf 8120901719) (lf 8120901719)) (node (lf 1148553160883421374) (lf 7231844334202947633172) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 103914386186381) (lf 1008926172627337306) (lf 7305793455477668479024) (lf 103914386186381)) (node (lf 106115691405487) (lf 1008916274136924232) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 8191093033839028895752) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7969930269934786052116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7305631313796454940698) (lf 1597603)) (node (lf 819750800901554310) (lf 9150593952646429409308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 16040681643) (lf 7969660049559096819724) (lf 16040681643) (lf 16040681643))) (node (node (lf 253969) (lf 837769595577647158) (lf 7010510435711887654948) (lf 253969)) (node (lf 4228243495) (lf 864791189785149494) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 134701315325990) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 7305766414088694906892) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134634630) (lf 13422911560) (lf 1071957877524906022) (lf 10134634630)) (node (lf 7010591510958326464662) (lf 9371981919621785370682) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 7969660047360073564168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 7969732111551181389844) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 1144037459983581280) (lf 909831590682116158) (lf 4228128799)) (node (lf 175926223028272) (lf 9371981927318366765128) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961569) (lf 7453250292487068925960) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473729) (lf 7969714098252183502870) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 8191210137324945391642) (lf 11074117765)) (node (lf 1333122666856742920) (lf 8043618180232095678508) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57729259970569) (lf 1103478674856214536) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 828747003226963980) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 7969786163542802956324) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 126456051843126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 12349038696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161176) (lf 909804097522712588) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1261056276323008520) (lf 136348502523980) (lf 8191264187117543702566) (lf 1261056276323008520)) (node (lf 11585104751532957909034) (lf 126456722931776) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 675614717875765256) (lf 1810525) (lf 1810525)) (node (lf 3326235) (lf 7453277320681902964756) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454621) (lf 100066027552796) (lf 936859785516154954) (lf 123708011454621)) (node (lf 869299194305052832) (lf 1117015860944044108) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007331) (lf 972878683709308936) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7305658333195195957270) (lf 3162443) (lf 3162443)))) (node (node (node (lf 598025) (lf 10470088732) (lf 7453232291282698944544) (lf 598025)) (node (lf 26941055131685) (lf 1144008871808434220) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819716) (lf 738671711003901972) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1949872) (lf 6493992581253686394892) (lf 1949872) (lf 1949872))) (node (node (lf 11879587985) (lf 102263641784378) (lf 7674728330355460833316) (lf 11879587985)) (node (lf 12282388643) (lf 9372062982216054931510) (lf 12282388643) (lf 12282388643)) (node (lf 119860928987282) (lf 1103500669920936016) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 675621314945531924) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 16643981323) (lf 7453367404769078444074) (lf 18143888236565)) (node (lf 12685107373) (lf 9372062987713613070400) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 7231844327605877866504) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 855765300040679444) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 9150449837458353291292) (lf 891817186803892286) (lf 12013838499)) (node (lf 15235375299) (lf 139652607492186) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 7674737322161552801800) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 891813891356016662) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 7969903249436533407766) (lf 1204357)) (node (lf 1026915284114751620) (lf 126454307012636) (lf 8781650087062056714310) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 1117018059967332438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 5682263784414951669772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 882793494874718240) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 7084387493895012302902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1103486373316771876) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 765688909446594572) (lf 2023603) (lf 2023603))) (node (node (lf 172037) (lf 105558888153099) (lf 7674638259462424887334) (lf 172037)) (node (lf 105015777091735) (lf 136351925076026) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901705) (lf 630578721601978376) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 1117012563684425818) (lf 882802290967740464) (lf 121506840682645)) (node (lf 140200686117039) (lf 1144024264971305032) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332287299617) (lf 828753600028393480) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 999880488116797460) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 7453223280784909303834) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150620974244193681436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9372063005305799114848) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973564586) (lf 5682272791614206427148) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187979) (lf 12214919222) (lf 7969741127546529169444) (lf 1187979)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 909823890007081008) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 7305793435686459179020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675913) (lf 1008916276754251848) (lf 7674701309857208188966) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 900825484362317888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 5903633718300100444168) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326223) (lf 6494001592850987663380) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1144039659006836836) (lf 104465953521726) (lf 6375596059)) (node (lf 175926222913568) (lf 15301640268) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764448) (lf 7010555456314998652936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457347) (lf 6272631657866327261206) (lf 3457347) (lf 3457347)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 8191264180520473935898) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 1103490769484300296) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958063) (lf 7453178237092054122508) (lf 1958063) (lf 1958063))) (node (node (lf 3288473609) (lf 1144014369366392843) (lf 891813892295540772) (lf 3288473609)) (node (lf 106114751766673) (lf 1035927976699150390) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206735) (lf 1103490773510832196) (lf 15101206735) (lf 15101206735)) (node (lf 136905708437688) (lf 1071933684510949388) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590831888008332066826) (lf 14630838362) (lf 936839988938145830) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 1144019866924793920) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321741) (lf 6493947543058389352456) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 882806691967041556) (lf 3490077) (lf 3490077))) (node (node (lf 123158188531868) (lf 7379535384781250838556) (lf 114361558171728) (lf 123158188531868)) (node (lf 4765294659) (lf 1144039658134208588) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 7305766411889671651336) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342667) (lf 8191102048734865047574) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900799099506311300) (lf 85767678558219) (lf 747685506053357600) (lf 900799099506311300)) (node (lf 59926403964941) (lf 125355869110316) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882211819656) (lf 134700107366420) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1007735) (lf 7969732107153134878732) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 1008908580441292858) (lf 7969885242734605287460) (lf 1204243)) (node (lf 837769598262853778) (lf 864793388808405050) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641372183) (lf 134704670769240) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 828747003763834900) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521685) (lf 119855827861590) (lf 909820590197129258) (lf 51129505521685)) (node (lf 12684992669) (lf 1008916274136842312) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 7969714090555602108424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 7969876226739257507860) (lf 3391789) (lf 3391789))) (node (node (lf 15235080355) (lf 900805693153017884) (lf 936853183077679166) (lf 15235080355)) (node (lf 11953832472922519257092) (lf 139653010145376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65428391780391) (lf 8781541966586139164680) (lf 65428391780391) (lf 65428391780391)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 8191327228716233981974) (lf 1204359)) (node (lf 1368103) (lf 1026906483659030556) (lf 999913473465630800) (lf 1368103)) (node (lf 113812943986883) (lf 8412724223781565628506) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047274569) (lf 6272559594774731063308) (lf 7047274569) (lf 7047274569))) (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 909815092638990368) (lf 95117487743109)) (node (lf 1433647) (lf 837769592020877366) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1103503965503078436) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 7453277316283856453644) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10000416900) (lf 1026926277485690944) (lf 855785095410728998) (lf 10000416900)) (node (lf 135802102669463) (lf 1144016568389910586) (lf 135802102669463) (lf 135802102669463)) (node (lf 16644833497) (lf 6124985639985762959368) (lf 16644833497) (lf 16644833497)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))) (node (node (lf 6936696433977169445004) (lf 1026943869403299936) (lf 891809490222497840) (lf 6936696433977169445004)) (node (lf 140200551833775) (lf 9371927884122838220872) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944727638820388896) (lf 7453232278088559411208) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211583) (lf 7453178242589612261398) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 7305676349792728727578) (lf 2483200005)) (node (lf 3288653833) (lf 7379517379178834346028) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 134704670924888) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 6493929530858903093260) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 100061329932299) (lf 828755800930730020) (lf 1433739)) (node (lf 12819226795) (lf 12214435894) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 134702926594110) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7453376395475658784780) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972877321) (lf 622603) (lf 7969876236634862157862) (lf 5972877321)) (node (lf 136352328261814) (lf 12885524544) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 6493929528659879837704) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7969741118750436147220) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 1144050653854679160) (lf 972885284000301124) (lf 1318945)) (node (lf 106115691389089) (lf 119852807929932) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 7969786148149640167432) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 7453223278585886048278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 837755296490422283) (lf 7010501426313609642016) (lf 319495)) (node (lf 102816082665643) (lf 109962706092076) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 134699302060040) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718415) (lf 6272613637970259607564) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 900822184887795723) (lf 7231979450987862016036) (lf 5436219409)) (node (lf 864788446912544912) (lf 8486484158687564480566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 134703328591940) (lf 15101206673) (lf 15101206673)) (node (lf 1040507) (lf 6124994653782087483412) (lf 1040507) (lf 1040507))) (node (node (lf 120407060603027) (lf 15033524320) (lf 828759099868315690) (lf 120407060603027)) (node (lf 105015911276699) (lf 9150566950839874437184) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 7453178234893030866952) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 972878684514615316) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 8043618171436002656284) (lf 122058139566174) (lf 2617548835)) (node (lf 13356277955) (lf 15301640278) (lf 13356277955) (lf 13356277955)) (node (lf 13134550210374361710628) (lf 855758702970912776) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 8191120063133374562326) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 1144000076319801372) (lf 7969786161343779700768) (lf 1138699)) (node (lf 11068532859376786292772) (lf 981879282807259180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 134700241584150) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007715) (lf 7305658327697637818380) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 1035930178205564986) (lf 936838889426518052) (lf 10134659219)) (node (lf 20669825044) (lf 900822185156345914) (lf 20669825044) (lf 20669825044)) (node (lf 103367511405016791359471638) (lf 5534653800828964536328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310388959) (lf 7453178241490100633620) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10478164982626875817996) (lf 123151745466379) (lf 972878686393663536) (lf 10478164982626875817996)) (node (lf 69823350956087) (lf 13422477384) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 6272631650169745866760) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 7969885233938512265236) (lf 3211569) (lf 3211569))) (node (node (lf 303139) (lf 9371846795140289593372) (lf 7969885260326791331908) (lf 303139)) (node (lf 125907571876035) (lf 136354877866086) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 909801898499457032) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440993) (lf 7674701301061115166742) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p36958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f7607993d8a7b71f0c3e8c83f0fa14f6604682b501914f5e16d80c8a7ab03bc0ea53d38792074a9e8c067056e03229e7c44909994f360da808301fa0c0c99453cb806a026a39ac0b50e6a1fdc410864ca793127c02d83db087a106239bc73701694f1e37b838aa4bb165492e472d8e5a02d29e2c129163d4f0e1ef8404a783014c08c53bf85b20f3a9dec34d07094eee02680a6a773165426853b78dee0e223d0c81f0f414c6e00880b526361c429dac7f70ee504c60328130a75b06d404193ac825f019407f812e8f7b20b43de53b383da0a629d8c0ff26214ebe032812e8f971e9c3e5529b83264a6a9d6c38502aa4eae3d187f70e994ea69b593a7a5d64d7299ad33501694e96027828b274707b410953a18e5e02d298ec34d016a4c740aa539f87920d1a92ec0b509a24974396539d857619b29cdd375076d4e6607282dea64b07ac99253978d920d1a12bc34d04ad14b62a884e50ace14b29cac56718654c1e0339306a7270ae41d25391810a095a126d36b049a1d9c41b538f85960eda9c6c37d075d4e2e4298799908a1e629c4c81f0ee14e1e0319385808e4bda9c1d36b27030b94976529d80c6011c94e537f85b2084a9bec7e10f4e1caa212c069096a0f7c212537b8ee61fdc394537981ca0a3c16f537781120394147933ca6eb20cc3d65373856e08ba9b8c6cd26df1bac418884510851d9e4128766a62b019498a5307856e4c1a9b6d2ab0b354dae35386cca6d30a3c0d4536790a61fae42287eaa6cb1ab4366830704820eba9b1c6430cdd20ce41a8832a6c31cd405a535f89b216f296ec2e505f51e5e1d792dd0f2d1bf6358856d0df94d7617282f8a6b71854921530d81c64c32427c851109e4bba9acc4b901914d5e2628588a6ab03b433a531180ca4c429a9c3bf24ed1d7e02f87330ebe02d43228228a6a309649a7c0b526361db23b5c83d0ed54d360f185f904514d2e416875ca6930c5c099c06502654ca602e80b5265204aa9a3c8510f2d4d1607893438b66076a9a0c2f9267f4bac36640a9811202a2391c83f0e45491e34486eb248e209a99ec04f01494cee41f876ca673073c1e95337835605c405a8099266b1cb441e8720a667011402381a68e2f1f2c05a87170e6d1cc639880b48f8b20b43e2533187b613dc20e532f811e4cb625980c8a65720b439c53298e7220b43984781816a1cd438ac2cf0e2a1e02993c04f04254c36044819326194c961618067062a08ba991c81f0e954c8604480a68e9320fc3a4531f897a16323e0c83d0f814c763a4931b907e1cba98cc3c1074905a60458168a62f0384039531581fe04b239dc73b103e1d7a3b0c7150ec14c4e0228072a6230c5c096421d8ec202d438a8734842b085400c821ca61f11ac982416b8116041c0b5530d809a0292985c0bb07514c2603382c3260f07ac117530580c601e2981d2350d954c0603483df08514bfe00d92fd805e084a97dc04b24a54be637d871f909e1c7c420c8410dd54bde0748072a5eb022c0b552378d4e48da3cac6590e111c7638e8794a59f4b3c3cb52f383ea07dc34f52f18ab2070c2cd52ef8d4e4b4a961d2c30f2d4bb617d92eb90621e164228784a5d34b342cc471990661c643d683aea5cf0b241d752e58d7e1a8419d86d6a5c7131c33852e1818e162a96fc6bf0d420cec36c52dd8e3e1ea296dc6b30df94b660e483b0a5af1ea43c7c8510f1d4b560e383b0a5a71b7c37e47878f0e0ec438c87aca5a3213c967c8510f054a0e37592830f0d4b36263866ca5970b8c964c227060d20a64148688a58f1aec38447478f16053c38dc71b0e8d4b16037850d1a951fa642887e8a587214441752c181de0b7a36ac6a10da94afe38c879306111f8e42887e2a57b1d5495dc8350f0d4ae61e792b785ba0b5406452b58d721424959c12909f94ac61ba86f2a55f0afc13552ad8b324aae41988350ffd179635185e4a5531acc1bf8306a54f005c0168404a54b07bc0f68368a54707b4144826aa5430e441b2529f80c64a760758072a4b70f9c92d529b81fe046294cd2991c0610ec6f85299a51a381c21f8deea52f04640158218a52b0dbc1b45293817a1612948c3730de54a3e05e81d4a51b114421c8df4a51701a4212407580c603a403a52898f8e4a1e40f873aa50b1bac4059283906a211a940c1ef03e21a7a93fc0690976109293ec6bb0b0d49ee03486d50d7a10b293cc06301e211b403a527781d2074a93ac66d0cea0aec939c4c5019149c608284eea4df3e4c77684f51f011b6e35e86daa4db03a40ea526b81d249a60318072a4cf03a4031846b00e9499605c81d88dbb146436e52638d421b72930c06301d601da92fc4cd0f82497641e87daa4b7023c25d848aa4b316c43795251811e0f849285257896a01a422d83df084d495603184b508c6109a929c06301da11a403a52518966122a927c6eb075e210c42287aaa49b1ab428a86cea4970ddc37952498a561bac3f4924790a22102922c1f304d5490e36685dd248320c4404c845101148fe13f923d8dd61dec4128848a4771544296523989a6136c06452378d9a1bec91ac82f2467214442752318d56143c367522f8d321a543078609058a08ba916c6ad0d9d48ae33e82f8a4531b8c173837b069d489e0f982bd046d13262a886e10ace139429544598a0a132422c5225844e093222cc41108b1) (ReplayFast.packedGroup 6 0x1eca3cec7b50f391e363da878c8efb1ed43be47698f6a1da23acc7b50eb1200640188008fdf200c3f747e790061f9a3ecc8030fb11f3640187cc8eaf200c3ab43dd904a0f7240bc825102d2036412880c8e272144389481390a2204a3d3c7a710451fe63d387f88fc31e9c3f047bf8f4e1efa3fbc7f7104120663fb88188feb207c3fa4711907e1c423ddc83f0f751bae42686ea9087212c375482b90861baa413c8490dd51ede42386ea8d1320ac3444713904e1a221eec7b707b9004638980108e231c4400853e1869a06d41558384a6e7019c9b9452d8dc214b237ec6df0df94abe04692ae8db71a8436d52a3811a4a8a245c08f091502b604480ac8bcf1a8c2f3422f80ce08ba11bc067046d08ce03382328463019c118423580ce08d2135c08d04d549160469244884f01a4213407b80c601ea052c089014902ae04480aa8bd71a8c2f545e98d4617a203bc06300ed1b5e35086d68db31a8436c41678116059a0b2c08b02c910a60348428885701a421553bd8d7a1b5293fc3e724fd49860249260a4cf012c933522780ce489a9c2c2c726b14cf611f8d5ea4a734ac0b98d10a3d302147408f3d04e203ec0b9825b271205528f1c5d100611dee412877aa2e70dcc14a41a181c602249f080b480f304cc03c419f83421bc40cf516d809208e48614a9780be3a3c7a4907b2082036c3b9c073028645d23b6c24120b11cbe397817102de38aa397ce6902e63c4a209c085069a09743b987f70e5202d40008096825b019409641dd84e209bc73a40b5810a06d41a68a9702a901e60ee8413226a461c826916d1ffa017c15180830366078c8b8909101b64c5c758827102e209643b68773107e1fdc3978729016a025c019803d23c6018c03c925308be47c425091e8a2e308e4843d3f921c5104e2099045222a45847f28083036a0d3407e82af03c60c0c12e876d0ee620fc3fb879f0e9a4ef40aa83ab038205b493b907c88270a9498b841300be421c8208fdd1d1e034411c90c300924fe483d916f827a45d4039c08300c601cc03c80ed08d611948b9916f22e2125c01e84a1266d421e152808503c6421c7cf8e45036a0d34068827104ba1dcc3fb87290e9a4cf47d68171012e00040aa533da7f208e47df508783c602141529327210e395c81880d104e20eb412c876d107e1dfc1675087860606e40f18085054a0d3412e876d107e1e7c9de83ab075a0cf48435327947a08e49358049206d28f607483030372078c04282a5069a03f412e876d0ee620fc3fb879f0e9a4ef40aa83ab27c5104e1528063221a40f47e88e81010a06d41a680fd04e2096c3b987f70e9a05540b8817320de4e1479e41dd83ba507a053c08901c6029a1c3c5b303ad07762098a3d222a44346cf903d1fa202141a681b501fa07740ad8155070e04ec837438782da021415280e30e960e1ca07914e870f1db441f879f0e5e0e1a3a5c0850112097412d81e104da4cf485941dd869a0214152874b103e1dc412e825b03ba078413693272165503e09f8739229928f6209940f14794ff6041816d0326055407d8ee8a02f051480b4a3da8260abc04181b5147a0d340f1825d0eda20fc3cf93bd281a0eac19e53bb836a020c0ad941101fa3f9251ec0891fba36bc09d907b01c604dc7a4819327751ce62d481d48827507c51e8413281e44548868d9f207a3f4474082a5010a0d3406b81b5006a09c412d876d0ee620fc3fb872f0efe1e7c394809702da05c48378387229e1ce41d581d70b5204fc8a64739854a0b3a1c3c0d700b60a9405a93fd0ae6452c1c383ab027e075c2d9914c88275054a0f8a3d010606d42099115221a367c7e88e81054a0d3402d80d701fa00d4138825b0ede1db43b9882d107e1fdc39c879f0e5204ac9de838b012e04ec09f8571075605b4837914d229e1d762d481d6882706d4041805f055e509c6dd91611fca3a7c1a681e301fa033401a825d0ede1db4416883f0e261d743978011045202d41ea84130bda12748cc842d80d210b2a13c2af00be06d4041852728460d340f1825d0eda20fc397879f277a0e2c11f82cd0dea351c05a9421093a50962c68dfca84708fc6d75421855e15cc2b893cca83f44d48c3941d847e376251eca3d282b40f4a09cd5f047e411251ed415010606d4a0981b501060abc51e91611fca0d340f180fd02b62a5e9c4825c947b0abc51e83ab047e2a5aa0dc5a90b154eae947858a952f06d40418daf1a8e0d349de80fd2756056a51ed411047e36bc688834d04e22a5c51e941986de0d9aa08c2af036a020c11f82cb1b5e351c1a680fd2821505e329870ca82b505481e83031f3d505604181b5281e504e88a910d1fa23a04152834d01fa09c4a08c15b04b64e269c4874aa81f0c0c7f2823f1a8d1e8e3fb87a2a81b45ec11f8dcaa8174494a04c3031fe11f5e3d387d6a80f00b4205540581164fbaa01c02f0815500605e858ca62703ac989534fa69e09729ffc063009201da9fec0df094602d2399c73301694fee022926aa62f01140319316a7f3012493553f787920cf29fac049253d4fce022929ea7e303cc25a80c8a7df03cc9f6c4b701914fae0759334a7d313dc5df53358042006403952f7a66a026a096c12d002e4bda03ec04b00f94f9e0429328a793016c043871727914f963a487c2a7c705b40e953e182da029a9efc3db0905)) (q (ReplayFast.packedGroup 6 0x424400090872082395c818827101a24cf49fc9353206e05b48b7508784ee0774843907a84ef40f413b910ca123000498b93e31b764244a08907ca83b12d4945541585f21e14a09c7ab075d50460a0813b1e9e4ec47f25091a69242447f281371e9d4f8e98b800127c636bca088f4927623f74848813b20f550469a481371fb94f8e98b941127c50676073819d2641504611f82411bfd503e1ef928aa81b00bc20353f18d421bca9f1c27720794f2627b812a8fcf127425084a51bda380403487e6a66312747c284a50fce3e328fac4a31c021c146fe41dd84ee000412091f5213e090411f823903c607749c38dfea5b70f7c21641dd854207747538f5b04e203440b980390ed5077615081dd04b24ed439492db01a23b3a96dd2db24d64fe49a98033279239d20eec27103ba4fe468851f5847e4cc48fa93fb28194f7e0c981d2a3eb08fc8fa53cf8042084a8fac3bf01c64c5c8fa81d2a79b156c20953cb86920e829e4c16d012d4eee2f6842ca77305549c4825ca75b013c9904c7d98fa1bca9bdc04924d14d362f9933787ae1062998d3171ae54c9e25a842ca5ef064c9904cc5998a1bca93bc04526413c4e734872f24ee3c4a96dcd1124a649dc695529789b219d293bc039012d47d60cc819b22a33164379513d8e0a0b1c1d347e7858e032213bc00104ee41bc89e91508d131f9c344516d809e45060739320a27b449406d81ab05424c5c740827102e245bc8598049260a49a4076914b22da3cf49d88fd100ba04f48a6846b08ca44f48a0803d092e128491d516d826a45b28c3c0e7015145c61ef8408a2df00ec0f0876b812e4dec12c4277854209dc740827101a21dac8a8cd9f049645423b5d3871e7a05cc01c80970e421dac12c81e127f242ca8b6d3491fa1104e37587b3076109de13b80010826449265bc3e507c61a7a3a5c1b70e59104e18b90911fa23cf49fd81371b3d0b360cc819b0de5029e02780a684ef4fec6cf827721223cf213bc13702663f4212dc30700f31e3c3c1400180f20c0412d805f0e960b348c3904522c232dc74f82ab069a06d404181e304ba1dbc3b8933b276a4d2c99187a10e5208a41c586af22da41f40b880cf02b202d420993a10ae6000413b86450df2026442985530f9d45b68c381e3059e3d3c9c391a48eff011c93442cf82e60cda166c74b04b60b34167907b0472430c3bf8daf027605047ee8f4901fe2a5e029811e8eff3a3c83d9041054645b43bf8fdd025e2a5a3bfc2a301a245b402f916e859f0b3412d82a30e96078c8b8933b0efe47d482690311cae0eb40678271059d47d612d80790602078c151874b22e209043b887a1059a47d49f083ad213d45c612c929704e2395a166c25b059a421e11c823f21864fe46d74fbf81e2138251ec7b725764d72166c25b0e9601e41808a3d059a08e411f903727f2357a166c1e305464a5c3b887a1047208fc16690871bb10b3611f823903c64f841d582cb059a3efc6888d89082605b492980ff27813efe93b926b02da01242098e74947b096c3a58079060228f48268f9f264e4cf251ec1e305464a5c3b8933b26461e8411f8a3d22e2376251ec23f04720214151805f069a06d49f0838b059a1bd49d0849d147a351c9dd85272842509251ed3f9147a3efa94bc25d04b20d341388eb08e97096c98b874b234b36ec12191a48e974c5c12d874b284549ee2178522a12301340c980a68e97096c98b80790e9649ec6ec9091027605047fe8f69009a4a3607f811ea4f7078c1518301047e35cc6af83ad069a4f848f4c25d0f3f4cec3cf474ba83a078c1518239047e36246af804f014e064c0d080fb1a550cde07d80b4865f0cbc34b833684b701e4180903d226a443488a834d055606d43a58e8123d209c4068825b0ede1dc49da932b26461e84394838b27c20eac1d6906f24f6367c01a809702da075c9468fd101fe4f0412290b2a51b03f4095815b027e15c48a685a9229d49ee74080d1221a09c481e93f924ee42cc0b681e108251d2e81e9135036a4434155834d222a01e418093171b3e1d2c83783ad070a05043cf8f3d2676013412e825b001a09b49d6816d01591d2e81e81b5069a1d2c93d81931e7949ee81e834d036a1d2c0b682ab01f605549d6874d05964ed412d474b81c60aac0e9874b07561dc43d0838488270aac209523b81024bda3afc2b10ebd48de067933690a3129c9e440b5855602d212bc08504ad213606c93ce9097128c9dc4849810e4f7a423c2af27992116030934c907f12a4998483d8dbe48da41ac6a124f520b60299296905701a49f8482981024f2a412c0530425208e36f92da9043114c94646dd8d421b72297c6e10a5d14ae370852a82ab020c0aa409b8102026a04ec08101390966042825882af020c0ab415b8106056a20cc0610831025e040809688ff021c23f441780c2105a20ec0610839106e030841a82b3020c0ac422980be08a2095c05d025511f6043847c8903021c24040998102026212ec08504b9120e04384828df31b7c37c434f8dc60d3a298c6e10a61207e370923a86ab1b8c1aa43538dc60d4a1a8c6e306a11bee36f86fa84b7021412d4815906a20a2405c83510291f9641a87e48f2720d43c94745906a1d12401c83510151f3e422882a8eef21143bb4753908a1d4a008c82d00211cb641e872c8f6b20f43e747b38f6a) (q (ReplayFast.packedGroup 6 0xef49d88d4701fa1f9c05e80e51a2205c43b693b91b120d241d083a506020c641878dff0bc647d49b08761045217b42f9842b1bd9178e08f802b005a041410c869f0b86178c21684728fcf0ef415c82a91e2606ac0f1805f010a0b7c136825926764e8408f80250fcd3c4e02680531a223c4c6c4506f9fa204bc6a34fd183c60aa41a6825d0ee21e8407e8303016a07049f04fad9ae606ac6959441026a5094a21472f8002514c000819d253a1cba789c1710ed91cbe154872f27ea40c477f903727e6395c0ba876c8e5f4fd415481e300be3c4c98b872f21b13c4e9fa80eb00c6021498992690e5e00540198f3d1fa20ae41de942905be3eb4136825926764ed49d0872926623c4c04b81351c8940f60ce82a903c60004077906f229a03bc15481e3207a357c695914f02da510c1e081db0b6616ac6fd8dfd027206dca12514fa29e372a859c1391bf540f615493f5207a40dc859816d0eda4fec72b50b3a386411a81ed3f501de0aa40f190b302da40f49a982b9078246440ed85b10b5647c40d38371074219aca0fc6c30e0d47c60318089008a48e403b503d81de4fec8bd903ca16703bc8e190b2a3d34c5ca2351c381de0f240eb91a189b201ea837c00101de067415481e320de45369c38d5f18b244d41e08dd922970d348f491c2a1b33a9c3b690d8a0df00040ce906f1b9600040ce906f208e00040ce906f01de452c98b944705720f04a26514b81de42ce98b91a1288d41be154906f1abe4fd49fd914f206e395c0b6876ca0df0f2465480ef0552078c02f808520de34ac0e981db02da510c15c93491a8e06cc09c8dfb0b5237f4251941ea0df03bc9fa93fb22f6453c0b6903d9e7a3f46758876d21c53cf605a943301f61db47154ec98a320d1a654c1e31bf2414c7c291cf01de4fec8bd8ec9059e47c20ced0b31b3e0674837814102763cf40978fd085230fac1f4869e833b42cc6cf8ca9000240f406c80cd22963a048a68f3d261a064c0268291033a4964a2881d6a29b03bc0a29125229a0f249a1503da07a44928a7c0ef27a540f68598d9f000240f479e83c901de32a489ac1db03a615840ca86f2a07b03bc02d903d01f604dc0a291251fa245341e493d303b605b42d985a92296453c0db84a3263a4d2489a531d810a0aac98e50b380024a74859534f810a0aac1a6934ea16700049fa90b303c203ac81e8f3d01f650f4837813502de44947e880b5285244d2a1ec00127ea42cc79e903d03c203ac9fd8e81059e44d48bd9124a1874fe4a1e90c2a8af013497b5455996e1012a29c66b0c6d51461e386f2a89f12d42135059a7f240dc11e9058a13b427406780dd1d91427673480d3213951360ed85612897069c1bb82dea8934e1c6e55447a35e078ca175445802e4ebaa21cdd9066e34aaa20cd2b02de35caa1fc2b901de0f0416f5177848645daa1ec23d22ed50ee251872ca1fb08ec121937921f950e62d581daa86f00ac08c543587861bca80cc243203150bea178ea6a86739d41678f2aa8634b5c1d7542f859e3d6aa16c04d015150ae3338706a84b351c6e593b1284a34ac1a480fb277147d625291f4a83f507c9d05429a622005c93454278b8a17928bdc3c105724fe48bd542585720ef418b83a0a847194c31b4fad835606cc7d65191874a0e9c1b89190a8434fec722541f85be4cec1368258a8230f24823540b85760b7a9a9d1af03c64cf605a80fb1eb549ce03280c8a407031c27051c387560f249f08301262a502a8d2c04d26414586072804f22c1468e1a681b502a946861e081d2a3330e9c8c8c2ed06d145ee9a981dd05bd45be15c93eea2c30a3c05451158b9618e2848c3d7082d421e32a80c883bb0ddc14d4001800207748bd507d80ae10127f2c0652709077600081dd22c90c8e19583230d3d3d3e260842c9b770b1c9394773898210aa13bc5c50c710776000904704ee078c151877304e209649da80d1010a017c00081dd035605c499e936107e600cc01e8dcb23764bec8e784a12386117c98247738002411c0008ea703ba000498b8dcb028204ec7ad812f1fe102761ef807389824a2a000c001212201cc88a9161013a41f43b994111b751dce74f91150552411483e8171019e1db4866808300be01247a793b11fca49a498280ed234204f48d1846b08ca46448cc803d0ee53d3e74f91150552411483e8171019e1db486680490106017c7a78039028649a498291a301da11ac23291a1232246643b9c497094248da3b6c27322dd027604e91a48ed706540cb86f287e700d4066876a813b45840f182a900be3a7c9fc9353219a0a5c0b6803b04e609648b7876f276a034c39491a1013a4bec9c39191208a020c7a780fb002218e41f985c514ed01ce848800104ee421c3b680730ee6050409d8f4927623f728bac2e5069d1dce15181e30ee600d499e4773828238ac9d8813b1c8901ce06d82a300be480c7478daf00e63f749d893111e92005c3b94073826a04f47a49175008e01ca90cc4970131480ea109203283e00e41208f8b27624062901d4210066078c0d5808301b606fc151805f026a04f49018d111a5637ec138803d04b2378c99d93a1023e0094016840508ce03d43f38df8a40704f4019941f007a0904982921908d6480aa10c2a303c64cf4a0fc2411d9d4f8e75f85f31d9d4cf606d817104e21daa843c2770546) (ReplayFast.packedGroup 6 0x4f5a801c36f0de53ff6330865f0192073426f85b89fe319840644fdd8ca61c1a7e8d375076107360e680c89f5b0de41d84fa3a68e1d427cdc2650c693e3637586770d9d3e2e2e285e69f131b8c42082e5268e0d527bdd36f0d953da613283629eb7194c3364f4987223ba279ec2d90ce13c4e1bc8ee98ca61c22700c2e506a937fe9b786ce9bf71c0c1b24dcb810602046b9c1c702fd34ae29687ed19db20cc3674ce9896e137c0644cd3857e0d841d44cc58112038c0644ca9802e084a642c3df08ba4a2a641c051264131f61a6838a98b331f40d98c5898fb31f47cd81bb209d31f60dc81b5037a3e8a62cc1b7036a400a415c7230f851f9e07893ec8ee3017427b883f251204aa3b7c6a304311db62e586328e5f0a941d693610f460e12344c56103510d2e1a5919d089a463a1a5c4370882465219bced10bf23afa167c55d02ce005c990425d820e05920d0c5ef0c9102d6069803d092e026a036c16502d2043c2a24001800201b405a910c833b0a3437940b5816a45dc6d7419380a202a205ad0c320f603ac94e8f4924d204d400b93af1fb901b60d0806d0002514c05a81a1000242741a593f301ba37e205ac193016a51220c9c0b5208e02d40d080cb033a000412e82cf066e1a2415c83c103a6076c8c885610b561cbc0c981a68e5f0f0415c872e8d1347a46e542cf8b660b3c2f1c3c103b50b3e6e59279008a511a12ec1a1016a1db405a8193a62e372a05ac1a10196067400083c904ba02d49e9929d03b6064c0ca8c591a22034c92c8df884bb41646af40b580020f240d080cb033a078c05a93d303b605b49a4825d2342510a05ac6890342032c0ce81e300020f2405a938718b244d205ac3c9059e4d0c05a43f388da01ea167cd471dd2178c9fd917b059e3ff205ac0fd07e61dc405a876f22f637ec09c8d2a8ee305b48e192528edf3da409c91f287e702449fd90b307e51a260d080010d1206fc06e909d27e637e2344c1a100020d2c3b781a10d1200023b7c1a100020d2c0d0819d00021dbc6e593170ed91dbe65480d30792032c12e81d303b615843b7917b1a211dbe9fd819922a11a2634494488edb473c0698ea68d13032c94e83c91bf2034c9ef8d108bc750846a343f39a564fec715434b9ae64fcc84e425d8196078c65480d304b90cde8e88f5b02723fc212ec3c903a605b4a2193fb1c560cdc75841a18342178c0ce825d025e0fcc1a545f78ba6478a2fac5270b0915e62d38573896e162a1f9c13b2031097612e81410697090c84f425d84863e2a0d0c5e3033a00040d0825d1dfe504464180ef226909760778137028a411c7cf90550792076c2c785b30b52414c82b825d2692413212ec4a3190a0aa40f1805f010a06f49b08733276a1fdc3fa825d04b20d2c13683f32816416a1f9c1bd0dee193c2fc85f50bee15dc2bc84e50d1213fa0d0c00101de178c0ce81a107e61f9c2b981d303b6065c0ca85b3198a03bc0e98195032e4ec463e813f19d21bca2b9c001033a178c0d087e707e603bc0f181d303b605b40cb81950b6616ac4158c7d262a0c043b6866b0552078c02f834d036a4d3c12e876f0ee24d2c99187a1045205641c585730c8a486a415c0fd027e3c4a3f3c2a903c60f043f343f3800206742f181a110560f0415c80ef03a606840c9816d0552078c1f9482b905603bc0e9816d0326065c0ca876d01de0aa40f1805f069a06d49a780b504ba03f43b7877126961e8466982bb07e7090c16f826d07e63b3a669c2a903c6334c98a830104520e2c3228ced0de5334e80a84a5203520ae15481e30fcf0f248a591ae859b03bca2b41a181de0b3441587e703420ae41e081d303b646442d885ab19a6069c397c371074219ac1958706834320ac39782cd01de0aa40f1805f235e0d340da934f04ba12743b89323034237fc700942e8343078c0d0942e90570b3407783c91056076c2d993491e7a04dc80b4f3d9dd204fc7c3482b879203bc0f1805f1bfe074c0ed882b0b620224a25482b9bfe03bc0e981db105605b42d985ab1e7a3da47c48f7b036a12b49a74dff81de0aec0e981db02da16cc2d58dff1e7b03ec0a28f13816a47ca6ffcf691f1a3e240da84b1269d0b3607782cd05720f040e981db0ac2512c669c2b921f91f9e3978ff0859b0b340f191af285e0b348d781a103c603bc0e9816d267906860f182a9069a09743b887a1036a0eac1c2830128123d6c09880fb002e0682397c1371eb50b3607783c9059a0ae40e981db0ac2512c07783c9059a076c15c81d30ac24d249bc81991bfe31f2166c3c901de0aa40f182cd0fce3da4758817307e609b439747e7879203bc9e981db02da158479e81a7051a1cbe9ce82de859b0f2407782cd009e1cbc11d90e28e5f0aa40f1834d036a09743b881d3264605b40aa80fb0fcd0b361e480ef0552078c02f872f26f23c4c66982cd27a53c4e15481e300be0d340da934f04ba12743b893231bfe380604481d3019201949fe4dff826e1f9e11d8f2a8e5f03bc15d81d303360664397876d99a61bca397c1b5269e068407d8f85094a3e322f1c19d0552078c000903d0e5e357c6b98fad1b96357c2f180f30552078c3b68dd905720ef46ff82df067a19ac13683011c0209642f8876f269608a23b6c2a91e263f449468d468bc7372c6fc906f1bb20ae41548f13035631640f1805f010a)))) (q (q (ReplayFast.packedGroup 6 0xacc9e354b1836603f409554af80ba06ec9b054ad87de1a7aa55c2a9045152a60dc812aa94f038403b477584b21dd43d38648a8ff51fc32454a58392062e7e886d08247062c09154a38c561a7a946c36d2519528608a8a14a93f0454437549b9e523cbc27a8edca92f019c11880270191525641888090bb551a635d86d4a85b0db437954078cb21b0438353278d521b2a8cec475264e11e28bbc0472609445634282fca09715842dc500b8d860e543854fdf8d4e1b2a7d0d42d03453e762e28277233a18ca783c5c30bc93b662f385e500ae45da71bc5c504c218d24adc5510ad614aa4a4c3ff080200c24a1c017280d23b61bf83b0918b014405648bb811e023488a4891a90a0002440c7b725760be2000c00111d9054e3f184fc8003525444088bb112251d44398ed9293251d4a3889490a4e054c00089410db1000604580891c9e025401280150a32046ca3485b30b52412c05b801500ee023c014808d011609dc0008409128604a446249499db25264a3a808f011a022c00089410db21464047808d04ee51c40448029002a10244ad855d0b5a25ec4a481291c85256e01280150236256ca3880bf011e022c7838549075216a471b48bb917625c2723c3790f2b1b043ca498f84f23a22440c8bb110225c24aac2070bc122064408954918b02240458e43129224ac2948d351f4211247ce48819db2220446285651c8e26bc4c74e47811e022c2af85489c873f7c723848d1c853f7e24884932015231676c9495118a26be35d86d6918b3b64a3880c1017e0ea42c588c4933b1af436b48c5811a022c82591b5069a04a47ef4881a92a3b6406080bf0116525c2c2949b0d760ea44c7904b236a0e0446281531101263e4d7898f0ada26724d7c5670ae226baa4ec1291fed526e76c86d6a93302fc013822ea92f3b6436b80c1011e022c34a86bb0b161532a4ac8bb1db251cc46953fda7fa166aa39c6d71283023c04686930c7122ee44888bb28e621cc76c808f01120054046802704ee085c4a08095040a39c2a39d47512bd49360448025002a022c08f81a69177224445d808f011651cc2a7855112b649342a4854b105e25542b284e30fc64ad2a39c58f0dc6023c04694730c7e09dc4b254938c861beaa48c6510cdd3bde7858ef702e2388aa47c55d1e0d52360df817ca9170bec77cc78d10761b3a77ac089002a02340138219053538de77a8ef9069a38daa44c5dd290f20343c4548586e6022404682d90531520e171811505f5520617182faa8eb0dd4044808b28e951fe3fb9360a8fb3c0c0b88e1a9c6f02240458e371df151ee139826f1d3951e63c2935ca8ef39cc13890c89e0f023c045857f0a913bd60468ef528ee05c40b98f06a8ef3bd4044808d1c3e05bc72f54758ac2073c0d254739176257c9b7924c9db33b6445d8375204a0f240448025002a0234045811f034e153c2af829912b60b8ca3982f9040a2242a39c6e10f1a250444886410dd53b667708ed911753b8608a88729db3009400a811928e2023404588ed05ce0bec3c1878f12aa1ae409483091dc20d3476c50258112009400a808b023e067a7ccc015004e084a71bd02506063b647cc81751c6d51c60128130a04b022404590251de605d472550278ede0a6a77ac089011a022c726902702ea3bd2462c99d07022312a37c29b28db00540138218a8c70c2495fd4670d993c36047808d28453be6044808b1cc73be4a318f0d02e6398a815d2bf10a93be677c902aa8d7519c18454698112022c8148e4f02ea3bdaa33c71d107539660ba816f1cb1205640a8854a8cb194c3384ef99df205d4728546382de05c47125461857a07cc118545f856e516a341c6790d0613ea13dc7850f9e09ec17f41f983f207ec34f545d810a0a849b0545b83d608c2a2cc4a707b610749ed8482a8af03bc1e482dea8a717e420d544d849644b2702c5930b2e3812a25c6af0df5512607780c8a88f3d742248f56a887130c2155441856a0a14a1ec1ed04d5213e427882ea48349043665433a7f603240458368a85f12442468e26a84b38bc09f8e14a843122c31d430d81e2038c7164305860a19f418654118a5211f20aac1b301fa0552a04c2b905bd4ff64008842a7f7023415f80c8a7e70b0c11753ed8b4a066c0ec53df821a4bd29ebc05700614e460f0827327214f4e362869ea77312bc2f78418a6a7031c05e8231003201da9a7c1070261465625d9194a6870d8415f83a0a67b0d84957533186f209541b1531381ca02a2951d2bb0f594a361c682ed06c549e691a92d2a3eb47d41e9521ba4661be28fad16f0b7947ce2df85dc9027204c40351f18ada1bf48f4c59b23c7200442b51c38d7e1b5a091c10102c904760918017023946be1bc86fca3430afc1d3519d85824a8a8cac3e7084d45ee350924a881b1b7c41344038806006c206517787c210128a8c6d50d26179a8a7c2e30f1a0be28a6c1bf0b6d452e2b591358aa2166a886c37d06a543f635186f2a1c707f417c50d98ada141c2cd50c385c60dfc18443e38d32179c2f2805707c61012859d05b0f364aec96e509f84ca4a5284ec3710de541ee2e28632a0df1a44379505b810602147005059839e0f3282bc55f02c2151a82ac56b0a5d414e3438354a09f1a9c367504d857e0e9281ec7bb0fb9406e0e4859ea03317242e380309b9715646e5501785a6) (ReplayFast.packedGroup 6 0x53a41e48f36a447019c031801f0026047c68f949f1fd70dd4a7548cda5ca0ed491086d30d423faca7d8241047a007c009811f00d2018c0109369244634846948d1d077a17cc10c8d2529ae0c0c4665223a6d203140318013004204d4a4f9513244654446c05513818a018c0098021079235e46b295118b0a084ca86c55f25214da600f8013023e03140328063004234646a68d3f1a72527c2c283c30792084c2af9368a9f70194031937f1a9d3fae00f8013023e0194121823f26fe3fac77783c929bf05047d9537f803e004c08f937f00ce018c7a181371b4d4dfe00f8013023e018c010937f29ae0864a6f8d331b2204d411c8d7b0792370aa6fc13704763cca9bfd4fd025222da910c6d70d7a485ca6f915d12ce17cc8ef493180d2019c031806f1b3a37d411e82411b0e4dfc6dc43b5876a131c034806500c6543491094fb25be11dc36a88b3242e24c4094901ea9f7543ca86833d29f5543e35f86d4a44354341da922100d2018c704843d2421505617194149f6b13d47da550d876a131c034806308ee24da858d0b1048a444aa85c06900ce018c21c84531b39542611c823b1b7d541ea4382f8aa0b44f430855019f82363409d9060a9f308fc0a28f20a9ef34fc09c8d20a443485c36a48c79faa04ec83943b5918e485c1da86d4926f24dc4be8513126124de284850d126d485e06294f6918f0ed4033921729fe231c8ac82432441231e1da92172a02231ca7f80650172076c0a38fb0918f019c03295011fae0ed490b94f906764ef428488c7044e268aa80d217076a04fca7fc06900ca018c7048d4d09ea37ca90bc3b529f2018c4be94ff2a02382490b89152a0702e403181c903b635e290bc06500c6353419d88bd027a485c1df8d78aa030ed4a7c94ff2a020cec45e8227277a260aa80c97d122a540405c80650392076c7d85501876a24544be80b903b6072409f90a2a9ff0194033806322b2369409f8fd6a9f30ed4a7c806500d2019c8ec91c91fee44ac27a86d50d7a1afca7ec983044e22f2a7cc0c529f153ee06291d929f31b64a7bc6bb0b1553cea7894f31a46019403194f5826a3502a79c06529e2018c6b554f1a9e204ec0a08ee4a9e33c2c09b8fa8924324840e489a2a9df08a439d812aa9db007c009811ea43f04ec846520d817245560ed837503a9429e03280631a9a487c6bc43b5876a031405c858b22ba455490a90a703b60f24906922380c6383c1208dc0a42b03142c5801f0026047c0328063242a353490fc1351a614856032921502823bb290bc06500c635341818ddca41b457403292150486408a8aac3b5018a162c8ae86a100d2470c4ce921722aa4834335921f2446089c4b090a6a447030c1e883d306da0ea290fc063017201940ed81d506ea1bcc0cb8dd11fee04dc7b05217818a162c03288cd293a260a90ad15d026e007c009811f04863e5a8aec06700ca018c00f80131b4a3f5c09b811f1e81451e906915b228e17bc8ae520da41a48542f89216a41b17cc2fc9222a2ab01a4033921f241a17cc8aa521ba4361feaa6fc0692391445e1bf8823216b0ebc838c7b310b136f611c8dc2933f157c0b081a292c3231c0e488b0923b25f40e489149217110c80e43b5935e140c4b083b506761aec06280b909c2019c0318013004242d410c821329ae242c7038da104820b646de490b80ce019403788b31272089c8ab8fd3049604ec88b83c920e10ed635d83b5121601a40338063039224dc03794d31bde381c4cf8da09217031405c890b00de1384034806700c637bc703891d1b4153461208d80876b02e40ed86bb00d2019c03194d1076a242c0378d711ace35ec48ec5f30c4a2484a6b891c876b41c42ce88050f660ed2a68c06900ce018c49b806f1ae2359c6bd899f8be618944d194d7133d0ed6033806329be35ec83b94d1047e0ed2a6fc06700c6537c6b38241076a35a2a6fc24b20d20ed61da866b06f24b1a4b0c9af0a06537c2338960a9c3359c1208d68a9a3019c03190811af541a6121824b20d1429e033806320ea35e412190a692c3537c35d86a1018a02e4a70833b29a22584a76839106da1c2c1e7858503aa157ca16496192ba06fc4b0839106da0f3a4b0c961037e254445b88e903861ae409482e726ba21bc3c183750f1e0c241bc94d1079d53b6474895d12c24d743c588010b3925860fe820b0bd6258244ec20504162272a70c0b903b60cf4a7194e111d2243c031895d0b3a1ff440287850f664d741db8247048a35eaa75c55f0de553a6033806329cf3c6c78282431a3553967a98d2104863cdaa71c06700ca0e6c1768338a9bf02e4a6f833b03b641c4a70c95d21430724487507180ce018c6ba907104864282a6fd0b50cea4dfe009802126fe0cf285ac06700c6537ca708d8ba16a090c6c554e180ce018c11e82491b41537e03380631c0e455c11d90fea9bb08fc11d90c6a9b701a403386590c21536611d8e06a9af01a403394d58b86183aa69c0c501721382a68c66b258e1aec1de86d6a99f14ec24550278dde409aa66d2692997006411754c98c5e18c430454c785da53161b78364a987157c0d454a787ae10cc20b4045808a529a987c04b261d53062618426a103420411f9076a97f02f40ed54bd8cca52ee2e58608a9730f8424554b78d861c2229fc53f25e952d6979822ea96714a40ad53c7837a)) (q (ReplayFast.packedGroup 6 0x19ac306493180c601a40ca8dc900c601a40328d45085e02e449b8df10a4604d46b881db067624c20cac42f018a02e40ca84e1134e3ddc0f3c06900c6224c0f38de091270a4c6f584311c0d079e6f784471be906567bb806900c60654a768d28832b06544d38f7703ce007c00985ad0ac2046c4c0429388764da20f3c9a71eee224c0f382930de52606031915d1a59224e031801f0026047c621429380ca018c44982931a9d224e031843529da349a149c4f70186018c0108893052634cc68b90112a3a548c1b88dc304d636ca149c01300420a4c109489389ee018c6998d910bd6548c449820d13013dde7bf844f1eee4032808c01f00260462806c06929da3e0a04dc27901353dfe7bb89a700d23dfc803d1fd08aa48027bfc42f29a601a44d38f77032a019480385b321293dde221843d086e269c0ca842f018a02e40329207201a13842d9813b212d18467be86111a513dc60c293209e9b0dc40b349a38f1a0bfa4bec5b329a524766918f59087a3d720cac195085e008c00f8013123a158420289a3024225f26bac6ab0d9d268e00f8013024201a403189a31a5211347b849a3888210cc693491d9c0a24724bec06900c634bc7bf84371eed24760ca81e700d2268c48e897d2a4e54aa4bec0b9032e075248ec01f0026158408d419583ce065448e952700d2018c2b280651bde37c46a2859109e616d44be491daa3e01a4282419580ca35d448e84430882408421781e71aea381448e843708861104a9085651f2a065492c813b214924766ba806900ce24748a284572291399e8088457202524760f3891d1aea38142b2842f00d24de47a6834b032a399a9bcc23f1ae94bb697686cc9aeb35d4702c42f29a535d60318d7500ce368c48e8dbf0482382a6bac1e70aca35d40ca842f1cce01a403195191bf310fc2258de0832b06542db4d7580d2018c6fc491d80d2018c48e8d751bf334a4697843f1a6535d648e8d75088611047ca4d7580d23dfc22b8f82934701a44d18d751efe114c7be4d75888210f47c749a380d2018c9bc8d28923b079c2b28063004237e4a9785b52a3a065448e8e052a5213c421c897d0b2635d248ed51f00d2268c11d891caa5f159421780c5017206542db84e0aa4f01a4031951f2532549c21c8e06aa17542c8ff84572401542e226844f242537e621780690de637e4a858ce3aa5a338c2268cd6aa5b10dc2218441241154ae2828e04aa5301940318d771c06352c2ca84f712f938162b2806900ca018c6b88df11c0a3514279897caa4f01a403192991c15549609d9020aa47007c0098377023154866fc8cdaaa3f1104221843d243954761468824aa37213c9b54195803e004c0ca81189b6736cc1388892aa3301a403195179bea10cc6f5550b80d2018c62e8c57086631526fcc02300261a8c2044d139bf2124c68954e382c20bb41b251438d86538a0f3d4ed03cd3be677c92dc9f2f19f417d49a7885e008c0098404934701a403391452a16450a48ed0f708a643d2282c50508a611549094505a416115c90741e780d2018c0f38d290a0a3df4308c4551f0514160f3850500c601a46948f81018a3e0c22b8f7f0b4e0ed44d3861b0c22268a0f3c42f018a02e40f3843d088611047ca8f911f2e169c27041e780c634c421781e7076a24dc2918d2e83cf018c0328d192a2e346c09e8d2f0b4e247469641e583ce079438955178b5216ac9bccd2f087234b2282c58f0a094da621a8de4a4f7170c2f34dbd9b7a369a282c42f018a02e49b484e10a0921f643e81c71249141693d83b500c64de42828e02a46f020c91b55138fa21d6a9b4d27b085e031405c80692a2e544c22b936909c2482aa89c42f076a1414a8955178882110c93d842f076a031405c852509c24872a8ac78505fd1846a6d858a8c1b1844349860caa0b02e40ed502f851a084a733c023002643f42034e559caa40bc0b98e669cab05d40b78e54a4f7541422a845324f610bca89c3b500d2148c9095095827642527d5c06900ca3eac09b8f10aa231a9c37c5505876a5414282c5110a0a261aa82c06924f6018c9bc8df0a4f70ed4031843b087a10e493d8e0aa9b71b04a6d550386fa4bbaa7dc371074953ce41894d78f0a0be29c0c20b26b94dfe9c086d0a6f310bc9b4c3b50a45485e05c921583b623324b0c78725b924861138fc8923b01a40318d33087634a21dac921123a04dc09d83b50172076c00f8013023e53a2490c91d076a02e40ed806700ca24847d982431f4924860338065003e004c0a0811f1dde090c76f491d876a02e40ed80c50186019c0328063003e004c48e8d4f1a9a34ec2c2811f1a32090411e949f1a7e34e42af82df051a4de40d4491d876a02e40ed806900ce018c4908301025224544be891d2a0635ec6b38d71242e17cc18189672a0a35b2490c3b50172076c0628063124235e490b858b00c635ec0348d7100ce359c2f994db12cd24861da806900ce018c00f8013026a258435f811f1a66347c69492150be6536c490522380d201940318d4f087635124cfc371133d255631f8954a4430dcc16c83d2a2bb01a48ae843d08923dc28aec06900c634a42188d26919b019403194f2876b0ed435080c500ce019400f801325ca4884369811f119a45742c2922326d2092c9bf8fd8a6d3019c03293691dbe3f1c0a083c91f494da6033813b026e) (q (ReplayFast.packedGroup 6 0xb2414a53278c2a4c9aad2c29505325596027932101ce19d26b9c37f2ac90ece3ac87b3038e0dbc94a836302a20de46b983b301220b2414c52cd8c864b32ad1c3790e1955462599550ab4313b40b18546ab3f082c8f9559d8c2a1b32acdc4c70ce956661cd86c30e15565e2b693fcab2b11bc0258476a333059c8cc5535aa6a1c2aac9cac906fe2fbaac8c1672529563e94285dca9e70b8ca794fa39f46416aac6d5590d9d478e8f18598ab17070c4f54ba18a2a145c5d055898ada3012676c6a719d9561e1b993f0a8f71aaca3d5585805a006c08f558385c60bf29cdd39b0d9d56061a38c94aaff1a1c17c557d8d660dfc37d557b81e20692abcc7ef10ae1be2abbd0170ce14b3e9679174aaeb0df49b592c322e955ce3608612aae30fbcab7c3e10bc955b60fd81ed0bcd552eaa58854aad74b4437d55698666559e0838166aacb1e1ca4055478dbe551a7cbc7cf0f6e20c495d8f970d9953161bc81512989558e2e195618d7a1822aafd2bb05fd55763c182f8a58b04a4962555b8ad615b45ed5559aa2a20c2410c6bb285514162828820981f15c460755578ad6546a3fdc7e90ff5555600d8218aaa71a2c3795551897e19c2955d2ab0da1380670092cf26b9553e42786ceaa9b15b42cd554b90664daaaa4c7b725765202aa3c7cf10624daa91dc5f3247554b636f87cf10623f7aa52c19510cd24b60ca892ca717071c0be4c8f8d761c2a646d38b0df5164664685910b2e323a679c6df0d4e37fa646cc8d0b2a33caa3dc5071bfd51de28a94a4a63b06d498e49818c2a2602840c0e900f541a68349080a60751eca3b477183761dc263ec2ab18f9068625781a090a3036442845e3898e4c0a04dc0ef0bc500ee01d809a8e23017c38854cd856e5332149c4430525542ea96950aa96706dca595453895e514a90cc0d32431541615c9448859f158416750558aa2415212bc2ab04ad212e06e884a9093129c4244845855a211241fc061107d07d60fa9504a447127c911473980721ce2aa2c107275d550e1bf88229053033441452a186da4a82922c2bd2489268644c820d134155060b0953f8a8e1a741b4553d898a54ee16080c8aa734af417d55378dbe1b844cd55358d2e0d8aa99c20d050154c641986ccaa5f073c825552b83d608baa94c395296d549e30c82070c7e47caa90c2b70469547e30c82070c7e547612791f310121d92a8cc02b002e0862a82c3110465537e0f58232a9a706fc2ce54ab87924072a4ac0e70155507e26287050b114f3e0f194aaa6f32ecc3208a72987b1ad435586b118794da607980ef0b754c0e21e8dc2a5331b142e186088a0b141494c48218a0a381c4108e0a8a0b547c282453f821e14fa93bc0e124ed491e0f68216a4771a9c98186f8a4470f64246847ca2bb0ea41d3836d06d142c6087854325e9343e858823f1a1d010e02184470bb20fe284bc3a5283e0e8284ac4bd0a82162281ec2050416273280ec0ef03a6076c16f90138ac2492a196c60d0c120cb4098501183d608da807c2650529403615b8230a00f111424b803d09420f5c80394a70f861eec1fb5007888a125c01e80d30a120fdc81e84cc9c0b020c07e81b3263535be284850f17e935261eb84a1092e00f405a923b0e4a049c3e284169a534a440e94c4580f64c1405e89a780364a2a2edc63d0bb5260635485bf292a1b32485c95d0a0e2542449c2e3248d079e31e9242832b01940ca889303ce242c22084432041242e03280631a9610fc6a74195832a0194031889303ce10bc06280b9121626042708d489303224c911490b80ca10f42218e052039065644981e7032a242c4c084430b660194a6f498180ca018c449890b188a16b40ca8d4f13020ddca4f498180c6224c03280671a7626044bec23d1a71242e449890b00ca018c9118d489217079c4498065087a242a449c195026e269c694819503ce04d421780631126131c4be9007086a35ba803c0631c0e25f46bd4fab8df248d43674f7f8e321b422fac5a70be93dde2a081668b5b16b43794e67842617a26f6c6a10a35216e32683bd10b5375e277869e9a53065409b81950272018c0f38195085e02e409a8d77134e379c2188e031a52076c2d58e0909ee2542694cdd729a524c634a869d0671079e498819503ce04dc03480651ccd24c6217819503ce24c44be813700d201946944dd7839e527a6e1d0070892113c9074db3851a26026aec44f19ad351605c8013015124c60ca893102263eac0f34d29a01e11548094d178ac21bca687c23b2195260600993ce9263079c0a0819483cf01a4031819500ca37246a2893103ce345a39cc1750e711c4604281e30e211ce6067809883cf01a403189811be201946a280f9085e031405c81e70e7213846f74739aa0a0eac031806900ca35141df8dd70372019c6ce83c91b720a8c181812b0e7a1e8c1c486f50e72037c6949329108e02046ae81851a1d34a6906806300d2315c06284a3093e37cc6f685890a661bca42dc6f5074d079e0348063130237c42d981e68e73019c03480631b3a01946a280b90e72074c0ea8df307920efc2d981bb1b72375c6f782a301be0c0c251885b26512606031806900ca04e46a249319262079e2178023002610140f349319262018c03480651a8a06544c08d17826a35c24c0c06300d201946a285ab0b6637cc2798df0926f) (ReplayFast.packedGroup 6 0x5c5e1a397159ba6460411f912cae271a8c1bb8d170caa23d4a8685c51f16510414585e50cea4a9cb88c4e101e24bd454b819eae1f4d7458c4c8d86fa32341a94a9f86fa0dfc54f570d86fa0d3ab85cbdd0ae22f9a6dad10f29ba36d217bc2f7196d5c2602a811eae0f2bd41c08aacae0b1e4c42a57038d7e5bfab80c56127e1040e08181050d3d2b663538ad8adff0bc4198553faa7e443c1218db4adfb4bd40cf52cfa6ba0df496748f586ee17143518639097e17941f094eb091523be1be88f50ada23bab55d6ab2af94aa611392a8adf713b42a356f9868e597ab03c6cd26d6581ab7bc6a9183555be1bd9414aa7f09041258d96aa1b0ddc2e282650c6a5434ab781610abe54fc1b382c70e0a4642ab7c5c504ca18d431c84bf2ade122aaa5d54b2a215436351950d04ca171431c8635097e023c245802304ca5bcc32b80c8871f0e3c06456f58ac24a42b79c37701420b5c14c56f197ca14345c555ff841a57fab77c4c108ed5bb6538850b14bd5bae5f1850d17115ba623b959524d158961069624adcf05842a556e5868e0cbab71c0bb074d07362da85bd0b020732b70c4d709be50cab6fc4d908ed4ace2b892b2adbb0ae41d356db87361e52b6cc6c50c155b5e1bf83aea567139495956d5867a1b5ab69c51926bd5b463c6957ead9f1afcae256a9ad520a0a56cc6b10d662b62b66c6bd2b895b2e1ce86610e115b262c0870c9ffb15847fe8706ad8f4adc1e95623ac461772695c6ab25420544695554f8d4e553a676c6fd19da2152b62c50714e1054e0a9882ead8707240948fa8ad83155c5de56bf859209fab5ec7770f555aee2ab8bb6ac8f0834b2356b98cb2501c337916f0cd95ade2ab8bbaad6b095413f56b38fc620bab58c51d28d147a628186d4901f0cf44d747cd8f9a203a40fd1e925a519ee33d881ead5f04dc7f3521ba436166ab56d5432d574b44ade555f841a557c14056a98efa2042b53c0e903515a9695182faad470bfcb50c7850e8517f611385fcad3f12f42c2569d8c2e47cab4dca552b7e2aaab24c1612c915a66148842cad2f0b14a5a56958bca015c10956938a2614245bf52358d9e48d437d56918d821c22b47c7ab271d1f963f284c8ad1b48cca49568b8f9e4b363fe8853259957560e495d50dd54ff60e493fcad13147493152cd8d6215b496656878d0e58ea95ac4e50ace4ad2b42c9490bc94bf697e8404ad070c541b151a186d246841b256818d5e2e4ab3fc02b005e13bab3ec0bd0b1559ee32f84d50cd959e62b2870aacef07241db5675a55a1b3ab39c019005e1012b38d6710aae15445d95671976a154c5f353d38d46170c9e9566f96e2155c5c156479f1a1e34b2382f8acdb18743138b86acd70b8c3568306acd30b2c1d7401d81160074b2c5667aca20d8ab31d6630a2a59966b78be2acc72f745fa850b1705598635386ad0d522bb2b2fd3af065d597625e84bf2b91596e25e858aac930dc4b24565986ca0d9c0469650acaf022c0468366acab02dc0ed9024aca7143c28b8b8eaca30bcc17a8030ac9f022c04481a6ac9b1ab43558aaeac970e441e656498346069c07181da9f1b20ec7c656478d0219f46ff56458c5a1a7ab21c3910e15590696882faac7f0dc487e563d83960f3a85ad0b50df558ee10282f8ac73183c305963789864a2ab1ac113291558ce0fe9340ac634a04109555faabe1de2b17c2ed07360d92b16c2ed07360d8ab15c2052b7958a62e185e88fdb15b497847e58fca1fb2b13c6770d02522ab12d36b29af490c418868529ad588e33e9506ac4320ec916561f838605f2b0ec20b05fd586ea4391f2a71715649c54e678c7e399aac4c56b2b1158662ab85511791585e1bf86fc9ae704540e08d72ac2b0adc3375613ac26154c2a88bceac27308c2ab8bcaa22b4aec88a4e67841a399a608c5710ad63042b08d6111846155451756118aa21564514560f80de053ab06c2e32915582e893823f1b9958265e68553183d302e35386ab1815581e35486ab18355816228844b087e47f2b01c69b06c554e617181152a720602b00d27f0c1957fea4482feabfb57f42ab8559141157f65e6855b145557ee0e388ecabf30dfc92755f78596493aafacbf12a4e29d2af9c6a105da1afc34f55f1a57656f238cc7190d9957be176836aabdb0dfca0a55eb89ca2f8aaf4c63f0f9d579e3fb87c8a59b1be49668598abcb200c3d655e38ae23032af0c0950305029607180a4abbf1a2c3468608a333059c8cc8366abbb541c8f954cd81d65332aedc01926e557662b686f89f5b06fc7d6535b841a16fc354935a8e270b8c35b8712a5cf0de497355d7a90e0bfa9ced39d0ce957563d9938eaba71afc28e86d4aba303bc0e955cf86e24fc2ae6c20d29e753cc91655cba5460bfaae4c6bb0e0d571e1068a44ab8b146436a559d8d525672ae1c4c70c8619c2ae0c04f015956fe10695bd85c60be2aa0c55f06e25502a56c3ed2959268e4d186eaab7749ec306867325324c1aadcc36d27e10fbe017801b07dd56de07982deab6b136433652e385924b8a8a7c37102c2151c34786f29ccf453c375484386da0bb41c683648fb348f4140449b812a210c3ec849a87df0fbc1f08e66ab6756cc5008557142556ce2ac855b176956c650c855b177556be59f855b13cd438e17190e2ab5b071c20955ab8c8656a6164866eab4f))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc499086c3116e53cc0fe82052e8e223201fc6a50d821b0c3678839100220bc3c78831282e0de438089450b32166c06e88c1007e1fac3cc8693117a22ac264917508f6095431d403f8dc21f8c3c787eb0f321e1402c82e3060e0c244c9898311fa1394264852d25ba4d748ba84fb03ca0f6c253803f055238124c9c13b00d2018c6f985f91c21230646092cb132525162a88557128921bebe5869712ba21bc48589571a562542437c96712ba5f2c352869520ae242c367883910024bc4437496792ba5f2c4b397c90d861a94bea97d902525f42becc8bd10ea5f5e17197d2afab1b0c1ba97d52fae22f42b388c0afaf04a44a857d58d1653aa1a8c2e506a15f26be48950afa71454a4557c9af8e25724b3c95d12ce5f22a7ec63d2a8d259ebe586a50d821b0c4b388bd13060b8ca7e861d257e0c2a4b3c6c112ce2574be585070d4a1b3c417878f2fa20b8c113830aafa31b0c45b523b8bf248eabe5c96d12ba5f2c1da57cf8abe4fc2be6c437240d26ae4ae89ab0ada15ac4bb57cb8d765f264a897c78ada25cabe1d7c30a8d5f164df856d130d5f0e00f942d0de60dd40b257c1917a15b446a57bf826e04d46bd57bd85ce0dec18357bb8ca65ee616c866e9ed30dbc7b457b79f360994b0157b58c0e5c8263ec1b518f95b9e2af96e6a01f0dbc807403b81a200ea9f6c0e327d95bee2af96fa9a9301746a4472f835e1cbaa7cc23b29f10fee01f843f07ae17641fd42d185ae0b4406457b38aa61edabcac55d2f295ec602a92a702355ebe35d8707058e323abd6d2a72e115eae0238076af53137cbcb57a7ad721e52bd2c0f126b15e8e0e897969fa33f4436657a185ca522e08a948a9fe3197c7f8579f8cbe0322bcec6610e195e6e2c0942aaf330aeca245797872e0322bcac57f0b71592e1b6964aad4b5a94b9f5793838e15642cd4fdf9ebe373c09b8ff4909f213c7ef57918ad6208abc7c635248a184abc6c08b011e152ab9dd50b1bce5cec705578b86321a7abc1c6950d2e044200ec3710116023405f919100395d0e0a081351a7d5c4e302869eae230dd40e78688adfb1b1430756f78aae51ea47ac5c9041e179a242d77706ee1a8c24286f28b8f02ec0ed4485ae865ddc2e3978b0abe1584b7e85c511ea5bdcbc19713090a510401697110ce15bf62f592a72e125bf4a5c9782adfb52fcb7e578baa1a5ddabc4c2f125e95e1e88f823b1b895e162e485e6aea300c40ae9658adef157c47a978328825d4261ecc3d2ded5e0eb89907aad8349ec02b85c32d8155ae1be956b26b95e0628a8bb4aeaf0c7c34f563f8cae18d28a6c565229a0ec259dc61d167545ae86e8ead04e645aaa7ad7572c7d53c6a788d6b29ea348abbfd5ab075d5df61729778aef70dc468b420984124d72a3cc20528f128f63718a3cad834e8cb5bc6510c69458e0fe935ca2bf022c0468368a18b0df4b344ea1ad6e2fd24c7d15f131e42fa749d6c117ed0f8604783e09cef39dc8b18ea104e6433a73bce7704de09e47494e779cee09c4862577986fa0d42bbbc5c51db25c9abbac3471b695dce0249304aee3155c59f576f816e02fc16f56fb82be5beabb6c58b0a915d6e063975aaed70ad415d8634aed3171493d8651288218d2bb3c04b26095c9e2e29726aecb45e4751827921a55c9e2f397532e4d5d8e9899408aec33e2cba4d7492ebf4e8cbaec5c52ea55d6e05e82deae871a8c1ba8d172e855d663919219807a4862ba1c3750d465d0c3795695aeb63e2a0f7c69b03de5a52ba1d75903965d0cbab575986ea1a8cbac82d924420f3c2e2834306320c3c1f1869eaeb7171476c973caeb33e2c6548a971f1632a4bac855f0b8e5bf2654c02b19515d661ba975705b248841e7838d06855d5e2e2855f1f165d24baad3a32ea7015c2f243e187c200c2ba8d55109155d3eba28f171a5e04ec775574d844e2fcaba5c64b0f4e1e92ba4c5c50c6a18e432a83ef09155d1e16c829cae8b35dc6a581411f5d35de09a81371aed5d0e16c971ea5930b94964574186ea43f2b9cc3ed0915308e2e288f498233044604856d18451e1e3c382f8ae6706443795525858608c22e3d7330b8e5ce402782130b921792852d0a52a4a382a861c6b321855cfe1be83b0a5a34b449ae5479a8f259a2b9ec5c520f618e40f69728ae671a8c1bb8d170142171cb9985eaae7710d46f857398b8e17aab9bd1b323b21bdc8ee5735abd62fb2a3cd4790f555cce147971ea8d71a9ca35904eae631b14b92869e95330df454c572f8c3a2ebaa6ec2051c0136d66da8d8329ba42b2b29c5152ca55cb6102935cae572d441be8b16ae2f0cd4085869ea62702ec1d245c780a2171c98985c72e2e19d2b94c6390cae09aab93c5c50c724e8c2f352798d4e3f7c1bc9278ae4b0bbcb92571780a2461a6dad7171b6923d647a8634ae4b0bc40185723896e13822e3c5c7051e02841bb86a31a2e5c7eb8f8674a23746346ef823f227537066e0911b049636926e0c24104863702b90c2c504615c7e27084b90cdd48d635392349f571a9c7d545c780a2171ab85d55b2e155c5e12282391b2d171e2f385c708095c4e32888f504c60984a8685c52e2617942f394412e2e19d4b8ec4672e371b54b8cd2630d7e0cf24d5c9ab1332159c4c45211a42217cc8ac5717ae2e179411883472e3254fab8bc2310bca5c5cb8cd2fb0ce9) (ReplayFast.packedGroup 6 0x3846a958049017649a2702c047023d37ee07481da96cf12ec1f3842c9463092468f49e98ada07240e189e893e328c45b381c313e128c60e481c1146137ceaf386489af312c425285988c9f12c43274d718aba15fc2a34d6b858a08d2695cd2b0cf2588a695d4d70d9933b62b39134937f0b1480849b9893e133a4d5c5c324f63c1c97f80572c7208ac10949998a0e33b24cad0712af9205640a92d2932712f424549898b96182a4c3d5510caa18ca4c1c4890a8925ce3218f3c92cf0dcc9df495780ae0f824a7c0652cb2041c01849458d6640ac4114929811603c499649258312059a490d2f3046524560fa842d2d3200bc18e8232921712b4a53490581d216f2480c08d057a032247ec4a707b6105a0fdc26b03f618ca477c1071eed23a60dd93c891c7050409d8ee291b3171431a48d18ca619ba458c6530c6900fe01f895080b304ec7e0403f8c2600fca34895d00b21424094803f00b20c0403283431fe900fe02c86130a3e04a401f83b50aca1c2c1bc895d0ace1ae417183090f221e1418094ed12ae520401f83b50aca1c2c05c949f116223a4b2181db133d22c62af80c3069221fc1d0487586f259e202cc61312ba02e443a8565076a23440ed851f00ca018c28497451162450c2848059124a24040e492dd0f16253c40085570b350166284923111c620e440088d9039201642cd48b1868222c40e4908a91a321d42b280c50b0a184c46888b7076a450c474803f00ce01941ca83390d2225b44ae85090172019403188e32e8a4834a7581d491a321d42b288d090eb184c43a900b116d21d64ae90a110ea02e40ed806900c6007c00988ef09ee35c409b811f1e2123be43a80b903b623bc03280631a6e090c7d948ef80d2019c0328fa509ee41b2471c6ab1df121d6309803f12ba02e4032850911a221d4a7f901f0276428c0ed83bf0e1523461da851e90fb172c7cd461390fa184c364851e8c27184c4a848cd8abe21fe1ba93f08c2725744718613025203142c5895d00ca5f144668ff68c2753b4062858b007e2574033806500c623bcbe288d111fa2414309887f1a9a3f5c7fb83c9047e3fa243fc90500ce018c09b8dd1079237047074613920a26fc358806900ce01947c08f4110fe0efc3098338920b019485389051e3204ec7764905826e05047d848fd92ba02e403281db124a429c0e48f19026e3ec2477c95d11c75f1c1da461380d2019c34d82ed12024b743c192330df2190c2fc8613137123361808342914f1ac481586fc90ff019443f949d11a121fe4df806700ca0cbc19a837905c2590437e487da9da03142c5895d00d201944b9887f10fa254243fc90b12ba21fc284803f114d21fe4b994ed018a162c01f887f114f1b544c3487f92ba01a4032887d8ada53fc80f813724dd21d603480651fee476427a91c8807f00fc48597ca85fb41c4b9f403f807e0bf443a887d076a229c46686c310fd235634b869502c2415c1b88dfa90ff23444ae80b900ca21fa466c03f05fa21f4062858b076a21d44ae80b903b607241a3908c914f0bf443e83b5130d21f601f82fd10ea2574061806900ce21f44c386bb0d7e1af41d397c1130626241bf88a723da44e42f991f8914f00fc05c801f00261b4c08f921490ff076c1a096c290fb21fc17e895d2f8a1b0c01f86c113721a5419f88d112ba159c4ca8565018601a40338065114e3fbc8918303119a0e8482b887d24ca4212453c06700ca13dc490487f807e0bf443a86bf12ba15b435d88d5017201940ed81c902523ea43698fae90eb257449283b50d7624a42b6891485fb00fc43a8915007e21d417e895d0d921a942b689290d8622c41a082e32c6a485a43ac2fd10ea21fc352895d0d9e20ec3d986c9007e02e403380630392076c1db83411ad608fc835487f8d8626aa43ac6c9007e0194031801f002621d42af812124ca147cba7487592ba072443a435186f60d4243ac2fd0d4a2574367883b0f660ec434a856510621d4c2a3815110fe21d408a938a90ff1a94367883b0f660ec41bc8565282e1a94367883b0f660ec441887850d2a159482b88ef114d21d61bc8565282e21fc2b68874919b01a40328fed09ee46b245ec5570f9d229e345869520ae157c482972d2496229a455c0f909d213f217ec03f05fa1bd405c81db0d92031403280630b1622ac1a0886a91570bf401f86c900ce007caa7863b86f25be217ec6c9007e0bf431d8341242e0bf431d86a50226583445e463b8d86262217ec03f0172076c4ae86a5018a019c03182fd0d8624a42c581c920ea35e411f939a85fb18ec01f80b903b61b244ae80c506820bf4494858b0392423217ec03f0172076c17e486f8abe592217ec6a50d921b3c417878f10621e141a0869700ca018c00f8013119a044c08c886f25ba1c0c17e88ab11830584446c37106c90bf6171812905fa0c2c11d8d408c7700fc05c81db12ba1b2435280c50b0a18ec361834110df0194031886b9fee487c6e8463b9252266436781c90aa24db227dc47b0c6500fe4ae97cb0a2a031401f858b12ce5f2c364806500c6007c009811f0a3e407c70481371f2500fe4b397cb12ba0314485803f0b0a1bfc27d86a50d9e20e440092e90ab2155c43544fb8d163faa02cc55711c500febe5895d1216259c345869510de00fc02c855f2f85016601f86950172007c00981650a8e)) (q (ReplayFast.packedGroup 6 0x4ed4991873729660564049800d04ad20fe3e2841882ab23dca388d0b01820554470858b011a023c6d780891a0e1af401480152d9a1b5420485a7107e36b2470c6bd011e0224014801501160d346808d5f124e5b3436a84090b4e356c41fc29312550556be880c10b161af40478029002a023404596cd0aba1b54204854b0b4e1a74149836b11c1034647b94711a1617b40448025011a022c0688d151ac636c41a682ab107e1f0c99d8749272205546c7816d02e64f04698483f811e37f41ed84a70052005420c842f086a101c6f440d18bda023c0148015011a022c25684f701a2357c6d7834d055620fc20e841b07ae10bc2048de2907f022c0478d5f011a36bc0448d110f864cec3a4939102aa36240b6882d24a503462f68089011620fc3e1874912060344680834d01fa52ca481c83f0f8e1fd494384f7095a06e4046808b1aaa03f429494b12faa0e042bd40d18bda20fc3e284ad0372018403f808b0556240c39880d101a6355c6b09499126d342e2f6808f011637646ac8d0b1a86240c6ee4d0b811e37640448d0b0d7a00a400a89272d9a1b5420485a705263754495c4931255249e060858a920713dc294945891ef1af436b808b011a57bc97286a1016e005401382191206349449388fb11ba189410588e12d9a23dc0ed81c91ac9249e00a802704320234045837d124e247a692c015004e0864046808b136e2424493c20b124d240e00a8027043202340448d85017e02dc0128015047a091c6cc8db706360b7c80e8d43053635b409a837702323492469c8d301160234af789031366005401397da91a7234c19f97ddafb22242469c659138226cc00a808d004e022c46995ef12065f6e10c820b1b0a249e6a8834d1afd234e4d98015004e234cbed89272fb2240c10c838104163612bedc37f1b895f66046808b2fb15066046808b28315f661b68366afab02340458d551a7a36c4be2c83f27ca52ca6d5cd071afe09e46d554bb91765f1232cc6c10cb252eabe8c0c10b195f2e05f808d01160c548ae57c98c3226cabe3c029002a13642058472af8b02fc00a80270462367411e82191b0d5f0e311820b2ab24daabe0c2b901915e6637492e98c464ba2590d799164215644ef57998aaa15444f0578d8b8a00b413282f51f3609dc94a84bf02c6122ab4cc08d011e09dab20c26506de403c14d959d81ca4c82a01c2c70c694e9607493fea67f130c939508d8a821612695c63d1a55314e1058bfa989b18f45d84c4b8d5a4cfcade4c498416081454647298d0a0be208bd64102863244b2081170a2a05140a181130e525f0c623978d0f81311e351820b17e11ca6b2081170a2a05140a181130d4231441a387c12b3a2f7238ac1611085045e0a2814302265a64bcc81172f821c543944c41a8060862394c6ed0dde31240d4471587561a843518bfb04161bbcbe18c5118960efc1e48c530e2a06149d28c47211a313238acc4f054a1a8c3508bfb0416312c10a826d02da310406880970e2a1ca2be1d3f919415f063508347191237ec628579982265e36350959d068e3332acec1cf2e22312698b8c48a6df4dbcace539b8c7e4e6aba2c1cf0b6d5d0e132928cabbb0834aee47c1822a283a3dcc7c10f7158fe346963ead871ab47e85171809645c2b5bc51517e55a66350964f822a2862770c1130dda1bbcb278ee0928b0dfc4a25679a4de19b2b20c6a12c822f8ab24c4dd0ce9197632e866eac831a8c3118bdeac6b5e342c256258b9618d2b11c26504d2085ab06c20b275117f635b85fcabcf194c90bc66d242e19baad3cd6b2a4219baaa7d12d1ff20c0c8db54ff8b96198c31a54ed86f648a41d782552b4d535e050829ca94f1b8c927549d820600c2a06c3352e2e4eba9e4c39107954efe1bc834ea7370834695538b80325032996c321045d4bc6161831529694ba61058d2aa4df1314bcc511d87021ab430e92c928ce4daa868c6c10cc6182a6ded0d11b7a3642868d11d047e08ec868511da176091488e5265805e009c010801906e2599a90fc6a70c7e589290bd5c922de4b1a90ac56b2a2148369fa85eaa3db15742b08166a3931bc414c513587020b9c1a750298b965ada730d135205239828c0c6510ed9450e04682c12f4944d60ba8e60a14f46b42f9911ea1432db457e83811569423612a8151069a0d9c58b50858d6e089cbde5071896a10aa3cbd22906f61e5a816d02d21ba460411c912ca05b40b4123823d221d40b68638241215919ee2b592330fd219ec37c45db87ea176a732d07111d9394e729817302de3992729ce5302ea40b277ecefd1c513bce7798e1c9e1f006c03b4efb9df605c47874efd9e2205c477e4ef39de605c47824e619cc205bc727502982e640a283ac20b040a29227f3d075028e04ec7f35075a10a34fa02cd075028e0162842c13d1b7d41d66c6813d1a7140ae11a8231063a4bca808c5c52ed64fba7f7c375034907e60fc826a9f073e4421e8f829fd30f6c29484829a3304f468c4fd78a4e059a7d8c1f9255d0eee1dd86f29f5f17147d4c66b0c693bbe09d8eee9f03116c2124f7791c65d0c6904f41810a020c72642f7805e00b417b4f19826a388a77cc4970e72010c3dfc7bf0e550fce07683f29ddb01242f282189dc73b8c2f990e10bb24782516c3772e0127b651681c913d93b8e85785d9226107ce0f982bd045d) (q (ReplayFast.packedGroup 6 0x49a46844b57a6fa133a212c2db085e3164685842516ae33c466c8ce1088601f462d4b579a1610945ab8cdf19ae10fc2218cdb07e631525abc42f16ad3266a30945f053510962128d0b18b210bc351840319b11096346866b084a0a1c31a44259a06342c2178c99084a315264cc4b5085e4a2c68282851a4a342c21786a30806092464c4d259a1610bc3518d158806337a685c6a105b20d1c685844f1999342e16c8d031a131a841a38c509a0b00bc00d90269a0710bc4814d018036507262cc42f18b2111c2248cff9206317a62cc42f0d46100c2178cdf08aa240c62a4b578d46100a58fc6bd131319444c44adb95324374896823b1ba52a6654c8243047a360a54cd0ad0492365a52ed52103e640a24e0c5b11f7d26f6a9f9714937741a4a708d7a936f07bc10a49b3928225f682e82431ac92506124823d1acd1be62c488dd019115e637c89410daa0ed42bc48a3a9ca228c699823f1e85233e08681649147233c1208d1e880f36f44be88a3080d26c607697aa92831be449683b50d2625042b988f719d126a61bf8a98932f2b4c58c837b16a5261658f8adb06f62d5a4becdbd048e092411e8d9491ff190414048f7aed6195c33746f991ee19b432886550c8619d449688ff284e25f44b886f8926f18f45b946f98aca1be44298809125e2e1c5c29017126d25f61da8b8a92e31ac4b40496b8c7a29724b2cb710c7a1f3a49bd52714bd24ae1ba811c91ff24ac47f48f7925a23dc49592750cea23dc16d893691ef19b4328877311ee248c149893b240e10dc703493b887a10c46f548f791ee24b433686550cea248c6fa8dc31256405c49bc93700ae3e2c201493788064bf47c5492b802a00a4b4c84089247240c33a48f78cea240c47b491f81d601f2484c4472415240e075807a91ef024c28288f71bde111c6f088ff8cda195433a892d202e23fcb93840291ff18ac47dced9080523de496866d0caa4e7433a809328920ed43508dc308aa426447b86f30b4216242af92a708063e2c02b814102363df247bcdc308063e2c02b96730cea40bc7c543b5a8d23c3432995e72b9219b42b285a70769238e91692c32451024eb4c8093011a259430a902912d522be45788a083bb022404681dc91c33994aa148dd8182023c045976c91a711542278f74919f090c1258f36917709cc1388f2091430db48af4093811a40a404980c1005210b2439c6970d361822432c5592b59218609b8f548fa70b94b5247178886370a049c09301120054046802711421f4c38b829b2d32086238bc8e1119e02dc05f82df0492092c02d808f011201fc00a808d004e022c10988d3218e433481a90cb1cde42f4118831b062a129c1ed8443019a17b47dc90c9083206cc15587168fa7092412588e10d7e233c05f80b7002a0234013808b0dae1f4c43082df0426234c81a90bd062a0d3486448618d7e1b5c1258243016e0ddc0e98861051a21941258873002a009408c81c1022a3c22432c0b703a6005401281190112022c43281151de63c2418d88e290c302dc0e98015004a0464124808901162184432811528fa3bc2430c24910e6005401281190382045478147d38492092c05b8025002a22ec3e9837711ba04640e9886103820454784828d1e0522ee05f802711a622ec11845ad8b5a19d2470d473119e0cf2469c0bf016e005401382df0426228a467d2e5112202fc972808d01165f641c8915d115f1a6c06848a38486092c12490aa91430234b4c89b30c3240a44dd47f385da457a3eac5f31bed1f4e046808b05da4a523cfce551df91966991815a83c336ac0f08d0304de34220f0c27104e63602049d6990125000605f80010741056670d85d91c4d05562c5855d0a95024e04980b7002a49a2049c08d0116056432c8093073657ba049c65902b2024ca5d87d32f9217bc2f986f5060202fc0448015011a009c04589af046208646be8d931aa634146d481e104e605546cc8c7d0f3e095a0aac6f5062e1c1469d81551b491f4e05f8015011a009c04589b1137623fc972892304620864105935d1aa235fc6be8785069a0904a09465982b2024c05f86590fa626ec4de88ff25ca0e94491837d017e005401382310432366411e8d848fa719640ac8093297617cc30c80bf004e26cc4db88fb25ca0e9448f837d0462366232cc159012652ec05f8015011a009c04582ed252a086c32c85f30c32228410282311af9196600a8027011a022c176929504364a3405f80b71362228c106823105be101ea688d7c82b3024ca5d8025002a009c78684070be6233c098821902b204a44be4407817e009c11b808d0116364c6a980d10d3645746cc97dd06d60d3446e88af06fe24220acc5f3130905560458d530366023c6cf83db094e00a400a84f70a5215ec3f987c5082e10bc21a84071b350346047808d0c71024e05f808d0116196404980d10d2e1b148ae40d18b96024c05f80270c1e4cb430780930cb25f2c36b865902aa03444d989c1132e189449d97c7135215ac6e8415581261964047808b02aa153434a86990d3a183cbe586d712e1055632c8093124e023c045855d0a961a5434c869d0c1e5f2cbe386d71366189449d40d18cb25f42049c65929760184047808900fe023404588d311ee51c4685815518b2034469a8cff1a7a35346a38529095a0f6c24182ab0a520d343ea87d30fae) (ReplayFast.packedGroup 6 0xaec4778472a67f0bc40859756a67703642638e2b051e127c2664dd989860aec6ec88eea66b0b1c03180eb077a3764bcf83a6a65b0aec9ac531d81da01ea97ec29f054e23bc71052f78ec24f3a961c9031c4142f692e8cfc81b3036406e90bca4bb090c71950918862424292ac42f08d638cc9a68e26a4a7090470e515f8c5e38aa866c13b1c31035e06d80d7217b386418e8cfca157358c71250a189b216ea84cc46124fd41e627b841aa0d3002c70f841d0bda518282ec301045d40d626a93d09efb49a467e4ef78c0e340a6d7c2a1055a388471a80f309724f426c0c4bd1c61056607582b7046249a43628e15063a38647328e330066012402581591c460c547128d811c4e38cc7168447063a386406e805d01d601ec77e84651c5212841eb8daf0f861f143dd8dd507f2387ca64828e9b030c7470c83f31ded1c3e07792728c53127c1ec847e863b388c81a8e1520ba38a46aa8f7d1c4a38cc049806327f249ac6c08e1b02b2006412386291c4238b415b94cd0cd60fcc3f38231063a38d47178e310e1e4a6427a86f7183141766aa8e3301d2388c9fc807b1c3611941238e21299a0f2418e86d5068d40d66aa8d6d025940be162933e9f0b118c78792549b03499c717804b01d201dc97d845f1c5a36047144d559c3a38cc6ac8d551c413df671182c3062a532c9354f758bda3bcc71682bd1c3e0adc71082c51c6a017414f945d0fee193406386f50dee38c42c585ab0b4e3bf670c8ef7827a38ba779c2bd1c3e021415b8e21058a38d402e829f01be1294a3f40098372017418180070e624ca49a5800d0451001e003800929dd3b6e14f82b70572387471281e3060639be114873b296139960d681af1c2a0c9c7124e618276385272ac13b19f938fe7158b671c5138e61de913c9bfb128c92e4df7828e38ba0aac7050c5e05542c64de981da377607586749bb3024c71948ef80c603ac064468991de1504344837102d5375604282ab0e613586250849f094612947148e2b1c6238d40478b6724de35847104dd185460aa471093dd1c3d370e25c87051b7b169c2c54db1996e4f5a6d7c419277217b42f98e351c3a4cd4b904dad81be10c43ef89b89b5710c4713804b085e4c126cfc5f31c65366e70d8d95848e38826c9c0eb1c42091c7194d89a51602f403b4d858792388a314c249048e33f47108e230c520aec63094aa9b0738ac40cc62f1c3d18a66c08e2f24ce389c1eb8d7d1c6a06842f793b91c421f249fa881902b218a4364939f1c453606074840f098e140c6c0846f00f53606025926a9aff037c2684d7d887a10e42188cfd1c5e499c7134d6d8636388a6b2d5db00ed1dd615687749ac70c547114d618c0e356e70e8d59848238ca0d0c2a701be1284030843b049609041238cfd1c46387470d93f9264a386471281af1ab24ee400587370f4e06826acc2a70f921fdc0d04d579c66355611e93f51c35354eb3492a32c7535466a88de7087a48126a8c431086e380a6a6c59520f129be31f863d14dd351e28a8bf09a87398477b4d3da1422cbc1bd8aec9a172bac5b5837b165934166808ab307022bea680c37f06fa2a8a665d0a106fe0df45524cc7a45a2baa640c13f028a051c76d4c7198e209cc1378e3e98e338e41388fb898cb04544e34425a85e3dd2147c28f1f0a124c716428f892e123471540ff81fe42f415290c081ff0a8415590c881ab0b641478d090d420b641a384250d460b6464493f5192a0354664926707e64c5c6328d3d199a331c2ec8497176d03566408c7100c6035408b93af18f613d42798cc31996130407f4c8181aa381262cc3d72771109621282d919020a3c16d82d318b200641188cab8ca219b2640cc81051e0b6c16c8cab18b211846804cab8cd61094147868d0d160b6c16982d90c1208c400c8c58990306fc06a82db05b232047028caa997f130cbda8607005e10b2212c42501aa4eba655c6ed0d420d1c03d93f51a6233249af8d0b1929320614782d91a11316e250859708721342212c6a105b20d1c21248298036109a212c28f01aa1a2c34882d9066a316c63d81351c0a31c2147c28f0d420b641a3824919990a3e212828f05b23194655828f19020a1468286a328da035416d82d305b209b465f8829092e34f63508d3c9053036435088290e560d1c54b8d310fc204dc2678c7b093a49ca632c6a1068e3192655ccab190134f61a38cc099570a1434690290c6a517c3358cab048633c269ac48d137234963ee87d108fd32fe3518cb180ae102a02ac0550241320616c8c52851f0b641478c538d4256024dcc48d13710b3693f863281ff1a8c37782db202e4f64044946e81ab1a8416c83471902314c00b82db01fe03540668c8925ee319207fc01f004a405c64080ff18f6314c3519519192a00dc16d82d904da0b34204c13b19110b360168017093a1a8c08e82cd03b605b4632858f09ae025c663872b0fc21344217844908123302640cc5305b21a841a38d311a4a332469a8cc701b2016c07b801f004a1bb434586ef05b60b4c09b814118f63224083927319021274a5f81d30b5205b47fe81a7050e32c48c8931d197d34d616c86a1068e05049a28c889a631a841a38c709a4b314c16c86a1068e05146384d0b988e045a629c01705b60b6462c4c47988e1a8c350850718a5340e261842c98b71a8419f8c5098b3)))) (q (q (ReplayFast.packedGroup 6 0x20c02e93610fee04442fc885a83cb193471484af016238540d980b30106017439b87cb26c21d843ae8e1d0bf208a46ac800f03be388420c8e1b085e01bc9308cfc8223193471484af0eba38742fc80b102a238540d9808300ba02cc07b801f004a318c18082f10222138c3b893610e6e4ca43b087cb09ee13e46ac82291c62388400781df03ca4fbc20c87631c5a01bc21d82528ee3193471480b11c2a03dc00f8025019603640648e2d096e12cc71887711c551d76015875d1032035c8068e2090331d7440c802b18fa0af416182b71c3e38947108d6d0e5d31f63ae93189033193471480b11c2a007c012849d095e128471a8e2d058a5e943facdaf01911d76015875d0586358c117475d8fea38ca397c64d1c5202c470a8083036603dc059932909ea38bc27b8e3100ba4d843d193a10e92468c1a693e102da1cbc1d5875d1c311fd671281510c9a38a40588e15003e00943fa82c510320c3624e84a1061a032240cc0b10c9a05443fa82c5021218042f68e150366020c714805d016603dc0168017003e00940158c6126c21cdc39987a30f964a1c77b88e91c621314064830d087610641ed8e2b10321bd42c684ed2e6208ba40ccc7d10311fd6bc188730c121a64088464d8c9a38743fa90bc9b1308fc710464d8fea33f4326830100564dcc719824b1c411fd63fa85ed0c9a0c040588e1500560c7470c81ad1dfa38941818e1d1b1208bc2318ef31c593bf66c487f5003e00942118de91c66032415c82c324a638826c4c02d002e362272ac0bd251535860588e15003e00946b047f5805a1fd42164d61a2de03cc71293d1060638723fac64d060202c4016802b018e08dc70e84291c2a395485e464d8162385402e80b301ee00b43fa849d098212ec25a8e311c5638b40dd808701b21cdc99487e109e638bc3268429085e11744dc8e268c9b1fd42608e310162385424e81bb096a38b406c80f7016612ec71580872652017439b87e126c21fdc2618e35017a005c2f6842300ee33f4719845509a215b432647f5805a4a2c0588e15005a007c2168e5519fa509409d84611c3238b47198d610fea090c70e86070ce5395618e84651df91fd60588e1500ba02cc0168fe9056e0ae415a8e1d1c4a387c0dc80851caa1cc406c8e2d2516118423187f48e771cec9e74fe98162385400f802521993df615b8ef78056417272ad34b27764f3a71fd3291adb0c0411947f5a84a33f212bc74d0f464ed40f1830304ae0b2c9f042b1847e3df2058c0b10562388415b8e1d1aae42f2158cd591c3a388c18d8132853f17b45b340b1804a02c414f82b11c3902c605e80b11c4a0a7c70e925d19fa50a4711464f893a130c26284bf1c5238c47f48e2a81630a7c70e805f020e385c04180b3036a02c4084864f093a130c26284bf0e6e38a47188e2b0fae3fa2327c29f0aef387401282b19c66071612082431c4223bc67e4109803e009406580d9019212e471640b1820e385c0da829f1c3a02cc07b801f004a38d408480cb01b2032471684b5096e38a471885f90dee02c440e864e8163036471684b71c6212cc715852901624c8c3fa81570aee05b42c781c5251e3862084ce350562041c70b8083016606d414f8e1d00be35b49b087f7021238c471f85f11c6538fe37b80b30c9d04266b6802d1e9e38a47118133053e38742fc805f020e385c04180b3036a4d843b0810b0212005c6308301063e4f3c114869f1c3e077c6ac8e1b1c421714b1194409adb12bc2558e3e85630ac436281328563042c0848c610b961a7a14fcd6d209902ce14f802b056202cc117430d9c5a0c346d7c0ed1caa3862059d2891c6a3bdc71482b1016603dc0128c6106020bc49c885ed0cc619941958e33021613b470a858d1c6223a43b8873f1c561f2c31790791c3e10ec6d78e2ca7230ac414f9319805608c2944c2b1053e00ac11782b32632389277bc2b1251242ac158802d05663bdc71a53199ac60ac2944c2b1053e4136015822e9bef52cc7154dd182564a2447e4667887a36ac67e448184620cae3009712856338741548e1f055e3894333836106560ac471a84811c620556382815509da1632240ce1d0552387c1588e350c5e38ac1578e250cce0d8470b834905463884012829f065623bc67e801f2a0a38646e88e2d016603dc29494b30e9e1f5c241848107b650bc7148c851bed199e70e82a31c42009414f832b11de33f41578e25003e541470c80c90552387c1588e350056318495782d707424134178870102163982195ce1d0552387c1518e21055e38941588e35053e3184333939107524c641d282f11c320ef4316971706563c6470a5391856238d425f8e2b098638a41ed84c51c620aa470f82af1c4a02cc07b834906c2385c29494b30e9e1f5c24146678562199c71a4dd1856238d425c8dd09b5f36bc1548e1c8e031c04b22533b8e0e1a4c3194d25894a131c715828f26760f646924dfd836237f2866c8ef019233f407790cca6fb0e9c37a864c9cdf0ac427b85f91cdd4d6625282b30e614d362fc8418a68b38a49a285ef1c654d1671483d7094210bc425c4190f8a1f7c4254d859c4e38a41eb84a100c2023c21780d9097a4d1471a8d851c324d3403180eb11de4f449ec82b91c3a387c71285f9035e20fc6ea534d898e11ca6c2c4c7063a03bc23885a91b0a076a9a2c4bd098e) (q (ReplayFast.packedGroup 6 0x6e470c8e25063a16a467e8127047e3884a2483c1297d049e2d480bb018e506c2c2839702be0762007c1091c3a049c712800f02c70ae43b0400f801e05540b18e34801f02c470a81091c3a003c7118301024e38943268e29000e38c402e80b30e6e1e9c6cf8d591c4238e41de937d1c69003e003800f1c61049e0588e15021238740038e310606003e093800f1c6a13140848576801f049c0848e1d000e38c40888e170c9a38a40588e1500ba02cc00f85f902c61cc43e2934b1ab208a4710800f03be501420c8e1b1c5a10f49fa8cfc82c7193471481091c3a17e432180071c62044470b801f004a021404389691c3e38ac25e8541019250043189572824f049c71080bb0212387400b82b0824f042470e864d1c5202c470a805d01660aec15a8e351c3e17e4042821d279d04260848127056e388406b80b11c2a0b0c71281b91ee9049e0038e3102120af470f808501660adc71080d70162385402e82c31c4a06e439b87d702b24d843d180c701ee00ac0938e19075a38fc0dc858d0dea04a41c441598222385c3268e290a4e15044248e2a824f042415e8e1f010a02cc15b8e2101ae02c470a805d058638940dc87370fae031c0038e310222385c3268e29024e13d471785a9061a161471585271091049e08482b71c42035c0588e15058638940dc82bd1c3e021405980f7005638fa084c0071c62044470b810f021a02c470a80b301ee007c012802b18c2002c09381091c6a0cac0aa84c5046e03241809329035a06e470c8e250e0a50042c5816303a20e92084c1270212193471480b11c2a03dc015815919fa10f498c85ed08361f1c943822f060252a485541278212001c71881111c2e193471480b11c2a02cc01584f51c5e049c1948e3502b233f409d8e190b520c34715825710a10ca60888e17021e04340158c61090105663268e29016200ac1178e3302b20684710430d897a42320f2c541091504260038e310162385400f80251c5a1f9c25b87f48017007c01280cb01b2032425b8e2c800f00ac0038e1d02120b0c82e80071c3a042416180b11c2a06ec3268e2909ee044470b810f021a02cc07b802b18c223a439f87cb03ca4ca404280870016387c715841d0bda08dc31883290d3d0796015830c8213001c70e802b1c4a04240f280d71c420adc186c77104af17b411841e59c4a07943268e2901ee02c470a810911d21cfc3e5932b000e38740dd84f70222385c086805d016600ac9948dd50016387c20e82bd0bda055411b8e3506661b0c37b898a83cb193471480f70162385408488e90e7e1f2c99580071c3a06ec27b805d016607949948dd520d107960888e17021e318406b8e21056e40ac2f687708213001c70e8f7d1c42035c18080b11c2a06ec01582331eea08ba003c0b11c2a001c18182571c49001e6ac8e210c9a38a40848e350bf207940588e15037613dc05980f70ee2001c99442579ab238843268e29021238d42fc81e50aca0c0471183bd074e57241a241e58c9a38a40588e1501ee0ad415c8e1f1c4a0c0c39d88e88213356471080b11c2a06ec3268e2909ee044470b80b301ee0aec08481552652079418083031c3238941e080ef074205740e941e59ab2388415d8109016238540dd864d1c5213dc05980f7265204ec78c8301060633f499a8e24836738bc92a930482ab02140438d82822305540888e350162385400f80250576042486681111c6a02c470a81b301061934714805d0166127425f84c509721cdc7158e311c5a1f2c0f24155822238d40588e150366020c3268e2900ba02cc71080d709f21cdc3e58155097e131425c8e2b1c6238b40f2c3db09ee199c20b41559c42035c0588e15036602cc041805d09f21cdc3fc875d1c3a095c71183031c4a0c040f281111c6a05440168017003e00940aa8e310bea0c343268e290162385427b81b3005a1bd42bd85270a52122c71545f58c9a38a40588e1502a2044471a8e2103ca095c180875d1c3a0c0c7128e2302aa38c427b80d7036602cc041805d09f21cdc3fc93a10e9203dc2fa86f50af614a48af45f5875218bc1a48df682ab009400f802d002e1c1489e83a9077259440aa836889f302c470a875d1c3a095c1818e25060238840f281111c6a05443268e29005a005c00f8025095a129c7188e2b0e0a18bc186c3a92ca2457212bce2103ca193471480b11c2a007c012830d1c42095c71280d7022238d40588e150366020c3268e29016603dc99484f709ea38c47178dc30ce9095e0f280d7022238d43ae8e1d016238540d980830c9a38a402e80b3003e009412b93a126c2211c39787d10f4613dc27a8e1f1c6238bc32780c90c5e38ac1ed84830a4e50042c286f50b520e241d68e1884af193471480b11c2a007c012830c83cb035c0888e350eba38740588e150366193471480f7018e0b1c1608e251c3e0c0c1a682570e5e056c25685271c6219a42c641118eba38743b08111018e1934714875d1c3a17e40588e15036603dc15a82b91c3e38940f18edb069a0c0c73784f5108a07947188e2f0eb603643a48e2d0bea056a088c64d1c521d7470e85f90162385407b801f004a044427c80cb01b2035c3b880c91c5a388418184b7096638947118e311c560ef49e597c489f31d7470e84f90ec3356471044f9816238543ae8e1d03ca388c1818e250c9a38a425781b30166) (ReplayFast.packedGroup 6 0x54a23adc37b07022cf23a7c4b3091512a625494108347069402681a28e7f014c02781a68e7b0994bc6950d2b211cee0269140829304540a496a129011cc64f881d721151cbe54f8aae8e4f15ac90d46898c8218f4543467f979619045454669897e52e2333cc11186d193e1b0853e8c9b5aa42ee4605a03217a22fac26506de0a6a2e6d75d1f15165e2cb85cd12fa17d42ca8d8a8beb42e41218d8e8b9b2504124823d1b4a16546d045978b2e4194883859521fd165e2cb85cd047641dc2ca915a8b9b35ec2ca8e0e8b2f53648ab457b90864a341c6810728c20ce22bbd1812052496ca6444f98ca221f2256c2d90ce9129e32b9086893719fc921448198161aac3548977180e25ecbd3441d83824f3220dcf4d06c50466016801b0231105e08a8a1087db35bcb32851517b90fae7f98f5d026e37321eacc070ada30821cbc2ed2f110e267ef83891dca05146a04389827e04e46914345ae4218d2198c37520b10cb616c83ca8653382470686f71bb50c766a884491be10af61ba836d02c90ad635f95450665003e033800e85630b8ca4542578c82126a114c641012a156c3ec421da50658aa0f2c2691292509a0efc1f324b618320d9c30909e6208a0b1c1b302c61b043528bdd03be2f9c28792312d664aca0efcbdd0d2a0684588838105ce0766094850f28d507161bf966883671b1456541ad8152067a0d0d0572cb65b9a0b1c6c117ed057e97d93f50ce90566132863882ab1a6c34983308257128c0de872c824f0474a7841098202249206cc375079d000e25180d3092214a40ab874f26461f5c393847d0006026206bc52927d102c606e943a801f07ac6d8400b8a0e2d1a003ce330016001c1258cfc80173884719800719fa318412182491c3a386c71182b7260e002ca558e1880134bcc118400780c638cc04980b11c6a0024003800f1c420aec32d80c8801f001c0588e351c66024c031800f1c5a12e406b400f800e00242f680d91c5202c471a8e330126018c250843b1ab60b1406484bf001e38ac3ef83db107d001e00485ed01b238a40588e351c66024c031800718c202ec07580ed1c4238b4250843b0212387430282471c36388c024952b03d60c44018832b1b620f541f68e27083238ac3e28dac821338cc05e80bb01260712004ce330126042470e8009017602f40e2400981b238a471981091c3a17cc0588e3501260c7470c80631ab6388400482bb016638b40648e2b094210ec26283db109638c2088c04b24d104260588e35058a5c84a2d80191c36364c93440d99bd202c471a8dd91c42130c719809300c6035e06482c524a502c6719809300c6001c05885ed0be217bc70e8e2901ae38b406c84a50222386c02481eb28b600c405d83d507be0f9c0848e271c5610bc69a41119b2638cc05885ed0bde38a406b8e2d0be23874049831d1c320424217845f08ca389c71785971a4a12ec9e88d94821301dc9a9882881af03b47c240b19aaa049c4b48111021238a42578e33016238b497d8e27086a0f5c20c87cb01da0184049831d1c32518470f82ad0256399439b80d7206a3882095ce332a42537c6cd4127821238a42578e33016238b497d8e27086a0f5c20c87c500c2190c049831d1c32018c003860d024e01240f580310b9a182419686c51c2a4c1c0f99309035a388470f8e2501ae3752093c6430212183471980b11c5a04440768093206a366a088c0b1263a38b2058c1091c5238cc0d08e21120602c471781091c5238cc0d08e210876036418e8e1908d6389c05793450f8a38c43ef8d85024d02c60888969021238a4719843b01b212bc0308093063a386462d87df0fc21f1420c841b07b613c427a8e2b1c62385405884bd25fa1cda088c1091c5238cc0d08e2101d610ec06c84af0c86024c18e8e190c1a4f44088812b1c4e11ac7178c5b0fbe1f1420c841b07b613c46c08e2a8257042471486430c1a044471980930342388407593d10876036418e8e19015e4d143e28e310fbe12f4093c9b91c55044671981a1258504263218109096a19b2084ce330126018c00381091c4209041238e1d1c3601240f5803107be0fac77641099c66024c07593d11aae3872059c4bf057623ba058ce19036206ac7188e17097a1a2484640af894210c499b400f863a386425084c51c6236ac2ca8d7e8017388c18d8e60801303cc9964007805a193471481111c2e001c24e84ad094e38c40f28e2a800f003c71a81091c3a001c718801f004a002470c831d24de362467e40098012003c71a8155000e38c400581091c3a193471480b11c2a01740598017035a04ec3988cfd027a1f140d9400f8162385400b80af1c42003c70c813b253e33f2007c009000e38c400f81111c2e02bc71094051c5a003c0848e1d0166193471485f91afa37cca2940af8212356a004c00f021238743268e290162385405980af024e38d42fc800902c63892057c0c7001e042470e80071c62193471480b11c2a03dc05780d901ae38b47108d6105760ad40958e351c3e1cf42fc92f6824f003c0848e1d0162385405980f7058e0b047128e1f03720c0c9f3400f821238740038e310c9a38a40588e1509ea38bc00780d901ae002c7168e21018e169c6b082bb056a161471a8e1f0bf24f3ca898158801f193471480b11c2a13d471781091c3a001c71881111c2e007c012800f035a))) (q (ReplayFast.packedGroup 6 0x8ec7e448b380d2018cb6f461392da470c30980c3135e0e9c48789af00d2019c0ca88b3127a0dfc92186d70d7a429c49c46138dba26bc309524380ce0194aa7523d848a368a912c69d1dda41be1348368987341bc84f4ba9975230e43128bac9753187c30c8ba88bc7178c70397cd241d21ce34d86970d3a183cb4b8872927718cc31c82c103f1178e2f1893b1be9486e30c9224a42701e4185520b8b9207ac2f351fd86f64b24a338edaa3eb0e6c7744e6bad8a29d20b8ce6b02e605c478a4e6b800e05bc73551a3811603228b9c6ed0b69423e7568175211d457e05b8076a2bb09bc738515b8e0e0ea272ac3df08be3952484c43512111ee69049213086248721fcc497007a10c41eb80af0f720fe2846d08d015d395e04080871cad455e29e84bd2e71453e1b783629ba313dc6e85141810a02040438e8ea02b1a7c776c4ed09d600c2721c0490432170c77647d99c861f6480a8e449c23012493480bb28b6057c0f58e110c023bb2708d14f1c22012493480bb2282516a80ac4972029453e02492690176516c0af81eb0c063bb28a0c1eb25320862854c4a509a1426e854909b0bf241da86ac70b0b6e35442da50d1a78201542f450cd82b212fc7cd4f89809e08626bac4df0ce12cc636f86e316610aa628a8d7484b318f47c441e383c60aa412c50bd8ba6098c31a5073827e41ca430c8611b8942ae1b7909184ca0a6220dc41b06d5378e6f1908d905602d2843c08d2a791d2e041874aa0f30d7c46745df8b7e082c2ef5069abc630ca82ec56b0ace2e5a82cc391209b0db41b15035a75e0ce251bc6190c4628da804d0d5047a44827f4c063008e52727efc55b13e93f6e2628670917722ec0034fb7ae4a5e2a7d9c6990c653e067c0819e9f0b067c0d4855f25e93e06a61816a9d1b02140408e8c9c5738ac47a89489efb099446c464d8c7e0b2c103864c9eeb18fc31e8a6a9ee3082c9c086192c353d361bb8a189e8302f40e945db8c2e16fc2ed4f198d8615fc38545df8c32177a517c9ef039228ba77ec6af0ad64b4a4bbc97707613bde32995c88a27144cb074ef38d5a4bb2559cab30c7a2aaa772c9a9160d3b6e354861d0d9939be1be8e3490eb1ff43d581c925b221d42cd4e658b8a1a7a730c11513ad38fe25f848a9c730b1c1d24e3587624dd49b54e2b9c561792719c115143538c612a96249c5f18f44744e2d84aa40a2715d019042217aa714c8f52d09389e0e3973e9c4b48cca254e239e36346c1258f089c433c6c70fd7bf1f65387608a89da855f3d5484181351fd90aae15782ab2215386e18783a29a1705bcb9f4d059a0a342a70cc3810df9385e56c86b915dd38566088c2c9aa303c49c2457b837a3542178c2f10af5383635895d8927710ec49d4df786ea58f26f9c6232c1936866d087949bd308fca2644b588c212d2314c48d0c51378e25090909acb03ac6b240b3811e02ca6ecc5cb21a1375616c9172921713c4485490180ce240200ec029003930f63648c3c936311b44d84dc381023d026d8c0e7190535262188d489b5f12f42c44dad86e25d426d5c63f2a65369631f955e9b43536cb5c4d77827235da00ec015003930f63538c3c9b3f0dccba34c6398c65baa603c55f229d12d625a8c06973f2e345cf856d1731366e3198639098654ea6cac215043207b48e44d9381c6320a6c7c0e31ee1362e02e81b926c1354615993b698b310d462c4735837a1bdc39a444189aa196c21195ba863b0c746a88441087210cc6f2431d863a362c22684451bdd362e8fe84531bc10c7618e91fe8f9b0b0c11a44598f9a11626c4c793060d23862b688e09b0b1adc9644d838462517cbc24d819f0218326bec2dd2c9135d69b68d749adf0b6442297469adb0b14a954d6388f24b6c23b48e1838e23826b0d5272bca4e3a6adcf3d12ce131ca694d598ac20dd48fa833082a7054c3654d578ac25d126aac6170b7e18f494285da863b0c74905432d86e60cb269ac0c91a4b160ca154cfd812a156c91e828298fb0dc4be74c718a3e13642904c638a2e143c5bf4c61acf219d262dd693170614345ee4c0b810a4d42603c5b31f7d02460488c711c792f9e65493c0955f03bc0ed49b982520c2a0a4c129029125f6aeb91f292f741ac7e4813b1b2d08de1618236879b0f343854977a5ae0c1a4a0c6ad26e1249635b8306849f1d9412748e984161ca2413c36d2791202e40585fc8f7f128426743f7807a0fdc3df80988e53209c375880d0f1a1ca242dc63f041a20243c287298e5217720a6c05d00b60532428d3a7209d212e2838d7490930df437e4847a56e0362422c2152766086241fc5f70c7120a626282c70e0a20fc422808b108e0dd40d48101109220a495b884b19d2381407a484b898a0b1c382883f108a211c1ba81a91092022cb6392b702024d5c0b083a9062a381454b84069093211c1638705107e21141ba81a90026040408f4847858e1c1441f8845098a0e940b0858c908b06947f794fa907f157c2b0941e90531c1416384c51b764fec04591911fde51d42af935685df1a6c17882ef2d09206608a89e68d6b18543549340879b0f341e5926f0e111a0e35a86830bfd1fd66f284911bc51f667219008812302446388fb704f23f6a138c09104e2263a3ebc29125151f2e25092368f8f045450b477181c602aa3b1c5c50ec35d542f3475d8ca6) (q (ReplayFast.packedGroup 6 0x4c6a84d598026356269ac0131a690f3600983cc98c3004c630483f802620fa0f2c01303c91816009860485df004c17748478026211a253c013094d35ee009932e92af004c4ab4d4580265f02686c0132e6133e600990188df3004c37c4cf58026485a675c013202133a6009914299cb004cb3342d180260b4266ec0132f2d335600997a2998b004cbd24929802624a2659c0131fe132b6009926e993b004c6d643e180260f821c7c013071d321e0098ffc98eb004cb704c3f80265c9261cc0132ca12e7600996589293004c4a44b9b80264f625ccc01328912e3600993fa96ff004ca194b398026541255dc013202d26ce0098cc48fcf004c3f34983802636ea4b5c01322dd258600993ee92bb004c95b4935802649d2064c013019124b600992388063004c01848c5802648ba40dc65304ca206a44ec6531f36099434d869328464a541868706903708dc38347138cb2194c25582651f3608dc34987068e23004c2bf88d51ff91a1e2bf959887b307041db41cd8026073210dc3b504362e145b8863d0e22206c7ef87130aba0f6426b868690371c445b8863d0b06206a388cb8916e218f4388481bacde1c4e5c18b89006651ec5bf4711806612ac5bf966f28f62e0a343c0131e1a15fc2ae94172f520f622c1c3750abe160c37946598c7e25aa2c1c013291e15fc3458ffc8957194c2bf841b116e505c34a86c311624d0c6b84483838204544b0406d80da15221ecc57f0a4216d21e0c20b0b7e0b8c389955c86b711ec8c043598b965e3a1abc0132f3633a4abb421b876a086a11bd423078222c210dc21b16e1080e32988d1040619b210dcb81170a18f42a98b0100662e24375879d04362e1ca0391810f2a40a42b2847b06f209540628687069d086e019936e842f004c329866d11a23c3499d863322de1a4c774420380261b0ca5b916f0e0d056e1b983d281f70dbc61c403380661b7c5c540d784ca580c0ac40ad815a231402785ea80670ed4019404186e253aa019c0330b8a194c76c907a80672274b3180330226589c5c44033913a085c06b86e100661bc420180410a6a14cc28d96632c5e33ac66e83d90ca64604a118cf90ee6489c2558ce5195a120c9ed934c80832274b31803301ae5664a0382170806227437186e10ca61c1c99d851b0d26465429d8c7519ba33d467c88b119ca321c258922707ae03ec0db8cad269a4f940ad4033913a598c44e80d706b2146c63a8c3f0de6400c019879506ae40a2019c65319f23c3410b858301ae1b7c3b98ce5095e010400c80330406508c65988b10a820ab434d840306d6321c3258cdd073608dc07d881b07ae1c446564203802612bc03086e30dc2099c1ad83570192321c66a80cb010606d407d82b30cb21cca020cb850082174c10d820b19390106009865319f212bc03080d7170a3c34458826904ce0d6c1ab8403043603246438cd519ba32740658083036a03ec159804107ae080c98d4359842e035c329870d0e0e1a54345854706b21bca487c0131dda260c018489d842e227445bc55d0afe1a6434985450c56106a44ec21701ae21f62ae857f0ca61c34458841b06ae554a3fad2d52f260de42b294168dff171445845f7802617da373c0130afe523c86a841a8b43198c43e441b8afe1c1a10bc6e10ca6106c5cc821716721b9c33b86e511a219b41da82c9098e2e745c685071f1a59d43d985652b460eba20dc6530b421a4c34b80d70dfe031c1ce8267284200b420d46ff80261bfc37089350192137c33646ff81ae16843498f9b042e02f416f89868b43035cb65979b00261b8410b8b39126a035c34086770ca63ba4bd3837907362e6c55d80c9044e35d418382c928610f062e88992842f035c1c88ee90026085c1e0858101ae0e44bec836d0d2e416413380c903a24ae21e0c21701ae0f0434b86930dfe4a841e1c30d0c650f067a480d6842f035c1c8941682d3590c34a83910e1a0db4a9a855d0c5e151206bc6e316010316370924881730d840b4406987824072033c4f71bc5019611596d880c71fd4686403f86ea5c02011c63d127900861ba93388027004c496401f86e643f2009c03f0172136425680130042007c1098f8a803f007c03184d9116e16842b0855d1a8a47b400980230816008410b801f02360314245806900ca527c44e8edd1e523c9c7968f2b1de2001c798849701ad018e26c80b900d2019c031802300260084109929715b611cc1e190fd081522ce79b8d2104763c82433c55d0de5184eb578f50832b34ec11c8d38818708ec7e340b98042004c0ca806700c602e406182df0426101a0cac195007d076e4d990651af608ec83b41958c26065406a8d17032a03540ed80c3203a007c009811b293e53a2309c1db0186065406a901d00ce019403195231b6653a44d98e1e83b7030c0ca80d5203a184c48781c1039225740ed86f106ee5294b69834683b7243c0e4895d0382065406a86131a2e529476488b2832b0654487806700c6004c010840703b61dbc94b8675248626ec0e0901310cd490e05c81d306ee49620edc90f0172019c031895d03b607244dd523186e2538a779c379118125b6293848a92a30ddc14a493d8dc25eca49cc2e31de522de034806308ed184e487806700ca018c00f80130c26047c1c494f10a0606fc4a8923110761ecc1d88379065e22dca7981291a82) (ReplayFast.packedGroup 6 0x5e0a08dc6090d92147c39891df045603e48ec92ff02361a4c2f2840102be3fd408e861d0f8e34bc1218f3e8e6347643648730a3bf3e2c1154f5f84625c84b0a411b81260bbc7af811b072647761de8674a3b32e8c2838d028b93172411881549c6f08c4b908e369ccb02ec9904d038c3a2fca5d1c61d17c1182611580f91e0e1b1493d84230b86024c17786a30d9218241a393d3281a147c0078b3b8206042c1c44609888235f4304442388be3844a6a43259a0619b2190c1c113d90c4e4e1864113e5086e2f2907d0bcd03e607c86c904561214190831304361a9c367862710722cec400861d17462e4c19289fc8437189c30e821a863f4eb414c4313884608ac8e386c9090a1a8c1f1966323b204748ee974f063e0c4c73251dd87924a3c7df8674a3b34774953822b0d92121421193af23b1477611586c9090a108c8ec85eb0a4646f28ecd1c7023a0e227afc0931ebe179402b8c3f1fea0ce27afc69b1ebd47461bc83bd26c648d20f7c69b03dd471ebb997670bd546f665493ae9feb482cb9097b904253d7e2e483391b9f5c84a2f866e8e630d1c08e8f5f0c3a1f1a0f7c1ef0bcd148e9108093066b5ee42568d510659046e19a811b06650c962b697928643189cb97411ba416549207cc6c904561214783927b2ca6148c19080570b861b1418088fb080a0f8c953930507be046ca6a929927a6190c18883250e62471c8e88dcf1ebe3fd47d5844301f10c86783927b00ae1b1420283e307be53549e9832106220cb40f751bb8a1e2f7a101c0930405435625b866c9f5b3eb491848bd8c7a22f26cdcb671b35422e253866ca0d30b2494b50598c3a30927f4c61d16d13e8625c84dd1c513aae2ad8bb69adf005c054422b845632fe311861d17f124063118900974f41a460f49018c3a30ea34cd6b70c2a351a332c6230c4e2e9a0fdc1fb0c6d19762708fbf01e60f4232dcfa11fdd1826049895d0cba0322115c22b0d8a024c332865112ba19ba301c6990a8918061b98d6e89ff1944bdc44238d92148a1c9c393064d1086049840f957619d2193c4d5064d08ae86a86c50d9246f411584d50cb6108c82c86090a3e1802115d1bd0456024c6d0858a864f13740644287873e0322115d1bd21aa1b14364851f0456135432d842320b21804304422b9202501c8dd91bd0d92147c1f690d50d8a17b41a38cc90d9e20bc41d87e30f6640a432889890ce64774116822b0d3a0bb4192832103f23fd48d9828700ba0acc7558081236647648e984a30ce64774b9b82c90e6a477c06e83b684573324362822b197e11bcaca8cb7081508ae3628cc90c021a7c271822b01261824339840f084213fc1938b391fea422c09a8f5f02063fa4b8484788c03180c30084772b2a4a7c33951a387320322480d0d509ba1b148148901131113fea0391bb0d8a0cccb9b812509fe468a90bc623152946f632891bc88e711ccb8494f0a3771a9c8dd51df8c462daa8ded5b521a946ee35591a38c463062582c9d7038e2c128b7c9dd0ae2277a8a1cff3027637327c4c2951f120a6286ac6230c4e2e12843c3af20ff0b2433a507789be19d2832c6a70aa215acb3a50598cb6108c3064c138a1e14546094fad9f5a267a81ac2ed071a55a44214cfd8c8233f2373c55d0dcd40662ae892d925a16f280bd35d25464e3280ac57d090e1512808d54506713ff61cd92309fe308acb7e4fe78b9634327f0c6df25f13f7e2b685071f553ede0e38f8d8ada0aa27a4c999143d3cde1b797b69e630b8cb194f2b85925b5a794c78f2cd53b967528b889d5306fc4b34ea78c7a2dc2752cb8b160237cc5c24e31973e15ac2b88b8e9ab3143c5cb4b8b839a2e2a453c129114d355e7189174955307ccb0049a9839e03623b6c1cf28ea35646ab475b93522aa44d4875b15e1199633294bd09761db24d4cee506f626a455e4dd18f0a5cb211bc6bb0ca657243298f0d1dd208dc15f83568787194c77494170d2e1a4c1e1836494cb15fca0b46b585c61ad24fcc9f914c92e9e30e8ba69a271b0c8fa4cdd8ca652da5bcc37922e927e63208b788293070c284814882ef4dfc0bb818a92cb25942ad855916ed25964fc855713e5019e8e58ead23be475c7fc8067238125864b08965092212347524965a376125c753406380c6344c24684971a21258675491cf092646f2413cfe11f7609146a04001872a000466e4713a5ea3fba388cfe720fd086e5d18507172503e60dd80f91ba1073610d871107220734178c6bb1dd1073610d87110e2607341c887952fb20bc4413964b251e2572178c39106861b0c176928d05e2518481a471384361c444b083910f2a0734389834292c30e44bec882705ba0b5465996c901911c4e0b486c310860bc40b341cd872207347748217282e1a5c18692a0839b0e44bec836d039e0f3c16a85211aae25840e641698afe05a2388c7110a0651a438941cd8ac20732389c21b170a1c44b318b890e264ba2388c3b50e2124be07280aa8e232e1410d8b891e5220c438880332cde2592388c21b170a2e247948833106224bc0198b710e261f3c49e8fdf0e222e02794d22d264e2adcb6d8b869de3081ca9382cb10221da490d4e2f9c5e2dca776c6192b3d004e00992249c57004c8434e298026468a70fc0132029378e0098eec9b77004c7154db380263eda6cdc0131b3536b60098e289aa3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f254dca9b07020dfc5794a9b95360df45554e039bc6151a6c4c1610abe13ac244854a9027031c1d345fb8b7e17ec40985dc985317c42f791329823304470191e1088e47aa608d1ef1c0e47da57bceb523ee125c8f349858ba230a2397c72f13092a7e35986fb1b122152397c72f07022a7c57b43d587aa3042867c61b0c422fe27f6c6df1eeb1b845f74909a6c64be23dcc7b92c0a433c903843924011ee648487b893f33dd47f646598cb227e2484c909240a10ec8ff50cf888a10cc9074eef9dde2fea7f6ca770c822eda7b9cbed0aaa28624cbc9972e0e0df41bf8a9c9ddf0fd45dd4e21838607045b2458d8b1a16ea70ac13d1fd9382e2ec83f89c0f10c48f34e03887610d48f24df98ab22f1a615c4272982465406381fa98535ca43194471885a11c260dd39518512cb63718b2c87ab0f546158567183530461ea8c348ccf30443338e150ace3072430c8611fd937961fa8a6a9ab30fd45da48c79f2a35647054765aa0208ec46345059c42050477744538a0a4f0c228c4531c06115c22584511bc91096b9d950b1bf21d92147c28f084a3dca6f5cd1d0472347a229ce0308a611342228e0688a737ac22992069c07433c70184470892382a701ce03089e48726a8c66f07a635441e551cdaf7e353a554c65123022aa481443598ca20d6219ac3352441446688c8d96a2a72e7c1e85145a25204fc7e44da99b5217c42f991cc9b53448c2f7912e8fab1f546ce85ef1b5144fe8a2913f0862454a88cd123087a449a867d209240a11546f350b7a6e64fcc1e7505da0ba54246c6823f219d417688c923d216d38c630394428c2738c411f86129c633cfc09b8fd4866b521419a47d58be21f525d2d1b51fee0c0c895434b869608fc89f843722892e7e05d81d48bc738c45cf905d17490a4e14985e28ecb542ca8b414b80de052a129c76504a54b262af90fc8dcf1b0c37352c38aae154c2ad8a22a573271c2ad8a6a85071ba49c782cb0505281e2aa8553140d3dee35585071ef5342ebbe8d0b25b90a6e046808905354ade0ee8abb29ae0322959cc1f0aaa28aa958c55716114a8e28b8b848a83150498f52a18f0a4a2610595bc850705e41028282a50b045494282fea50f4e3c0a08252a50b09140a7528380f601148bb96a6a4df08cc00c9304a45f07f46254ba9a45e281245bd26f0382562c5b040018722000243ec8b710f919963328ba8a153037c85451fd8d5247f270bc6ab1c2d126e33b849a9bc31a5c6f040658b9e019206bc36f01ad49d60789438975707345d54e578106395a0d9c6b103650ad619d82b4902b1b7c40a43b38ab20eca12bc55b04ad1c9e2a887269a8b02246a24d4981a635226c1c2b71b05079604681e489371b9424d42b18d5a0ac2138c2c904e102c60d880b0800706dc0014cebad3233aa672d65719c949be4f581c9145549762878b0ca4b35864b044de18d3a37846b8525586fe46da6acc1372041142e6ac850b17c92dfe2a8855914490e761ce8b7e9fdf073c2b0971102023fba929cbd70ab628d2924c371035146860b091a09b0300bc1f488c49a8736042ad8d42a4871e34b1552399596141c563522f8aa2281a912c50f15a9486e35586ad15a925ae4b58706974f56245d351df8a3e0c9269ec6ad0d522ba218fc373063e3752665cccb1a7921ce3488872981f2edc2a98be887ab0f542b58c0ea3b35aec5f84eab9d5628527f4c6231fd146f65a2837b161545fe5658557157d45be1a183caa0f302ec05e81cb0752211a7faca1b0ab62ef239ac4b10e693f960e3938e9f5707f42f34ec9863e0a5271bc0e3053137be4ff855b16f937862bf90790e151c5e073829885271c5c1498de1088e37ba6cdd20b0425360651285531411350e2aa8bc8929f0474003471f9592154c55f46619b0219b2101c20529e503e610180f8872f55141cb83388c133d042dd42d185a207441b983ce8667042c19945c9809e014c0d44473873e1984a5b44218aae1c7c70643b98ac24ac2115cde30a89086e063842c820f0ee437940f981f2086c23984d9084203e4115821b08e61a8c0498dbb002e4a5c16d86c909b212b41a39013023a4c84ada802d1b360c94281939d1b0623d432184c51e8216e4378855d0c123eac91a83790b920cbc2f38107129e07f46a1885122dd366e11580f9043611cc26c84410841182630e8c0088e708ac07c821b09b24e7494b8d9b05be4b040758dcf0b8a3e2cb938ca916ce182476493af08e5373e26c8caa9b3703e410d8d03ab6a13646be8655273a024c0644cf9a8a216e25d1c61d16f521be221843b1a59086eb36822b1e0e170c10d83df0ca24a62398cb3f0c82295a304c0931ac611dc05e8d9a868b51841a2441f8126252408dccf90bc903e68ef811b0c121b2411580f923b2509c200851f0e620d1c20f88f52a1a308c71b9441225209048bf441fa84e171465497272746107c54b863510de19a2398d42707fe17140498d7d11ee0c9c192c3252dd1107e61e91d90d9e20c43c281fd274618d4321970f17463f7c681439389865ba208dc6090d9203e408d80bd09aa147cb74841f0649046e30486c901f2024c28f87311afa477c08d91bd2f7212b416c83731fca07541e7411b8c121b2428f873123be08ac07c8d7d275a047404982ef02365ee425682d906e636ec47a8dcf07260a6419c82c11c52) (ReplayFast.packedGroup 6 0x1c628f0cdf313b10d5e23983570e0d097e1ac862304be2afa7cbc5a123c1242635687cf0f560dfc48496d69413203420649cd87ea2e1a287ca0913990ac628782b08cef3e5c33b868125d948f600a80c89ab317546ac4ba9a5862ea2503c551140d0b4605b82d08e6b0acc39a4dfd81ba37f218fc2d9063d0c861d5832080d30ae4034490fa682243a6f2c16d082d35160728d44930337944c051d198ca18fca505065802a48f2010c0210d33085c468865305aa0b746bd866c8a47024c3298da12b6a199212fc20b189500867c5802104be419492192b301f21b2429182d92f722374328869923a14ace010825f01f20b646ea8d9f03e64c9a921c25f00423e2c36487752f7249063288664a02b3a4c8f583591616082c51e425f84be40541ac8bbca3d718f45de501584be3e2c5fe4dffa8ea158480a80c89b1f303c9b849a9a6c620f212fc02104be26a48f58dff1b1e59c4a7e92169b1f00846cf825f13524c5c16c86c907da363a8f5c0211b3e4c5c12f89a905b24dac41792331f161b246a38bf11a062fa46c7cfeb0a3e317465c824519350b3e0ac90cd0915097e16780211f161b246ea8d9f1b1e0d0c12f897313670d6490b425f84be26ca6c7d221065a4a3c0718b8c93670e344b3928f13650b3e0108dd51b3e0b3c6c791eb242f37cc58451eb86b2363e0108dd51b3e0b3c7c58973a9424e0c58942cf85b21b2412f897306860e3442189671b1e07444d98017059e55440b390030afa1a3c2a24973a4420cb44d9837909ae25cc41e506589fe24026ffc02105b2403a681d2152b8641924d4cdd505b20dcc4d48379057e546c95b856509ae54ba63ac6431e6d2f361ae8c748eeb0b6494b41ab893606ac9b843598c7a4ba2010c02115b64ba2010cf8b00422ff2101d27f06b100867c58021040629da3b6c11505fd080e07c936b10621e147c5820313f2551c60787152e5a2c4a101c6a70dbe3aac4fc937080433e2c010876d040629bc311921715d60814b1587890ca240a43bd82552d7e19ba101c7750c4637fc1018d47209e490467988310aae1e1468142038c8247ac5618bcd0a0e080a6ffcdcf15511dd635386df155219440ef8dcf0cde1dd4ad989f91cd637fa920cc4929e62b8a8b7d24310212556a4389548edb1b243b6820b26511db63b68f8b1c5b2bac97b8a949ab30fd45c5476d9f161db490f8d58850338b41404d59a6d620c43c2962b15991db69b588310f0a1db453b4d03ac562b0a3b6c76d25d12946524911d14a100867c580211a06240434c904f10621e14311861d152258ac5744d03acc23e2c4fc9241266e082c8f98c01243e29e246ec37522dd1dd62af88dd0ee932febcc91d895b73e2c4fc477585ba3fac4ae84a70d1a4caa35ac20b0d691db69448774866335645f84021acc23e2c3648343197e0084a9083311a061992198c33100420de43b685031f161b2c4188adb2566159426c952ea5672024a8d92b295b7240c56d4cbf9f1632fc3648f8b068604749a2952121ba3d8c8969075044e1f1a9a2d5a720594d0e00d919ca683022c0478548a67724bca4a8674a67352841038c64a66f2b3436688310f0a58ac53b45e18416178299ad54717f94b261bb92c8a0230dc4b16422b87c208aa715d2931c553dfe1bc82c91efd0d96176901106c913ee32184faa65f171431c866911b14be697c85eaa65b0954aba4d6fa51a210ca30932c8e2735bc389465b839e15841ba865aa1a3040c868532daace0cba7a9cf331ea609146994fdb8b1615cc7ed4fefadfe597a389c1cf0ac23fbc389532b890e18ca1e6c3950d860f32994c34321b94c9e93b8406a63f0de44b3531981d60a72984c36d07220f0a975d62b25d63b6a97ec1d1094d4be6b2080510be94bde1028c4aa26b19dca984bd3a8c25a0a3bac63d0c7e2902110c38126d620bc3c788310f3220f4a8d84b10d4e44741739135060e095411090290eea19045e947ed8a121fb296dcbbb012a29ea484c2c912114b5ebc390d2a56730049598bfc83bf194481481df23014acea938a7ca4c30284abd523d816e02fc060949724d2101a90ecd750191054e35581528e1b4c5c9fa8298896f12e425b870ca41f343c6ce82391b7109fe13f96bd2cd13ddeb5e827c8e071c0c3828356903709947bb881aa413155c53552078d5a0b9ca314b25844e2c92902c0bb05a60afc7645201840e563a8ffc3271e7947ae31f864117814796905823289b74e1c26d926883ef08cc0f981f711612dfe5bf92b2a3c3198cb12969104c20e828e6d6ef1ac519e63498679074946567778b889f4f2bec59481c713c53bee53d8bbb012a2862729ce531df6001a7bbc69311613c2629296632e9d1cee31a86370ba2122a238d1a50e7602f42384d699eee3c246b481371f4d433e09b8006a12704ec76e4f1f91763c7a6ebccb71bad35562ad8d549f07129c31a4a6f94de3e0a33cc2c7057e18d20f1c6ab0d5230520d5c6792b1d03f60d580fd02ae4e240f15077838205f2710c63d0dd528be7108a2e9f072f5c3208a94985b3e0c6994bc98dbe1b846164a558d122f223ecc63d0c7e29521d3c3a706c5018e1478063026e1f620f0cf6f200a04d48494091812204dc0f045058a0a47346994e07a88630ae838866c941319045044985a32a30ac017898495e74ffc93090769557433c77744db89b6)) (q (ReplayFast.packedGroup 6 0x3e9e4638139028a353a7c6c1f32a420a5a7bfd4ad09153dee98b931900f5241603d80ed12093d1632084209e6305942b9854c9e5702ec9014f1985724b1a787d20f219535a63e68d6b258d26ee6b48505114626ec1258241026a34ea031c06316e13c0611381291dbd3a162158429017a3c3a72cc6bf0db10e5636183951fdd394e07c883c9c6f3d747ab84311eb11e7e1658cfc82e3394c3cf843102e240cc0b88e591e0137e6a30952506c5378671b8ec886670ccc34f4dd9864e422a29ec53d0b0926ae36289aa9adf50f47c14ced8d863ba437f839b255d0fc61f8942683d707ac1a24009846259fc00446fd84ca3da41d9837910b21bf23fdd2bd030514b629687fb19d9350e6b786c5206930d63629029248a26224adc63f12b50f361b983cc947330d40e38a389177001c45d82791e8934060978f8099cb1b7cacb4cdd97ea070c50c42b585da0e3415a884299175c0cb2f445987ea11642ed4c0d85da19d426b84df23463da25d4c2ed1ed12d869048a74939b27345dc4b2d85da0e6c7b44a07a586281a4adc6df041a256a503cba9140e37e2101c20323012ca640087ec95b7129c8ff4a8d95521992487c6212735242623391da90fb157cb7d890e8b931724049822110fa1a64bdc8909094d256e3db91152b1d1c4e0179554802705842af90570346004a27dc4fb1939196e32d871325e917262ea85c911bb5eec3fa45c98baa08841ba887d1dea0b64364802111ba0de42e489092e3e256c3218655107a0e3c80a495b86ea0b6479e90bd09aa2e347c44909a0f20994b7945c9aa320dd477a82d90ac2073c80985c90d1e1a343b78601130e00bc85e82630142195c41f8dff091521f62ea87f5842a0082383c63f24011b9e74285f91d891a1e8f785f9227519dea7f81f31bb1148e31f820d247d143e13283a689f709a4672432d86860cb21abd21509f6256a184d1f31c4a201a158c6ad1e6205da110c623044205dc0fe8c4b157d0886311822084bf194cada422182ee07660fe8d2a82ef07647c58177176d07667c5802102ee0764afe825f01f2088415895470dce0c2435586cd107220049b886e306ae1fd436191f513c50d5e7c5817703b20884afe825f01f24cd2184cf8b02ee088401081d92bfa097c15880f9143e1b9c60692d506f2551c66e8c18856303e45aa8b610a0e3deca9686e316d6344c57d425f84be3e2c010817703b2088436482b10682075c45b8c8a85635bdc5f8425f9f1605dc90d81d9181a287cbeb8ad483b305dc7c58eab1f1605dc0ec822104be03e408a867684bf03e4aa38a1f146a1aac9b886e10dc6289434389e283b307640108f8b02ee097c383855b04420ac490d86c915d612ac56e86e10a464dc212fc1d90ab63e2c0bb8357044233cc36f8909244907667c5802102ee0d5c4ea8a1f04be350c0ec84ab24a50766171837f03b1097e0bb8f8b13aa0b8c50f921b0442143c51a830913c621f412f8a3490fb05dc7c589410dc221f4512430985c61b8c1bd87cf2a92104c3c881350611143e36f8cf306fe2654420435780423e2c0bb8b4c84bf1b242914221844219040bb80211f160d5c12f850f151a0bb407c81771f164bdc8078f691a8e3dfa546ca5b113a2daa287cf8b004205dc07c82ed15b64dac41d87b325661ba40bb8f8b0a1e2a347db8a8095b72d5452d8b611ed2141c2b6927884bf3e2c0bb822106ae008437480f915b62ca412f87070d561b3441c883b10021ecc3facbfd1a8e1fd45f8470782ee3e2c5ef425f81f228ac50f8a350d86194c774870706f2159412f4b29a6d620bc9198b2d12723e9c5948f8d16392cb65158a1f1092278a56dc9eb16aa2d8457d86ab05ca5f4a559c47b04aa18e21abc22101f20d5a4cad2330f1e06ca4b9c5070fe924e6418883b0f0a1e643d98d0a8c0720bc41d92330f665dfc37d42219f1605dc559921b0442351c367882f107220ec91988010f6628545668bdf17e2585c3fa8bfc84433e2c0bb8ab315b62cb41108d450d92180c2918bfc8c072b3490d8d010c064a8c26c95b5210e190c4ca46038d9e48d441d86430cde1ecc795422195b63e2c0bb822117fa24e44b98de10c0524e690d86cd10761ecc4188799159a2c4c1bd8351076205bc49c422195b608846a2c36f136508867c58177159a2c4c0bb8f8b04412cb67c5817714292ace0108f8b02ee27ac5aa82b1156529ae36f8b2c9367403c4b980d510cd25ce30196410d36006c16743579f1605dc56d91eb12e60d5c5fe42878d8632cc38394b70b020a1a373c7ab0f5a44d43e7425f8dd21aac283871925c659d20bbc6e702ee56cc1ac825f004228045de86c30ca61c1c2b28b3f176a071c1548bb08dcf05dcad9835904be03e40108f8b26d6551c41d87b325ce4dac41d87b310621e643c291e114d62cfa0bbc35904be03e401089b32b5e4e6c95c91eb1a8a3fd4500855517662c2478c86e706f2140c0bb51eb85da180a6a2d36b10761ecc41887990f0a2804535cd0b161126ce1ac825f01f23e2c4d991eb05da180c9cd8a6a8c0717d4b20909f1ed2403c6a2801702ce47b4866857d090e180a97bcd1314dd47ae07c91eb16121b8c9b886ab176147ae4fc91eb06af1b0c3298f0d06ad4bb60e68b7c93670d6412f80f900423e2caa3936b10761ecc4d992e785da2cfc4fc92b39ed24b9c80752438592) (q (ReplayFast.packedGroup 6 0x3fe07f80cf1d3a319ca1a40ffa3063344a1a40d9808600241a140cf8bb2125c5ea40b5a31604f47f1404b848243aa021d317037e3a8c06780b507e64c3c8d891ab092e010c1578f550e721cac3f0804b288a4c12025c4650f7e46b2021c3f323624c5c751930f2356125c8bb8047085e119493491b7235a02ec25083d70f7e1f7c3e287bd0832010c2f690a728b6434a004c009009602d606c91b3028604bc7aa404b8012012c07691b1262e03fc07597651d46434c98791ab016a125c39287bd020a45dc23291b7235a0f5c0214105801206fc15791c30265012e00493171d4603fc869807b24d2012c02391ab1eaa050c8d983f308ca46c48db91ad07ae3be207fc009262e4fd40248e112ee649a421780ed135e1b74b3e91b122f23a8c88f91b501020b4206cce152365002600480d9020a03fa0d4d1f9028604f47b7812f2009041698793bc81ff4ef4bb98e110d7a119430785cf1c85036607f8721261e06a406c890322ee4c1400b8105275e3ef2168c05f054637f2082c5d9048e460a06cc1a901b2002407f8721261e0fcc04985ed0d424c5c23282d1008e561470281051fcd0b4616890e51ce6437c8708f25092e02bc415873885a31764111c92d063608f489841a981b20cec00480ff0e424c3cb1483f30bda1a8498b81bf09b65b3423288b707f208f4467929d01d6067c9349545002e006c11182d103520c442af866d09de0caa1fcd0e51ce6437c1fc90e0919f091c8c1824723123a746c3918489b70024390930f2c520fcc6228c111709036600480ff0266233c7de80d92d9a01ec98280bb003208bc26d40d9867a1c8409988cf1f7a03fc98780092c520364a6684da925b3fec09a8f6481b306fc06c83cf06e63522467c72100121af48bb877f08ca02ec46785cb0c1d233e35e86a1296a04147024721a77a002215ed13902863cea07fc0090bda4c5c75a90eb01fe463413c82392276181415e91ef08ca3112302d1f9206604f418d9004857b4c5c75a83f3261e47dc84691e681ff06fc94e80eb03c201c6a229268801303fc1f9892301fe4c3c1f986d300e21a840df851908ca181415e85eb27ea012406c8009067918161118ddd24d1088e1ba8377262e06fc02480470bd6067caa282231f790af615e821500e24c5c0df8605253a03ac0cf92692a8a00647de81e1201a136a302c0ff072f0fcc33a4009a62e06942af902524d202ec004839706ca067c6809585187e0ce215ec071262e06fc1bb82bd27ea01246ca81a4857b01c407f83f3261e05b498b82bd21ca438473990df01ba17a690c84970e5616363f087be857b01c498b81bf057a04cc19e8f8d01b24a740f084db847a0b4679d81351f950af6038837701fe1b4c98b81bf034a157c14e8c9913620e5c0cf40ffaa1e03fa0d2c1a9034a09ae0808e04844731240e4820b040a296a07fc071262e06fc07f929d01b20cf207fc1bf1dce4d3c0cf4071837e03fc03893f500925dcc9348519016e02ec49686f1079e1c82038c0ff262e06fc11186d307e64c3c28c917700f64c1474280bb0032005c6088231275e078403883390d360bb446785e91cc627ec30c89fc80e301ec9828017275e02f48bb833d05a201c2111c0ff037e51a436a86bf1eda04cc77380470efe136c05e80ed0aba163208dd0e702863c9207fc2230676400481a82230676400482b811b003208cc024804b037e4c5c1f9813303c23ef407f8373079e240c23285eb04d63cec7b580071eca3d9c2f98e0a84d71f1c77194a081ff400411190570236012419d81331f7a012c2f58d4880e30124025801b00324c5c05d80bd01d601c41e7842706da0af48e3826b1cc640f407f411b867606fc98b9269016e03ac09883cf1dce0dcc15e930f1cc6181408d82148c0b181481e8fbd9e4a04d47de5057867606fc98b802b002e49a498280bb01d603b41e7837306da084c1359035261e04cc23285eb01fe352681e81c3189103fe87290c121c239cc7de90df01fe4c0c6a4503582663b9a800c77f253a4d52111c2230e43543c19e4225a3f2050c7b74223867a27b498b81bf07e64c3c08e90011ede3ad48fb91e715ee078401c80810e720c6c39287212276017c1128223016247ec9d7802d01ee3d3c00883d723dd400630c88b7241a19d24f6c9ed0642070c5b14ddba31644e411f8dda9edb4c148bb801702623b9e7738135027a3db2773cee702864002819d1f9028604f47b79315200940562118f069feb081453b49b193624a7433a41ab81f206aa60dc5770d8a077a5d3cc1b174e30627f7c4d521153ee6baf82149f6b1144a2784248e7f1cfc923496b8ca63c3410b88d191a23d6c07984b3173622c4349896b1dd13c3e42c8848909b172c31a82850429127e24b925f015d0d5e418882f0fd648cc1ab448d893e12344264d87815e1f0c39180b5040e0fe23dfc4310f7d35de1af93de9a1f59fc9404ac397ae2b0c1bf8b4298372e9c60d40c38186343c6bb8239241e13d469d4d779b0e13d469c4d0f9a1e091411f8fb49a6f0514a7c8d19827e3b7a640d74f190234646bb81431a6d34666408d191a3534fe88191a904724562061cf0f09ea3ee40618d3e84ff0b2c13f4d5983e6101a5d5d2932e4518263b9842b20e218225bec1cd175635645be4dbf91463e9c6df8139028a34fc1208d3a9b7f184c6d182411b7d) (ReplayFast.packedGroup 6 0x9be1578b91126633d45ca88d9033a2e4c7be826914c233b49758ab884bb0abc5c8826f160609743218f7d0ec6236212ec26f16060b44b558ab905da0abc5c882df06f209745ca848501f227dc5b9855b2a8e19047b48a6084bb09bc58182d12d562ae416f8379033a1afc8e1831306360dc412e431b85da2f4c1b2431385962ea453042df833a25c449986fb216a216416487b307620b2c0e48a61181a2e3a168c1fd055e3e2c5c8426f833a25c4172837d05a255ac37d81fd10a621643cc87b302465c349c689f704aa0b24137895114c10b461578b910c86171446c82551f564b3a157c20b055e2c0c0ce8b930b7e4d743c4880d0c3224dc2ee42af855e2e5449b92e8855f06745c986190d420abc59b803305a22984801854f1c5d0b460ce8b930c3216fc019863f1ac2193447481790a9e573c4fb42bd86f22ea2157c5d5039a2e5c0ce8b930c320abc5ca85c9243e5d0c53042af86da17540e68b97033a2e4c49993f10a9e07c453095270c7e28220f8c36d04ca0b646ea90ab1f125464389804f03e24a9441f90cd299d0a8e38982ce84d703e490f425d93ee0454ae583d8844b4cc491f419d8ca24604814927f033a580494c81f2833b0674111c5cb230249fcab0419d972a2e440e68b970c46067453086a7217a5ee459b8df316063cdc132836f03c30de49218f88833b188c9cd4175802a457a091c7b30f1a1e74685411ba6ba2c1a07fc6cd26d61aa45d740cf8626551c4ff405586de09948cc400f811e03fcab8800f091602f4845400f81fe19d4ab8811b0096023c351800f212a150c29d8055019e3c1c2e180571a1a4c1c328976920525804ad081e4819f01548b081fd001e14ec08d804b212a0b2407f86a328be033c2568feb285a50d45f3866d04ba190c19793f504d6089416840cf80aa517c007853b0a86046c02590952ae203fc04786a3033a5bec0b081e1136e5d6c2e294272ed65a5434f805707c24b0447786f302464ebc0ba86c7019e358a0bac6a30d3e1afc0ba41e18422083c018419d80aa003c29d86a3033a015400781e1195205920f0c055001e14ec2a1811b0096425404786a32b424f044db84870b8a5dac477869f25824ebca7881a9867a1afc1a3405581fe179c315866c801f17142f385c50bca55c407f804b011e1a8c02a80570de219b40d484bf0c5e151c0f086950d3a13b40078223275e24c2111c22312ba265a111c69d0d2a003c9ce88ef12ba5b5419f82bc80ab55c408d80ff0d461794379853719563b6402a82a3044603fcab8805702364fd42568d7d28be1a8c192851f055e0af2168cbe710c10af66e2911f048646da157c6d32c610a8e6be8cab25ca477a111c22300aa3b646be86a30de603fcab88cab0a6e53ac08d81a90c86179402b804b095a517c5ce916103fa0b241098ca917ce4a04363832527ea04c4369822504d738cc0038a1b14fa02545de4225844a001c1358abf07d6126415189d3012a291a151c6df08422b1a135cba507022c442b68b0c844b1b7c6328225070204544ec89e11e8a2772112c6df157e1904565842119fa274202ac223097e023c55d80ff044655c4655945f0d461bcc29b94eb0576179416f92c101d632a402b808f0d4600c494093af00aa089435f96f8844b0cf4a78422381fe19b20f0cc3906d506a625e811b0096162a08dc0ff0cda18ac02584bf0bca52e433a85e719563b645b3808f0d46219c9fa84770a32517c1468057273a046c8ab895d042605d6351802b25025be4363411b8d46219c146855d0b7233e49604105a88219ba07fc0d90b8a023c47b832681b3509c2e288fa819f1b4ca7840b5816a033c6fa82411b39033e125823f229102d68cf8db90486444a057d11b015e092c1219110815f36dc1208d988097505c329866d19d619ba021c96706e6378201dc2c520560cac1888872801302d400480db00864c5c06791e71d6a03648bb877f01da47dc57b80ff009643ac057803b08ca1cac2c691ee81ff4c5c05a80cf01b21dfc0768af723ee45dc75a91e70012384489d805f054603fc8f78465035103fe01e84a1246e09ac82840d9816a033c8f393171d6a00f400480d9008606fc11281e107e60c6c8fb8af72276017c151804b2ee61194aa291ef0f964142067c0b50012036c06c8043262e091c12080ff020a384489882bd1e7639f40ba977308ca44cc1f985e9019d0416857831b1f7903fe004877f01da41fa067d0e51c2244da05ad2fb20fe0022025c239009502be302913a8013002406c8043015e4a749fa8ee706360af408d823d044902be00480b52316050c0978f4a80134c5c1f9930f019e10bc232800927ea38448c48e9d230646348c2911101ba12842f9849f015e070cbac87c28013033c232930f00860fcc06c9317001243ac8728e732192438486f929d092e3ef4792873906361c9485787c50be602ba067c90322ee4c147a58017026a4ebc7f1400980860fcc06c800923ee462494e8f6b026a3ffc18d823d226d0026232842f261e0fcc06c931701ba03fc07c80cf008600241a340ffa3ce47bc8c68eb515ee0f5c94e8f6f02ea0fda067c0dd08ca10bc98783f3262e033c8f391ef231a3ad457b83d7253a3dbc08a83f6819f4c3c06c804300124c5c0df85eb01fe1bc41e7929d020a033c111410581b2010c98b8007026a390411e831b1cf9)))) (q (q (ReplayFast.packedGroup 6 0x181683585e392f605042bd458d92f615ee0978f38893f40ecaa28fc886a331dc37940fd81fa0d4475082050af645fc07c849e86a303f410280fd06a2178c16596712b661ba42bd917f0d7e09fc2c6901728f23c4c749427f86e20bb40b0923106d20de412a827e8af703f41a885e3059659c4ad986e92c5655bca0a87890b1a0de43bd837102c25ad41b3449f86a2178cb3880fd2b661b249cd864b23b220c441d8f8b0f0a1ecc0fe82ff26ba044c7d6858c86a3127c07e95b30a9e5d048ec83510b91127e2a795b306ea4fc4750435181f24e6a07ec0fd16c2153cad9917b1d42127c07c864b10621e141a8858d05a30b449ae449fab66153c2e4974123b10d46b3895b30e2a1724a8691d881fb56cc2bd8b610c0a3a84b3880fd06a23ff49188e9306f2546c2b2849e86a316342bd8b610c0a192c1a888308c973a8436686d10d565e042ab8bdc86a31e14750935d03fa3e2c65f40fdace2149c2f1857b1d422d8430295b302da153c8bf86ad0d9a20c441787990f1e03ec2c6837b240e48a41a897bd01fa5b0a07dc16101f5181675085e301f256cc8bf862323b23e2ca8681fd0b1a56f4ab7837b0f06090479445e981f2546a2f1d771169516369588b108af72d84ad985478a9e45ea296c6bd0a4108ee7998d3304763d0a291c151298d0f0e3b186fe86bb1a6c1e1835d1161136e37186eb0f3a28f40fe924f22ea12f6164825512a1127e1329540893b0b641b984ad2f7212e41c780e7212111de19384ac8843156408a948303861fea20cc2a11bf90fe632087b687ef1b7cafc43e18a1214b21c9c6b70d5e2bba1c6c41907ee0f842dd85b50ac20e4c0bb80a7071a15742108477023a0fe223bc4bf0c56122c2f2871288430e4c364838d18c510661fb83e10b7616d42b0839302ee029c1c686c90aba5ec43348c6307f3001c7c78f951f0e12443288ba287ef16ec2da838d0ac20e4c0bb93a507ee015c22943f7871a16ec2da8561072605dc9d2845087c316d42b0838d07bf04544fa439387262eec1c683e107be07f42da85612c9e2e24aeb85db0ca22ffa1f0c5b50ac22fecb2783df03fa0e342da85610a9e16ec0df8a1917120bfc3c5875703064b6c10893a508a50f7e7c5839317f60e347c58393232a100c2da8561023a593c1058f26872716ec33a86d524c61afc9fb40c3818641721c6c38d07264a5c15d847926d248f49344393898611ba1c6c38d017a0e4a1c6d2970b6a16ec2b08d93071a05dc8b982bb26d25ba41ef8835203a03245cd94ab0eea024c8b588a4871b16d42ae86f10b7645cc94b9369071a015c33493f508ee0f7c65882bb098638a40348b9d07af510413b438da52e4fd423c43858ada478c706436d8f0a4b32048c09106d722ec78f4341803250da14fc6c901f217241a041af8a4e161a0aad743065e0854010836b251a099c421836d071a0554317838505da1d741eb81af2e860cbc10a8269056a0eac18d83e1053e0474b278f3487c3325c86986f30a76559c1e4905f091604647de43858ce224a41e7429f86920c041c2829e87af228484a895d24390e1615984b1278e1bdcba5429f85660d241808c9f0de614ecab38fc303720e143d287a7053e12bc92d90f8853f0acc1768649053e0fda1b5c1af251a05543189743065e210c1c682b5017a261c2438d432ace059c1e4801724d20f5a0d7d28d02aa18bc3189743065e08543ae826704d2095417688a110860e341b682b507560c0438a836b093a261c25d84bd09660b24010952f17920c6cb0983e1083206bc884910107f2419a20cd05f21d243941fcc595151e148c61841af86920acc1fb881d0f420e142bd81af20c50fde159864b0c921bdc2f690f91bf217e485c43e1a8ae061c64a942c86d7211c16fc1cb019105561b6928d04d20bb48c08df9071a0dac34982df02a90dae319836d05da22841c6836b094d0f5e10a811d0042593c18d8edd1e0604ec68e436b85ba0f3c0788674865f5d0cb93838d001d0c6e105820515250c4ea8692f885fb1acc183970510450b161718227242658aa157d2ff0b861af4b1c952b018e0b14945956284bb0bf4424419d84ba2cdc157819d0eba2ae216fc36d063506760ce82af1266194c67a419d972a097459b819d17261874917802085a307f401042af85be29845cb825d166e06745c98205055e2c0c9ae87830f1a1e3c41d82d115724b9476d8b9485a30e046c242af85be298410282d113ee097459b819d17260abc5ca92e51572569c113811514c227dc5b9933b012a001c5f38e6c855f097459b82af17221a8ca16854f05be29845cb819d17261874aa3864116e50b7e16889f704ba2cdc1578b910d4606745c982df172a3b6c418875306262ae41978b032006210c1c6854f02a2259c08a948c865f2e5c16f8b95055e2e440ce8b930c3a4ea4195c1fd1f150c4e5cb82df172a097459b819d1726187416c911d18962c0c0fe900e85bf097459b82d113ee06745cb897117264b9455c97b9095a0b8c11384b929061e0cac3878f13824c7c18342d184ba2cdc1578b910d4606745c98375090a53ac9728ab905a212b4ad3822720262eac62d851d0bc64562168c2af1722097459b826f8d460dd4a75976084bb09745cb8653055e2e4446c825504ba2e5c0ce8b93126633d45ca826f16060b9476d91fd10622ae43cc93bf296d) (q (ReplayFast.packedGroup 6 0x284a069c1730596081480b80d282e72fd407c834904da30d45f986a90d9a04ae6e8883081f70c9c20740cd8c32033207bc6df01a70ed45fb40cd819a1b7c3408bf7113a577453a40cd81fa23a2065c55f01f502e68398d6681630dfc85a40a58daa49ec78385c3080211746cd860e813b19045da409b97ba1ae409482c481331b7c07e88e9012f18f45da4071a3e620443c682f90d021ca202ec56102ed016e2bf841b058e1c2a026cd0d296900e63548392806b16acb9140058942125c2188098800701346cb80b90006449c065906b000a16cc0ea8035019641ac00191270b66017425a912f225a024c01c8e7b009a365c066805b0102000c89380cb20d6329c6d489bd00d2447c39a912b24ea0b543f3405d8006449c065906b09723efa01ac04d0006449c2308467006a19ac4de4035a242448c896816d007239ec0268d97006a0334065906b225e36a42578c590f861f2439187f7012e37a4136910f153250fc7dc911f05561922026c003224e0fcc0019127019641ac02685ab225644a497d912100ba118c896912312161f0c3dd938727f23ce41fd90ac809b032c835804d270e3ce2026c003224e4bec89080cb20d600149368dfb22aa01342af8187207601c4892808f096625746a84071a25200e473d849317665e042948bbb225649f436c404d8226032c835912902723f24936800522aa00e4aa281a68073032c835804d0006449c065906b000a4c5c6cb81d50b6644a48a2814500723ce2001c00300e24c5c6cb4071813601c400180cb20d600140ea85af22524694058409b80e2000c065906b24ee365c04d930d014a3ce400b8137275e3f2204dcca7000a032c8358d2900e3000c065906b009b06640cd8ca70de500e6026929a8007032c835803900063f246cb81371e72329c3b5811c807304ac89080050221000e06980710136000c2639119019641ac0978f391cf6551481d8173275e00940dd80390266001489680f9013a44940da8da90c1a470c5d6409b885e000c065906b025e3ce473d9545207605cc06993af004a06ec01c8133000a44b407c809d224a06d46d4860d17fe1b7404d8c8a813b124404c4003825e3ce473d9545207605cc9d780f702564484001845d08be06e48944003813a49fc8958003224906e60a28d96836b0aec25f927281a744b4002812b22420444a9f409981a62d5c04c412b800a04ac217844900f6365a095ce7b092e032c8358ca705420f6c09580bf00d20d3480e412b819641ac0dd849701a604ac0b68b57243104ae065906b194e01a488f81bb1b2e016c24b80d32ba2133c3ed83fd078e06ec0698081098e329c4ae8419225e0acc396812b037206d48958fc9207615f4ab34419995a1bcc2d7838c87fb032c9ea906a869b447c045808d2fb240ec885834d11cd0f6e23f82a19cf60a8400a8049215a44b42ec902d092e00f4065906b03760f6c3de83fc87b7125c06980cb20d61c943ef9219099a05b42c7926c83771294251912f195a44aa065c0050376365c0658fc9026a1dfc79c42a1800a49a2065c1bb1b2e01c6002807080bb01ec002c05d1b2e001405cd129228a05142bd4005800a0176075864b0ce90016002864b016e02f405d805d20d62e64a32941a80bb06fc2ba4005800a192c893912b0b2a032a002d12b000a448c02e8e7b0172032e83580ef221e03a46f48d9681730204030864b224e10e46fe80cb0c96449c25184390376365c075910f054a0a8488f910b01721f7c3ee87c50fa218bc89283db092223f4254847d09ee40ec2938fc906c205aa05cc4390c9602e489341bb80d606fc2f140cba25e032c88780eb1b2e03bc30240cb810201843259127094610e406582a721521f6c396874b0376127a02ec005224644ac02e912501c2365c32591272256111420c9120888b12343ee87d10c511066892808701c641ac072910f00c2192c8938439088a1064885444580a203940708db505165c9c923405d8c96449c25184390196017426840b98196134202ec0e301c2018432591270946032c3ed844501ca1632002d12b000a017489280b91b2e03ac2c6c58d221d02e602e91250b1a443c077906b0172050479c458d854e0a8437d912e817301ac36d405d8c96449c251805d0fba1f4439180b9221e039407780eb1cf641ac24887390b191b6e097897a8173192c89382a50542447c88586db1cf602e48908de91caa365a05cd2232432149c294816d017240ea36dc0e101c615d63028d9680bb10e43259127019613342488e7b01ca35fc88740058c96449c89584a3000a39ec07080e501c6443c02e8d9700b6192c89384a301961f6c222c74b088a25ea02ec4390c9635fc89340058c96449c89584a30872032c05e8081000a3f2402e81bb0e5a1cdc3ed87f9099a125c2489121224a496c293857509e632148944005817a02ec05b800520d603a4387847f9b2e37a48874445aa8a40ea058c1451e710016040864b224e44ac25181bf088a1ed405880050db64494248847e8db7016c6cb864b24fe2d9c23285bb026644b436d80f91349111621c864b224e032c05e87db099a125c2489121224a321493f912908be051c6cb44398c96449c05e842f0e2a44a422284392242503c89147158c96449c05e8715225a111c64291208e2b192c8939123087644b237dc62f2215192e0768d9701e2) (ReplayFast.packedGroup 6 0xaf41d844cd83fa13322bfc1c904b911f6b4c847c80f30ddc03c457da02a49ea2bdd4df1f19116630b845881a303447c1457580024bd211bc001046d00d607880348a1f173c7f844d180d61d92267c3751f09114e217845284574d0411544cd86ee4ada25bd78117750c461888bd2807b351c5fd4005807a001225ac1150ab2587a257c9031bee01ea0ccc2ed03321cf2255c32b2bd912a607c936a88e70994348963f08e51296a8c81668947071c7e844a18f32355a082c1051f15127e2e281592f1a255a24ed7b9095a12e4a428f2b1f7e259c329849d0751125ea6f92271ba9124e1df87cd1ace368c0a1813d1a3e4ec469d43cd86760f321e9c4f907a512466dd801711ea1b543508f8b0b8a509c70f8467265e0a1433a447386de143a12bc47301f508a61148ab304ad12361ff8f0688ff1714b9e83ef0916031c05e8d6e88fb0664189441b9f2211247bc42d783fa05da129c20b0596216c12942d18ca22c7c52e866e82d30cacade416588763c42036c6e71dad000600084aa80b7593c11094a08003523c2bf806d000233540e8979d01910006bca84df00da016c0008a6480db016c2bf900b02d2157406380bd02ca5e5425984b709720b4403641658afe05a42ae81cf090e01b202dc57f02d2157423e858302ca1514243855d0afe05a423e858302ca1514a4783730de61a2c385805b083634d466a862f05ae1c5cbca416589da059223ec55d1ae21a3c948446b8416309a230c7e52569117e36f968a844719441114445ab8a06a436e443982aa172220cc1230dd5103e2d3867487fb56dc336438d871a19b21fdc6af21690f6e2ad83f8864716c42d2838d0ce1036606c96990cde19d426f84a681b31714b4c86a32ed60f6c06c95b51f16179426c83ff0802003c32a866922c22ce42ae90190b720eec2359157227a20a46d98323024d036606c83da87ef5d4c7c543db9f16171431c82852e4d0f668b18f8a820b041446c43d3aed252421e3c20b040a2a521cec31b19290e4e5b78c37038e28ea1b2c1610abe400cb1788d50d2203546928c0711820e7489e92610ce10d761ba9152869b593c4a7430b888e349a168d15b0cb61a546ff42a1808a06920dcc1f302aa49120ccc5c502b2083c108978d091200c207bc2270005034ebad8b9a813315c45ad407981460a62025c19901a601e458880cd169602645f8804b14ea120c50983771f16308c0fe828501ed06660698079162203345a5804b14ea02645f8895f24f607f46d08bf7202e120c1648a1306ee06e2069c079162203345a5837d17ee0ed404b4079809629d41328097009629d41b7809917e243f403c82ed0d7e1a8494a85c5284e05648668cb7299d033606980788133025c1da820b009629d407e8bf7013218645f98bb50c7a28f427c8b1080f3012c53a8acb03320dcc1508bf32e9a01e45f8861904160b6406695a721750aaebb98f7a80f32b2c17182a117e61adcba6804b14ea257c2e282ab1b5a3e2c5ee978d03fa04a4588830b00f24d72155cacb05425d348f28bf31706187c03791c71b4d0a860cc804b09fe29d20ccc097055e06645f88acb05424a843c842a196962b2c0258a7517e64214588836f05c60aac954837917ee0d747b441998542066404b82af8d7a5b52155cbf32e9a2492150c0970bce1a4cb6a41b9a92203de066819901ee574c04b40f7812e1afc5f986d501ee06e45f841bb86f20d920dcc6750357119ca1340f7812e03f42df861901ee2ed431e958e83332b2ca6f974d067a000a066cbf3012e03341e783d306f20cec56586b72e9a0b8c18387910f0a560c9ae948302262c445098391133e2fdcb8582fc819b0334069d2e5012d0336565974d29be4fe45ee813302523f647e3824b1a75025e04b8bf117ea0d645da4097812e026c5fa804b14ea033430e8bf32302003c27c84ff074503365fa8f8b03fa026c6258aca812f025c5f8809b15962fd44af8f8b03fa312c30e8198812f025c0258a7501a609942d08bf3019a1bfc5f840d397ea026c56580fd16221b8c0698b4b12820dec51e8247294d034e588809b17ea03f42e48bf1065628f204dcbf501362d2c0698b110356190c0da865317ed06d61be8e5283572fd404d8b4b01a62c440d58bf7036a2fc404b8bf501362d2c0698b1103562fdc0da92e917e106d646c82551f1607f49ae8783296e4d1c5bc41ab81a62c4407c81ab17e24cb446c41ab81f2034cb068b10834f1e149c040d3809629d407c80fd165a2ea45fb83792a8e394c3218f7d012e2fc204dc1a717ea03e43ae8bf726d620c43c282d0809702745a580fd01362fc431f820700962fd40d585c88097026c5f8863f00962fdc36f809d169603f4972821d1595029600797268137034c04e8b4b04da029404e8b4b01a64b94565809b17e5029697286bd24f6029415740d380962fdc04e8b4b17ea034c07c936b10621e14b9681a782aa2c42069c26d01a605ceb608f0681a72fd456592eb17e5012e04e8b4b12be1d743298acb01a6368467a8bf32e9a2fd4354861d257e59ac1bc804a81a702745a5875d159609b44af8da117e645bcafa409d813a0b2c0b98bf501a62b2c4af80fd07ee2fdc97581999b422fca0b9c09d01ee034c56580fd0439034e04e80d31622344c5fb86df040a0b2c17680fd2bee1f3c91f83790f5609541ec836306e2))) (q (ReplayFast.packedGroup 6 0x49fc2159301085241c405e801b2642047403180a7258a1c82048c11d0222016496f80910f8e2e1c28680a7262e2414bb989030de2526c14e8628814f01bc2868d2e8123498c08880a7263a047496f8c8107920244a6f8dbe8123498c08e8111014e4c7464083c901ce016496f819503e615ec0488c652936036425740e7a4c64c7408e92df22da039c990801904660652053d263023a044496f81d1262e11bc18e83df19020f24053872b0ee111be98b811d2ce6320c11980e51b7d074608e811125be0744b39823324c65d9c191cc81079236fa0e8d263023a044496f81d1064624142de831d032a0f240f9857b0122297a0e8c11d00b24b7cbb994df063a07447808ab68647498c08e811125be0c8c18e819507be07cca90857b06d6297a191c55d0de20474088805925be420403d930512060aac2dd80bb0032006c1e79401046a264c1c892af03a23c041b5828f14810446a34811083a31c843e3822702523f547e78fcd1c76401c7e9411183a20c8c2ae96cd0b6a168ca00811124d2006c7a7846e8b6b13641c64323a4c607442da83c9064516d60e890a12d9a168c8e641d183a24d7a269c23d146111c668f823d1a39074606c847103a21364b744471a4c60f24b6692df0d421c54238801b0e2649ac2034471ad9a11c421684d30b691c5611a80c7122919f67c9901f026a428a314c20518ca3d4412282391a5e49bc79f44d18a120332257c205041629da238c4c11069114e08e9317270e06921a0c12909a2352a12dc149009503ee094812520ea5404830877f026a02e610a8eeb1e5e04a483a40a992aa56fa02cd3bd01724b7c93180a901f601640fe825b044e0464a8c813129be20b41a08c810e2a0f24391434181724b7c05480fb00b207f412d82270232546409894df105a347c68c8f3e84b718a45608ad50c7a0d0208cc67d042902e607d8059042a19f493180a901f601644168a21022a4b7ca8c813129be32041e488a280b303ec08c825b01524b7c0998453022602e45108ad717863054a40855b04161e2c3ab8d9f1afa2a0c3bf809500b2060a05cc453022603ec96f80b915822b5431e820b068318644be40b988a64004113926325be02a42298341046604cc2578471017112be02c84af1b4604f469d44af80d60914257905d07921342257c13f028e3e941e48fc688a74b7c93180a9023203ec0998453077e1c5c1e283c9095e287c5e08115000e025414e8a80895f082c30c872d13a2280c113863d0e4a12bc882472d8c32082c08a8f328e2f288456b8bc3182a045410580071dba3c9404a8303150615ec78e4453a5be02a407d813308a6288460a811504161c5a392c6192a39114e96f80a9023203ec0998c8100d6114c3148115044e287ca8f8d9f1391114e38b8453041615ec56a82271e0a3cfc09e8ede81f71b5434985e725be03ec654813125fe537c12d86d50d2602a46be83250bca057c1fb93a31f5e04746df40fb84b604641b982d90cea5214bdc829909aa0b0407d411981524b7c08c82330e4a08d208cc0a902324ddcab2419599020f240ca4119815204646d880512b3a19d208cd263262e096c05492df023211c61e48406823304648ce802d0262320208cc11908e11cae3258233046a15ec392c0191cc907d691381f50f9a4132391c1450c251c8608a89ce8e2f3c0c797813d1db9096e0ce8be10c3e02a496f806f04b618a411387172ece01ec7428133263a02ec0748235227e050c09c8fa48e2f044c96f8715046600ac0988fa68e2b368c09c81331a7518a608a89d084b7067412d97671d0a4c743dc425b833a01bc5f080a924c64b7c08e8d2f158e1adc113849304b6347c6b4922703ea5bc482683811619144e0e18512815302a49de8be0895f04fc0a28edc832b065482e4453841618a2212cca9152d0f963898cb1233902a61f28d7d01525ee4a4284a683274c5c9bd829c81530f9436a86bb1afa21fc2b0855f24fa4b7c34980a902664dec3bf85e703262f7c30c820b220d064e5d386190416441479981391f8902a61f285ed08a60b742128193268602a2212c5ed08a6498c1de83c90daa4b7cad386930d2e0dd421285e703b61c549a7888d095d1c5602c820b17bd12be98a8f8088a74b7cad38407084b09bc10a43e5895e0f94257801b260a17b40ce907108a50f960ce801b260a109420183e50b4a4bfc2f344af8e2a498c2f6819d085221fc2b08c5b06ea4b7c4819767008a0aac257807b22ee4c14bb980ed077e1f3400c913f033e089c99e8e7714891c562f6819d0e2a454483e8fb48e2b17b40ce842908061092387d263077e0ef482e9519152e4c4464046fb853a01246ca46e78c8618d21aec3cb0f9a08d4a90835c8dbb546454b46db92b628fa36cc38114990f2e3e69521079519f698b80490c01125e96f93bd05b2367c24b931720b90d2ea6f842905b20d2c6a58e0909ee37c232dcc19163a0df45aa4629840a2a022d7c6c306de0e6cb1695991c561c2200fc5af003d06563258d370c5204e40ca464b916637ac122823f1e3918a669b94f685770aec78c460d9b82408a05cc0b91f49181617196ad06fe445c11c82fc84b70b8c12d94808bc716fc38345cf8cfa16c607c86cc82d34aec0b445ab8b7e4a24105861929110c8e2d783228b4b036424ed2e50939168631e855711d1163608a8a008b07) (q (ReplayFast.packedGroup 6 0xa8c15a81f9046220840408087018e395c0b58e451d9a0e94758832509860d9475f4325810e0204766831f1da107e611882a306060ad43508081064a031cb2e84bf09760e941ac835f02d64f7c85886310d3e1afc35e833712d2489c1a581f8864b08c41518303056a1a841928dc306b20e3435d8c8f1aee3dfa1c6c081010a38e474580850102370c0b58e3d1d2a496c746836589ee0b121acc2b504620a8c1bb95c906b24e4c14c435981020ad40428e990462572474a82a306060c7c745432584620a8c18182b5010218bcae483250d7e1af41d1896916ce489c1af81f902d60d621afc2312b920a8c18182b50106020472d8e5d063e3942192c62f06490d661a58336864b0a8c18186a109163dfc01692f506490d2e1628081063e3b1c27b8e48866f02047598eaf1c8213dc4bf898b0ad625e2192c2312b920a8c18182b50106020472d8e5d063e394470d8e4e863f1bdc16289ad0ace266a118c30305460ad4b4f927d0d42395c97a93df0a7e00ac34f85850102021c06384c50982172c118896885470c0c15a86a1064a0c7c35d965d1efe0994151835f1b850c7e1928303056a1a840408085063e0cdc1328dc31d2a35dc1a58f7f21561afcb6e434b856a020404284b3297e3a4472f859500950cde15a8303064a0a8e2fa950d1e6e18ac151431f810602040429095063d0c9615a8081010e02141328e8e84630cdc1188e80863f099472642c5922e262c1be88f0856b0b1415a80fd04b3020c042893f04b223aa15ac963056a0c9437f42c5856a0ddc1b2881a856b0ad41bb97cf058a25d402589590106021c82a856b0fde215c4889543213e0bb445c42c592ea0ddcbe7953701fa012c162831f128e210431e899118460c961458f8a863f020c04390550fe21e7418f905b11b50c7e041808720aa1fc43ce8085221a23aa18ec57112fd0b160418085268e0b1448c899b221a23ca162d3470fd2020c043808520aa14c48298906856b06448bd4091945a02420fcce831daa17e476141818a324d7c26c8c61071904c62ed896881235c041b88083010a223ca6e88ea807f02444b7803f12de020c0408871022a42cc47582b511720c7449f4091809602444b78959010e254c9728461117102460c0809112dd02ae2af88708123012c04882b50d42020445c84211fd621c2048c6a11fd6024497282d11afa25a4ad3811d010e020409880ab000e3a041138720815749dc05593ad05b2101a098cb6700da4cec18f862f2f7101b64b48081010a01b41628e791cfe18bc2f78e8681231a847f5849d25ca02444ce86d7026225a44c2869311ee08d40fc848712d2020c040808500da0b147258e7919a618bc32e866c81234b943508feb006a020c04080850da62aa4ad38969130a4cec0fc806d058a392c73c8543012101b64b481f90102021474b862f00d90b1604085f10be63b1c3178e8c83f3021c04093e31d0102460fc82d51e560242098c771125e04c40554181809625bc35d8083010e060413688cd058a0d2c192811d06b20ad4b2195b90e4214d42998efe86b30214456811506760e549228f46864b060446682c501060c921a5c2c50683020421042c58652217c15a839110ba21dc35c8129058a1e544b44329a0b60b943cd92bb2c7506063508feb030221c2192cfa3096906062ac8083010204540c08755257601fca4088b9079a223a191c94b063b156ca9c43038abe45ea10cc1c9229507463118359157e5e0436892a11061065e61c8368832b25ac07e863f032a304cb2341958dbe03f431f826b1cce48e46794131a6160f4208cce1100050446073821881f70b646f0922081cf00bc2e982630185010e16c8042818718d471f86388173593c78540b58b7e186438340a7817602dc16e832728c90246160867080c72b6470b8c1c80b30d0c01ad3bd006a0164481931d0ce9016696f8035014e0244a348d7d24d20064119801b00b2018c26893170232367c099877f01721a841928463016a1864a508feb0b0e2e9c90840b5a4c64b7c01a9269003208cc02c806309a24c5c05381191b3e04cc3bf80b928d21a843e38feb0b0e0f5433e83c91a7d029e05380348123016403184d125be04cc04881292041029e8a891c71afa4dea048c0350232016403184d1006a4c5c96f8d9f20ea441201ac0350daa454434983f70bca0244b3985a50425024696f926300b2018c01a946922a21b5434985e507fe35f419280910266569c073892b023a109487e819705b2259c85287110482092c2494091826613542f2925707ee569c04882d927463ea2048c58b016a13c427a860c806b4b7c01a894302625c24053802f0121029e01a89432e124b7c098840b0032024611980e6806b018c02c92df022204cc0538c5b1e5608d40ca80912a320854a368a9705b232043878613006a33146ed92c70652352c6d1834b06062af2048d2df24c6016403181110266029c8388f2b046a316c24b80c307920b7407d8090832b498cac287130329029e96f926302221b5434983e5233a11d41f380a7080e19ac3194111a5be04cc23c806300b24b7c62d8451095a2e1410a820b022243c430c89cc8223316c07e8b8504163f048788d8d02522df409b86da81f741d462485090681039e1919262814f1a849de8714812303ec7e04063807e4b7c09993bd0222016496f8091188a) (ReplayFast.packedGroup 6 0x1ddc04080851b56222a03fc0c30f321e143bb807f12c63e2c0fe80d3111e56f482d88b9033223aa069c081010a23fa061c82f246620cc3cc8777007e001c04080850c7a030c11081d11172034c914957d0dea23ac32180912a66223a048c03f0756099479b80cb0121030e31e8833000e03e4061897501a64e6c07e8259165a223a061c00701f218f441d87b30f3200fc0418081010a443447580c32a8e156c43880cb1f5a223c0898da4818718f441980c281a725d400080c3927a2562056c07f1b41021e00384a9010d02ae00386ad0d5622fa043c0071db62aa44b4403f800e244401f80211db625a427f90290ca2172c10a81b90cc2179201fc911007e20c4003806d02aa17244b1406d8f32416c475403f807e0cbc036847d10621a8ca16854f1f1607f43f587850106021cade88c32afe14c2036c5c504de1a8ca16808301020214056972707de01b4061853b1c9901b6b938f8b04d232a44ab942680a30364984403f91d608c44184007807e0144055800712de020403688991b96071c3aa875725761d143d884212cee220c35f91e9250901b6028800701b2227c05580830102070408a817b0eaa4aecb0e4051840a0b2c0558081010a09f40e0877b0f5e4e3a003c06d000e0144438855512b10146041808700a21d443f4816b01a50146028803f807e2442028c00701060204028887082d714c4272895281a701b44ac409190261cea036c03f122202ac069896f00da05ac04886a1007e020c0438dcb038e1d543ab92bb0f6256f41db83b103fa0b241bc8c8f11d60dbc801829d0a6a14cc9f6903081a701b4000816b0156020c040832280db05ac055806d0682034c4d6416b80da05ac4ba40d3812201b4483836f01a625ba0b5c09111d625bc350836f200622e4084d62f0a6a5662055c00710e102460038871022a42ca036c03f1222024436f896f0106021403685591b961d443ac9233268e44340558e21021205ac47c4109812201b423e810882d71b7c350900309f225a435781310d360bb47cd86430dd655f431e88ca8263099409840ab8d422394132900309f225a435780ab0d3604c684f8f690a760de4a49863681573e6c0ac86430a6e55f4af988b480db01b44b786a10156400a036c0070122217c03688770f3a3c3a084c083010a372c3a88759268e201488687ed11e1024601f891112de02441b7804b01a715749f840918dbe25bc003809110be012c2ae807f01b2060447c88df044623946aa89688123020c042837d221a1e6c401896f000e01fc241887901b215740c0887b044621a4098886c80db001c01f8083010a217c886886280a307040bf400792de00fc04883b5000e24440b58051135a2264464837f01a501460b589110546001c02888b900da25d2028c89711860144069c2e31aa501b61bf8083010e41549b3979080a3230c1bf899a800f0a8c0c786a10d7e0bb40288109000e52b40c2400780a2063c0c4836100da24440b58371010e02040c880071d62034c734818727e1034e0438081075a3a7c06980eb028234420c8c18f03120dc40c8418980da063c1768083010e22340c48eff1cae411c18b93171f3e04dc6af418982121a840c782ed0d7e52b41518051030b18c427795f2821301b40c7805104ce0bb435f82a302d61a840ae807f0106021c0848f7f01923bfc72b80e101c6357c0a090308213057400b80bd297e06b2036c16b031e0144134806d104a099c1b881091cae06349f841098106021c0c49399262e41146af8245206d01b60c7805105da1afc15186a1295a18c4af9810309dd01460c782ed0d7e0a8c0b583710d420da41b18051062a061408491411efe496ca5e806c830b063c1b882ed06c605ac1518051062e0da404080850322001c71e81851bf604dc68341858102001c04281351cbd0146176837106d2404435f86a1010e020404291651d1252b46d7818522d20ad485f82bf00a21d3c2f581f913410afe04290bf01023a248c381f9040a226215ac08501023a24027918703f226b418e898c854731f40c7c2a3031e05ac0418085056a0afc886837d0f321eac1d7973f0596072444c42bf81060214a6e88a8856b05ac0258885010202140e482cb040a3ddc9c742a382d6221c19488da84631e6482d41f99a9a459a0c8c19127e1063e77b86bb1dd2063c0b581f904621c140428083208618d404180850b96174c4b48b67207e17e4a9290388463597435d86a10c5e4b1c29e8fb083f3063c35d816b0d4207e431795c9258e193c7d841f9831e08c418686bb0d4202040428c8f2b925ebc1d090b11d120c3ca51418f82d61a840fc818f05e205ac0418087010a410415f865303f508c6350818f831e5cca0fcc6bb0d42021c04080851d1e395c0fc8c8f258e14fc316893a83f31aec0408087010a3a3c72b86a11f620afc3278653212d05ae35080870102021415a8303054608c40fc8e8f1cae05ac64795c925ea35dc087870082d70c9415a81f90102021c0428e8f054605ac7589313171905ae04381f901020ad40b58ed106060a8c118831f1d9905ae15a8081010e07e41518e571c723ac4192830302d639141188ecd058a13dc2798ebf1d96321475c834b066e3c1c5d3434b9cae0204043837728864fc4232818d219e344219bc081010e021474786071d023b3c2ec8e752882090474f43258606))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c12d804b01fa244cae982ef09224b3439887ce82b33e2c0fe85c516a61b7c12d80fd003e2d3c18082e3044e56f417e878d06f2265c375800f02b21cc20f3c01f169e186400f8b4f0b7e096c07e81e7155a07445a883b516a61b7cac7863f14ae56f43c48783102e1e3c35b92cb0bfa0de463a899683cf096c07e801f169e079c52b863f2a4e2044406878d2e5a103457a8d1316a5079e00f8b4f03ce2d4430c86a10b7e096c0258b3f0c7a1774403881124661e349ae8af505da344c5d4900316a60de43578efd02622d220f3c01f169e16fc354861503ce2cfa12dc0d9169a082c1438b5105462ab412b8831101203645a6801f169e18542df825b0bb90a8e1438b5101b22d3400f86b5169d0a1e06c8b4d041611145a380d9169a007c5a78619166a381c037841121f62bcc6fa427d969a295c31f801f26b62d3a00fc01f1b9e09fc5a8801f01b22d34489827d14ae0a1c5a98df309f22bd2143c795280e1c0c1cf8f9684fb09fc5a8801f01b22d3459a86211226487c6d08b52803f244c6d0804b04fe2d4413e84f914ae06545a6927b03fa007c00594f3155909fe2e591810ca24ef4ab09099195509f657a8b5301fa2d446f98b4d24f607f41e98731147909c60258271169a2cd45a38459167d09cebb990f684e30364b58425b8c7a2cfa108c80f17fd083e0c580c9196619bc15c870883330ff4337418b8cbe4354a1541738d561402026c01f009a2304127404d809a055400f824f073600741b88399230219446e78327090e19cc2c592c10025013600f825710761ecc418878501f21fd410a817706e23ff400e923106f20134b768a571f5a062c08981bf05fe0f1c42785650025013610a817724620de412b883b0f6620c407c885b009a59a45a1404d8c823fd413f8b4c803f095c41887851f1607f417c801f0d8a0b842e186a31e0e0fdca2a401f82e603e4362857d0b8612347c5820f0422096c12b88310f0a07f49ae804d0d461b24b4c81991fce36b46f19271267e2bd492e88c70a0a007c28f425b87564e5c026425984ae20c407c87cf2a8e3dd2108c2111f15040e1c587a30205095e12b825901b203e42d886ab26d63064974863d1789095e12b82598b621aa435582591e1a36845f0425981f21b449b58c1284af3c3414384df1eb5093e10a8176846312b466297b8845b1a8c8684007800e362a111c00726b107e6003931a838b001ca5741ad800e1cda09bc0070e65042e00393a08207001c9b04011800e004207fc0070ebd01960038780809b170c2f286c50dae1b14026927b0846024c03292990b865bf411683ff080230fc9e9850f083e042c35183330206387c3348b3b0846100433182772746099428f94f1003e0e92032c6c524f6108c1ff804d0126100461f93d30b861a8c22e8b3b12921944032404d81fe3e2c2e196fd1c22374c116850f0d461b14b4c942707ee123402689490216040c7fc81371ec503fe07f85c30d461b14303969905de503207fc5c31f161b14305929900ca384407f81ad23b61174a1341ad8d46140c23c969920f610041778e1f24b503fe22d942681ab082c06a805d01f24e6c07f84a9275220c4a8a83df14be2c04925815518a503fe2ea8b8a81ab06b407c80ff01aa4e6c52f41b982364ea452540d5a0260354346977303d632f4657823f18bd03fe0d681fd01f20f7c2ea81cd2ab203fa0d6c5d520524604328821504c20a143388d751af502b605689bc813302645b5410981b20dbc87e81090b5d065e262858a832318642fd418f8c7e1ca20c4c96b17dd061eb3d825680a301440c2c65302090606366883102ff1e149ae8b0e82f71294421416b9592284412d8bda81a71e140b540c3844e187c950820b049d02e64c7827104e6431a056cc4500f603a407691d7008a3ab48e591772ece3d8c8e0908f0009016eb2780f900b502ae6d38df50bf2384a048cc2f044e2b8a043d6cf25ca0244587808717b502465ed92e516925b3c02581c90096142407e8d1317de1ac4aad8ce5103e0af49bc40879692012c07e86bf05ca0724284825d17de21d43c2938105f20cac5f440858b8a23dc23b408386e205846c485c507ee1d840cb4081823a075c51780b880db1b7c3cf403f8ade1914aa54007800e01b4418803f0b621aac2548083131500fe0368831000e020c04286ad245a1b34311803f136a0364609403f800e00fc0368831010a1ab43668627245a3b6c4b485cb0102214c3d5957d038a190c7cd88891b9e39aa042c083000e01b44188edb12d2235c0438dcf117e212c4644083800e01b44188edb015a25a2040c06d10621eac3c88007007e02040418907115a0b8c76d93651c8e25a2041c06d10621e44003803f010a020c35697bd0f2e0904366408391ae416c04280831c0207f43ce86e3000e3e2c46588b503a23884000871e810323ac0418085007e001c3538c8d0c8601b43d595a9271901fe06c804a80db020403f800700da024459684a902f616c2048c0c303fa0204036900f000e05dc06580ab103600fc16480910c8622e4058897481871e1406195bd1171030e03f8785000e48ac2d840818eee06040bf80d3018602047c54181840a223a0bfc07f0f0a001cade82f90b9e220a0bdc6ab131505ae18981fd05f20b8423e873c80ff01fc49f408183fa1ddc01f8081010a0b2c13e40c3929a) (ReplayFast.packedGroup 6 0xcc07e8a5f0f6e18f49768b7702362c045d484f901960de45bd8efd16e9046e6f98b88821b03545c240d384ae20c407c885b1709033e5c48033021a03e412b8831107620cc3c287b301a609b40f780d9090a5cb44b283f9019e2ddc57f832f1fca2cca069c1ef090a03645c4810d04ae20c43c280f901a6298c53489c30ab23e2c0fe81b9065e294c7db819c81a707bc24280d91712043412b88310f0a171402c85e703fa4d740ce80d302362bc2069c10d1712095c06988308237046c02589d7160a15b42ac82a8821b2e240f780d9090a2adc1158f8b03fa04341d582e302d256f43d687830f1a04943c7883b030e1d6c9b2410d97123e2c0fe822b03de2adc3568169189621540868059030e2cf43ad949302090436554810c84572e242428ab701b200cc7c581fd12ca05a462583f915522e8a114cb851d4a0744bbd8220844730b44378610842300d435082d906e616b2107c08b17bd06ae16b935c82a70bcc837405180a2036402880010d761b0c360815317fe5cd456881e717f5054e02880010d861a94345820f0d9e20c4419878502a62b345f48bb72b7a06ac49e41538d861a9410786cf10620144360868b0442054c2b0924b039a27e4310885b130229e2107c6c300a21a2c10782210ac2492c0a996ed121e0732107c153254506ae0fe89f900ba492c0bb415384be014602881ab032e1a9436788310f0a1b0c00581d102a62b34ade81fd17be1fac025869302ee194c458863304aa11ec47184c9162623545f4420182ee438c4ea41ef8ca60f0c7be8184835706ac0c281ab113a0f0a0d5c6bb17f606ac35d86c117fe16ac31e8bba83cf0f0437285aa83571aec3618ad080a31b0c349805103a222c46a385e70bca06141e1956d093d014635d86c300962b443608bff03ee03dc19f805126122fec58b86190dc6168425b40b9931e02e48ae8e9a832f237402c83c311b9062e95686d082bf4aac2cd4159aa3200820a9c3c3113a0612092ca3f138629a4afd8a62821b18743138a668117054c35f86d5024a022c1e1810d01b2249cb3e81ab1269054e04583c3021a0364493967d02a619b44c180a482a7057c0cb81ab006904360458153031604347c58f9912b904360a9810d03160b740608fee821b054c0c580d9021a0ef4b4440ab8faa02aa0a9c1970316022c0a98d83241626ac783927b0802084a0a9c1970116054c4d58f070b8605620a9c1970d7e022c0f7818b01b22abc1e182c90d463e2c9fa8ca9275e0ce41bc82b928124c4c0cc86430b8a509c6eb9709180e054c0f383fb0015079e4f88e3329cd054e005832102a5065e0c5808b07865b74052418b831600d4b8d418f8746003cb9e418b8cea06ac0afc08b2eed049604581ef0d46509c2e69454821b0294045c5c511ea016435185e70bca0fdc0c381250de20a340af818b0116063c1158de3021a151470f86bb0cf2003a0c7c675031e179a0c5c15f0bce049414685e50cea1bc40c383f711ea062c0c7d2511f39062e9a08e0282bf15e42f38125051a19d42f280592e3904962f383f70bca23d402c80d9024a062c0c786bf0daa08b40af81d70a3a065c0128093275e14120cbc6a305de387a0c7c18700b2179c40783a3001e063c02c85e5030e04940c581972daa119cb8c419787ee179c06c86a307c63b64953840505ee1aec798818f87ae19d20c5c12501b2158c9f84125aa1a179c06c80592caa1794092833d24c65a2423386752882308a092c0d90249061eb4c810882e7062cb1a820e82b3110435e93bd190a183a042c6af2ad609543734059a90a021402c92e502e60dcc06c86a3090a158c379405980b216940ac4059895a0cd4a13846700b105ce1b994852592061c9028477066a4b241b9818701b20efc0b9833b062e0aac08e8f08830f4b240218699290a03640c38dbb001e12b4bdc84ed05823e840cb854c830f4b244b380d9251e3efc25641738b4a0d0a0acc3430669054e3e3811d29cd04ae0fe8be102562ad4552935d0f061e34919883b01b22b94424884b04222bb2095c1fd17c204ac57e935d0f061e34919883b01b22d8c70c884b04222db2095cbe103fa56f43c1878524664d1c3d5812b24520dec12a83b101b2171437f86351846190cabe8a38825707f4ade8783246604ac5ff80d90096585c4078b2e825756f43c6883b109601fa092d5d305de1afc24841098b8a5e3413282771b5a3b62032c0fd002100de6148686803f0dc427d4011841a063a005c00b0022203c0088aad03ce2d3400f8b4f067e479407b401183ce2d34005825b003e2d3c48983c3030e09c40058b5103ce2d3412b88310f0a04241ec8af480172d4c12d804b00222d240ac8b51001609f42e28a57003e2d3c76d883106ae1e14b43401182b22d440058a57003e2d3c0088af502563b6a008c15916a2002c13e85c514ae2d4c36f891301062cfc7c589e703fa0fc4114400b84b6012c5a9828702b22d445a9801f169e1874a8d83792a96190c79b8af50706265c12d8edb106e1d9c323804b007e09b435780fd121a2d1c00582a92cea03741118065024a48ec20a824d04a207f401b8f8b02762d340a9820109d20042092cb511db620bc3f18837102e18740b98683024a087cb72415982b22d340f3c20b03cd05660ac825b16a6012c143c56d168d05660ac8aad168e1afc36a850316a6)) (q (ReplayFast.packedGroup 6 0xa0203bc2b10602016c33b805f81260c041108c3b042e194c468405b80ee017c05882c90cde0c04110837f00ee017c067805b2bf602c416486c90ca2199494b8c2e80b70dfc35687a92d1a016a058c6ad2dae02c4321805b86020dfc06782210d92045c33295b500b5045e1808aa90f5a20cc9168301044256d46a340cf844228cc5548dcf1e9228aa02fc07706fe1ab4366883d2a3620bc41d878f0f660ebc15384b106fe23b40d880db0c921e9c3fb81ad038a017c182407786fe0c0403b81170592033c4d44117860201dc1bf86ad0e32033e2f686c90cca56d4321861b00660dfc3569069216901de30e8076811b0b8c1bf86ad12ee0bf4b3585930e3a588203bc2210d5a1b34418883b0f0a1ecc03b95fb040101de35686cd10761ecc51581c111d9016e61788e11829009eb358a9f0f22190c2504025a7d6403200ac1b9004a1a8c3778015009208543b781ed0e19005602d8025002a047c04680cf0226009c03b86a12c9e0fb401286a1262e5c441a340cf804e009400a86a30dde1a8464d831b262e0a72046c0250dda1bbc22980150dde023414e80270d461a84067405b80b6009c01280150dda1a8c37786a12ee60114150829d2c9e0474067405ba1020092013c077004a009c07480150d461bbc35081930fea0d1a013c96b0c86016c2b280270232552c08b8e32823301dc35080f90685009e01380250dda1bbcbb982a102ed009e08c8077022e047463986a3004e045c08e86ed0dde0d4208cc02508da048a02dc05b022f009437686ef02d1023698b802480b702340128119023a048c2368463024a016c67d8cf719ce13c408b405b8d461a8402d412592d61a8c3508c73007a5f0c6094119811a00cc28b81191bda33bc2c8804a8233009407684b909c1023601286ed0b720fcc2db4077804a005403b808d0232047e23686748233333400a8cb5004a33240ce824102323252046cccd00ee1a84019808d198610fc08f408d80ee1a84019808d1982112c08fc51b1991023601286a322e101de35186a1024613640198ccd080633043288aaa804b005433a802500ee0054376868b0d1e137426c81731fb501de0a3807718ba009400a840f1bd901de091896b004a023403b84c11b79023601980250aca1a8c3508403011a338c08f8449086e3bbc67085a701fa062c198411f80661a8c2018ce3004a1a840d285a70a3500961148025039a01de35184030066049408f402582461a84638812300ee075426c81cd08ea0054012819d1926092c65041d5839a005411541b9802a19ba0a3c1b9024501de0e68077028e33dc09f8c7e828f048c0e68077028e136400a86a30d42075463c8cb909e600f45f180f903a1075612581cc828f005465d824b19f501de0e68147002a048c33784d909ba073437686ef00ee324465e81d5249a40bc11f8cae80ef073400a81230cde1374049824b205e01dc6524147802a051c115ccb9049633da114c1230d4231c20e6c1230d4206e46388c5c83731a841f684d918c5069666b8cd9087a3152091c0150ce901de00a82430482313a013c29f2375009602b86a3188100560138025002a1a8c3509240804f00540918cfe804b048c00a80330d461a84013866518be03ac48f807719be006c2148ce7004a10cc1f98cf68247005435184030245049622b844d19bd048e00a80330d42318c290811f99b6113c67b408d811a357462b408d886a110c62a4027802a1a3416695de804b00cc3518cf10862345200ac1230112009400a808d004e409cbb7812507923b8494f93af023e31ac621813b18d1049600a808d004e0224813976f0d4651b40108124833b1a8c3508c470416351c60b4169a62e0692091c16905ba03bc07586a1068e32246848141024604bc69841698d1a5dac6ec415d817a3fba091c12318f5049635186a1042a0e72091c40918a1033e18d8c6c80db081c0364033819e00ca08dcb290f15035680b95ab2ad500ce0198b86819f09fc0674033819e022c5c2861901aa00cc75388e8821b1bac3c687cf0f2252041bf90c3026a104a06ac0d50dd2033c086808b170a048c08d8eed041620443c682ff1cc2151c067411b819e022c5c282e50dd2046a091c0cf01162e143748f711495046e10595071dd9043606a854f019e1a848018a5e81ab033c0458b852a4e20443c682070a9e5cb417f80d5021a2bc49f883751cc1043630c810c81ab033c0458b852a4e20443c6820705fe1df43d986190a9e56e49f8837101aa2794086c2530282358206ac54f019e56e42ad82831665034e05080a317520bb48d1909f219a05742fb40cf819e2e140e68b8901a61724772822104521a442398b7101aa297c0198ab71702154c73340d586e24682069c0cf170a2e2401982571066043408d87b70c7a27cc0678b8901a6035412b88330066046c3db8b850c7a20ec0928b3302462bfa092cb89019e2e1406980d504ae20cc019811b0f6e18f4353865917520de43018b3282372e24bcc8b8481ab043406781cd1bde033c5c48033170a095c419811b0f6d034e5c480cf04ae20cc5c2803301aa03f43db80d3023718f497640d39712033c5c280d504ae20cc01987b70c7a2ddc5c480d3033a26642b683791d520aa2069cb89019e07345c280d30872095c418878501f2082c0dc410d9712033c08680d304ae20bc9198833170a) (q (ReplayFast.packedGroup 6 0x2d6c56e837f2ef6036a013c01500be2fb408f800d00ea0184809802716b62b7460f837f01a9009e0138061023e003403a950d0b8a308cab6833f07a62a841a28b250005009e03080270119036e60f80d593323012046c05f17da047c0068b5b15620f4c88e8b5c80c3017cbb08a86804f0df45f686a700ea009c9d495750e3207f425e4027823e003437a83490746009c030861d17d9018600a805f17da047c00680751512309456f90130956308419f808d04824952013c37d05ca017c5f6800d20520954b8692cf0f3207f43d58f8b271a2b7411c802680bf00545f6800d00ea0744809977b02d20054030800d17da175408f807503a2404c02f86a7273608349ad862101aa00cc6e78b5c80c300545f6811f001a01d40e885612ef62a8457c95cd2b7e140c04a400d97da095c41d87b3105e48cc41b881710621e6407c83010d4e047c03a816d01fe052c09b8a59112a293c737938d036a540c0d882a701b612c4030810b18161d2400681e902ae5de209bcbed04ae03fc0a5976104d604da0a5c01500ea03fc5f6825710621b7cbbd80fd2ec2017c3e7413790621e140c08a8681ff047c00580ff02962c3c073807506ee2fb407c86a704ca07845d440ff97da095c41d87b3105e48cc41b881710621e643c280f906021a9c03a816d01fe39bc9c681b52a06036c0d882c9054e12c4030825522c6254207fc11f001501861be970d06a61a1417582e902ae1d3499187f701fe04dc32480610bfd052e5f68257106201d47c581fd2a1a05fa0a3d36b10761ecc417923310621e64bbe95751cde540c9c681b5036e0ab406d84b11815047e5f6811f0872172407c819717de00840fe93a9161d047e5f48f8b00b25d2208bc0152ef502561bf87830f0a48cc3d5914d2a85004600885bf1ac205e43264075823e01d411080f9012a05dc0ec8a04812b01d4110825710621e1408a82d705fd01d603a8033012a051c08b8444828f02540a380d9184d051e5e58f730312045c5af8a29022a07043e98b271ae62b8436f8e210c7a1d6420e814702fa0de42918a8a828f3dccaf08bca82470054801407580ea2fb400a8a111bca0254240851712d62fbc82797a12b1a20c40fe805d023e188442d8b0f200629ca08fc09501b22fa203ac123023e01d40918a1d0a1a045c04a842f028e182451384110c2e01bc10582731be9051e03a93bc824701d404593bd17d22fac1da8fed1aaa2eca03ac11700ea28440e0800a80eb01bc00a8117023a105c03a86d30a0610bc0a787430f0a0bec17081231a363d041c387d70445048e2179081263a311478d81651e2901d62178f0b1e820e1c0918d2324ce01d44d38e36824710bc0359447281e247204aca07012a022c0a58a2502d6082c51181230392051c5f786df082e1f4c4d182ff13be18fc3c289cb0f56160a0a5c04b012a04940a58033022a082cb51851282970254043816a828f0ed404a4123822e025413f8b5d01162d6c1da8bef0dbe2d6430c85a11681025604a8117001502560258bed024602540a5896b17de051c12b882f246605bc512819513962ea48d78a1c82df095c41d87b3107220042ac81c725aa0de45d490d9180a065453f414b828e095c41d87b3107220044ef8b21038e2c6c28389732a9a2fba04ac123161e03f450881ef17de1b7c2e28095030e564c9bc8864812b045c12c809526f1048e172814b03fa4d743c287ab02464d743c287ab0f1a20ec3c192330692095c0a3818517de2144b9f85932a05052e0bb814b26ba1e143d582e5024728a40e38e270f0e2fbc1bc837b02463ba20a5c17708d628a40a581ef17dd052e0e3825d1811048e3618ae0822f052c0b7811702462fb412b88331446065c5f786df02f62a141ed8bc682df05ec0918bed022e065c5f780d902aa05bc12b88310f0a09ac0c0d72d164505ee08b81810316048c5f6817701b205ea0c0c12317da05dc0fe819717de1a9c08b80f90301062e0a58a2302462fb402c8c1f032e2fbc08a97c282e70de43218d5a8297052c08b812317da095c418819717de1b7c0b9856d00b2301445e8bbe82e7052c08b812317da095c41c8801032e2fbc07c85e92a960de432189671e7a06fc26385150b39052e08b812317da05540a5969908fe05da0a5c12317da065c5f7814b02df2a1c0b4cdf3149d052e2c7811702462fb412b8839100220c43cc819717de03e41358b7f16462894602825905ca4e0c9d485072a9a05bc13a835482474b9408bc11717da048c0a3c22115ba0ac40ef90588247048c08b80d92c222b8402c8a8b0cfe0f0c5e4821c8247005406c805902ee158ca16889108fd045e5ed8035022e00cc2818a1115923794094948302461e2a092c08b17d1048e38d814a823f022c512411982663fda08bc0350a3205aa067c0150de502c61c082e70f361e74419879310b2413c0d98c04812b0dbc5d48265059e0e64016919880ef03e45a28a0d09462f4202fca550d1218fc536405b92d60c04110817700be07f402d95bd25762d0c4f58b6b18961b7c1ed8a5b09f23fa202fc301044205dc0fe805b2b7a1e0c57d805f12d62daa02fc2e7070221444ca8b5480b725ac02f805b02ee07f42f689011895017e02d82b100be05dc03b90290ca20a14337407782ee07f4180822100b601dc51a8bd70562017c54a8a6f012a57c43bc4095812a) (ReplayFast.packedGroup 6 0x7f424d81030016026c45e825710621e1441d80f912d62ef49ae82f916120b845d4826506f20eccaab8a0101960032011c17512d6040c0bb81dd04ae20c43c28833001a008c0be817f27022c2a0bfc2571066008c90b417d820602340bb4175820605dc0b5c37702d50396010810306e6095c41887850baa07f40ba863d02fa05bc072417d84ae20c43c281fd01f205d424d86c9117a026a0bac43902bf4d74584414d82f60032081c5d513f24ba206fc515203651dcb3b81c90432037c152815f029a06f42b4810282e30c0454d91bc82cf3e2cb4c818f0107020cbb04125801a1b846c740e592d60964bcc8c0e81b71d4c50a8bfd03061b7c13d40938a3200d2014c16d005101ce1ba80ce80533d340b54001a8d214640198093031200041498029000251a406d8519046e01cc017801b07d226bc35d8213080e38c409292c6805300040c480db012651a428c803305260394014807281cb0aec06d858101920394000818928d216a40498519006608dc149877300e600bc016801b2b0a059c0cf817d042658a2000c0db0b0251a428c817500020aec4774001a8d21464022818901b616a42c08093006608dc0009773030a05fc9829177002e006c0b3848b033e05c4632828f13890616a348519188905fe0c5817f088e10c476290fb04f2467a0bfc17f030a10ec75e827921e5062e0c58195086a464c87782791d7506568d390ff04f23b4a0c5cec1233609e487a417d842a04740be94a12672189487f8d91089243ca06dc0db0d761c2c04989af23ba5b5206dd5c90d761c2c04994690a3200cc06d818912460a4a0c4d4690a32062206dc6bb2c6e26bc18780da8127024c08e86bb28d2169cae4866b0116501c643946d20c9024e35d94690b4e1c2c2d989af2692062c04941939146092c12393251a39024e282809328d2169cae484b92f5e137c064418b87e651a20c4c08b0805061687682791d6d059e00091ed0aea49240b34181811608520bfd1970876463a0bec17d11a60c2c696417d883634ca00ac015249500ee00a803a82f700547f54179802a5bd20b7c01510cd05ae00a94ea820f00540834169802a0ee2020c015008101a600a806882cb00548094157802a387a0a5c0151b6504de00a83ba824b00549784121802a248208fc0151a2d046600a901c821b0054a1a410b802a4bca07fc0152969036e00a829081ab005494040c3802a1a7a056c6b913710186ae38ad480bb01742e286c91f1602b402b840511f641ec13b9181137e4bfc02c8285067e0182056d42700b9018603080ac80bb005401980950c420744110805d2026035202ec033012a188406d936b105e1e3c418878500ba0dfc06140db812a25ac02e80330c42088428586d1106220ec41987990f662b4c5de939b1a5618f449e8a7d03fa00341bb80cb29da2c6206ac96b15a6487c52140c3a186520409a8e3480bb0254019862100ba035428b964d0185035600a80950442404c0e840c38d961f6441888090f0a5a6c1fa85e0816359a454a409580ba00cc28b808112d601dc41d87b3105e1e3c418878500162b3486188ed026a5202040c96b17f901de8278cc680bb1fd42e4803300ba02040bb81fd012a14445718077189502560bb81fd032e172404a94f315d502560bb81fd0b92413c41887852b7a2b32040c5c90102065c5fe408180ba172436483431742413c41792330d9200cc2018525237e0204198405d802a0dcc379805d03fa17243648acd151a312a040c01506ea0b6468194eb001901de313803280c300cc30f80330c4e2ffa02fc08b002a17141fb8f8b27464bfcb938ca900be018402081211f16570446c8643090e509c2e283f7080a07bc06c800f01fa0de403a8fa928125b8c07c8e53187a3ab4667937123ae126403b40758b8a23dca1396992c9219d4939846708d20e22030c05f0b8a0fdc7c593a311b2190ca1392ff080a5c9c0f780d9001e0de41d1976301f2394c33a8c131211017e2e283f71f16509c97f84052e4e07ac0f7805f001e5d8c33a84691379017e00a804101b20202004c00921050036006808b00ea01845ad806100ea017c019806f012a2ac4006833d018626745ae4075801a00d402f851d00be003403a856106ea025409981cf054200cc5648bdb00de04a46a7862502490276037803280bf017c006809d0a32498c04e800d0a3200d4b67833c813b0254564809d012a2fa40c48bdb2e161bd42c380cd002a0b8c006803500ea0dd409488a702320de4369813304163f0c10a8d0f05b2259cbdc84ad19d23e2204ec06100150256030800b25ca0032043c6df021901860308095010e062431f858f0dbe03f4aea409580c20274006827f001a01d42b08087041a18fc05880950a3200ccb4e8bea812b062404380750ac20254006950f159102c600a807510221e349ae909d161d025604a95be813b0274043408d81a617d2043c08d01aa02c428e808700190236058808c81ab02c406a808d8312023456440d5aa1e0032058ca73001a28b403a408d80960dfc00692d90f561e14045928917d101865f4805f81160032013c20505960894927400d83122fb4006805f004e09b4bb08add00c22c8c046911d184902365f6805f023e0034013826d2ec2018456e8b2305ce2d6c1bf902904aa02c41a74061802a047c02f807517da0034013826d2ec2)))) (q (q (ReplayFast.packedGroup 6 0x2d9203bc007177501d60038bce80bf001c505405d800e29ea02dc00715cd014e0038b6e809b001c5ec4041800e30da01fc00715dd00f60038c02805b001c58b4023800e27ba010c0071475004e0038a18801f5bec0064007804201fc016896b000e003cb0388310f0a00847c581fd2752004c02e400f8042003c07c861d00b2008a016c0211f1607f44b5801300b5008e00780210b8a001c01e8f8b03d61b2419f800312d6308c14280130746332c8bc8241236d008601e800f06ee004c011948505b205ec010815901ce04447c480a300a6098411884ce8047017c003802300820034026804b0ad600b407c861d1fd21814574402d80820034026805f009615ac01192590d4e004c4b58a6b000e581caab93712a9620c441b882f1a0a0acc3c287e3060201d457d8b6912362d0c9d493830706082401f81ff005a196a03ac96b000e581c41d87b31072200438d955706fa037a02fc00f02ca00f2026c00f0082008c4b5803d17ae05946198ba7001a154c4b5802316d630640e482a8808300f40b5800e805b155c28388ab2cea123c24a84cb03f2139c2e0841507b9003e016800f12d6001c0118041120238b2020c041005a004c0038023009a017c59582e50702354c3fa8b6880bf01349758040809b00b40078013000e008c551907515d218749d44041805a003c4b58013000e008c54a8a51152100b601e826f001e026c01e400f92d6004c12b88310f0a00b42e285e70ec218e431a800f03fa190c1bc8e532e1d00b60098023162625ac12b88310fea03743c2810304ae20ec3d988310f0a03e401190c5113601d2009c96b002600f4a8694f4803f07cc11987cd24c9004e00f8013000e1b2401687f5042a0cfc02094612059010600f802d0fea1b24009803d067e085400380410d3a1a5c090902c80830dc41b183a706d2204c16381610e7500b600f87f5007a0074009801f2dba00b4133975b11de3ee452e82c90d92008c0038d3d067e2a6496b96071586010441d81250f6629bc3208b4d2dae2922016c013003e5b74bad8a5d007a0dc408f800700461b241b18367042a0cfc34d8161000618d431c80d10b12024433580b301de165a00fc013007a0dc4132801f05a60b6416d83a70d36034200fc265201e01e40658110802700f41b8811f04ae20c43f5803d06e21fcc1768155000e008c364805f00ee5184134801f0abe0584460873f06f200b42b2887d00264ccca1f9774803f008c003803d04ae20c43f5805f003e01dca3081550d922e9c31d802d84ae20ec3d980230099007e12b883b0f66008c0aa803d06e21fcc00b802d003e2e9c1bc804d8bd2013203bc25710761ecc011815505da00f41b8836306f229dcb34800a80bf0dc43f982ed01960994069909f001a42ac0a88abb0caa18dc23d92590a5e2ff42b5804a809b02c45b5403d807a01340bb81fd2d320364084805f00ee187476d93a91062012c3c2805d814a017483d86431fbe2c3203bc05f007a5a64026810902ee001c0fe807701f24ea458a407780b204aa02fc04d007a5a6408481ef02ee07f402dc0072e1e1e3441d8edb180100f64b580070046017c01e8c1515aa1874158403d8046017c04a804d00b60dcc003803d02de05dc088804900ee140c1f2407782ee07f401194f3159900f6026805b00be008c364803d17fa01dc06688390ada3f7c4cc880102e5017e02d825710621e140aa802303562c4a02dc02300b6026402f8bfc8133030c12b4075a6ba07fc0a3405f80b601345d4837906de0bb4132825710761ecc41792330046001c0f18e530bd2190c85e8f8905920ebc5aa80990262033a02dc02300b62b3202ec00f06f2394c3218104809b093c0bb80d900be01341028be701fa017412b883110661e1417c868107f2039202ed69908fe5cf424385c5000e32a40f786c900ba1b1c2f2800f1292063c06a8537020e04dc03a40a5ab7a4d7454e405f809a08140b1805f04ae20c441d88330f0a1ecc17c868101b203f41fc8b3f2cd20de4052405f82c61b2419f85c5000e01740bb85e51952079402f932e82c75a64197805d1afa0574b93838f001d0136003804d0c3a29e2026c17703fa001c0f7960710621e1463282fe800f008c0ba8007012a373c0268175042a05d4011896b000e1b2401e807710761ecc01081772052306c0f989890d2a058c0d08d0525b22d32061c02317fa002c0b38a14800f001c1768c35009b05d481481830ca2033ca48884d02ee157c60d4007800e1b140ba804d1b9e080c10a811702ed013636285cb018646048ab8fdd09c6095c07e817d009a30d2003c0070d8a15dc0bf902883070a241bb817682ff05940b7828902ed001e003804b02ea008c0bf856d17bd05fe4b5817501bb008c5fe400782ea095c2e586c50186138c4b580fd0046351c0be8839100217b48c08543213e19440258599098e3cf45fe88391002166c2cc80dd105e1f8c91980230d4e544497782b31af2192432d87f7000e13f20bec8310fd6008c0068ba706b614aa0bac5cb24f640a41fb83d32745059e49c8b1282bf3bcc006410380465cb452d409b83de059a011c103004607440b282208047040c04d81650136095c418802303fa1e140ba935d02be2c220bac0f91a55057e08185d506de0bb484f816f0949039612b88310f0a057a04dc6c901ca03e412b88310046) (q (ReplayFast.packedGroup 6 0x1c9728041009b1c8470e8c6505ce25ac71986b3070202bc10f83071ba21e42020c00725ca273c08e82e329021e0c3c78a0f015a087c4514021a602008201ec10b216d00860208dc9008200848e54031814e2232016c99d000d00a66e290d3048a45e2010c0fb2389004e284804a801b022c003c007004200a400980fd00620034026802c806304740098031012a147c1f680c31e2d00c600380290ee2001c01480df01b9004e003802912d6008406c8057019a004c006803d0dbe04da009c01302d2001a009c0d9000e00a4066805712d6026c0108136800f002c4b58007001a00b401e82e506fa004c6a9805c802725ac01e837d0042136c0b280fc800f00c404c805d0026017c025896b007a0364027800680bf00844b5803d0dbe1f3c3d58fe4806302644b580210062026c01e802d0832004a027c07700ba002c03680128047089c54f4021804201dc320805c804301d402f804f03fa008c010896b01b20b9417c87850f5600f4713804a804700a400540218052020c010808700450086010805f9f16013e0278006804325ac0fe808f00be008431e80070b8a0f4c967808501a1023e041808781460052041c029006200b44b5803d006201dc048863d000e03641e98f8b009603440fe92d11df901d6018802c80b7043c067404d829628f2020c04101f204246e64041824a374a01fc03f1b8e04148dc403f8066040c6e440398142048a018c03f00723cdc32a9419094e2aec8558265229e0bd41b7836701ae027c7eb80b3187100ae7128782803b00ac067400d92d600e402e800d0dc2007408b8083006203f400380b501a100c64b5803d0072017400686e1003a045c041918101fa012c003847b0ad618fc10686eb2da20312006c0a700190076457801c801b25ac0518031011e02dc05f80c1003a00340b486f88063045c051896b008200c405d800d019613147d9404186e2099c1b483670d36500a018c0a300820dc40a9804d0346327461c803106d2003cb3e8b8c809b01342c5800c809b0b7c06480ef01e20dc402d804d2321016e1b3804d8c5e19ca020c0a50166032a01cc96b02ca021c1b8804d02a2010402d80750ad600fc27c80d71e6e2ea4068847b0c8600e4abc905480b75434003863d022200a401f80410dbe3cdc5d4864300b619ec42040418082021e0538371009b00fc132836680830104a8680070dc21544026863d007e3da479b82e10caa195c266888080f3051c8e7400d814e028c006405b808201e4043805a80df16fc03785e280fb3d8c0708f5726023d6407c81091a463d74076807c81c3038c0708f5d20e23d6202bc16902aa025c0b480d92942039c99c82152942100c87980570b19055604980948297081402e41359fe604d48444147a3aa14a482441378132268a098c56d05c604a44a2412b8c322b52092c10523ad0486290852d0dad047e259896c822315442a98074806710c40194109887600ca082c43d0065040e224803281f7115401940f9888600ca07ac61f0065039e312803281c7111c01940e1886a00ca06ac44f0065034e2868032819f149c277400d8a920032065c54b001902ee243800c8167122400640b18a720032053c16100190296275800c8147157c00640a18aba003204bc21100510236060815c81131adc965407f8112034a037c6e92bfd018e03183f30069018e98e846d2e35016635f83f30da9015e1fa803280ab076c2828055028204d469c823d1a75015623882492125014e10a81db04763524028cd1d04863c7201fc05100b20c4c003889d009e0164189800700a20de4014803f0416014a01fc05100520de402a80cb04ca40a406880590626001c2df836f052a0b4c14d805106f200a404683a7016203f417082ed00ae00fc031889280b3014444e826500a20de40c3802903fa014c003804f00b1014e36f8681014a014c3c380cb01a9016601e80070052002c81480d10d5e16fc0fe80fd1082563c3758fe12466025c3218efd1f36003434d80cb076628da02bc00d014601fc031881480ab012c005886500250146028811706de4814ad28bcd0ce90146028836f022e4814014805480a303641b780511dea2aea028c0512f3501561b7816f022e036402a9519136500a61b9802902f2521416c84ad2f72569426b84df05820322014c3730052598c29282ab0066016420180b300de379a014c05700520984a428ada809f18f403b402980ae0dcc16c805905320a540278ec90052044202bc0a700ae0b641b98299013e5bcc07d8043052a033ca42805903e23e2438981112a324c2c2e9814b0a6e20fa02bc0bb014e099402b83a90659015e02c82d906e6033ca4280e109fe518426e86710c5a098c07380a11b3e03d40e5882d00b20b641b980cf290a038426e84ff04c619c4316946101ce028407a81cb1b3e180402b862f012a0a3c03b40a186e60284071809f02b60f3c18c830f02ae158a070c0e10df5039e16c867106e6033c02c948502f24bf404a811d01ce49dc37d40e781ea0a2c32540e586e6033c0cd8ce92391001e0038bfa8053001c01440df800e3bea031c00700c50376003834c81ab001c1c940d1800e2ffa066c0070635030e0038cdc8167001c8ca40b1800e5cd2052c0071791028e00386668137001c5984099800e56c204ac0072c9d0246003972a80ff001caf54079800e) (ReplayFast.packedGroup 6 0x12c0e48818802f001c00c80350a3245dc9828f5d002e4ebc09a4019803200ee8e180068033001c00e80e9270e04b484093f924d23d747f990db003204e48e985190b8e475c117823d000500e600e806b007a422401c85c7008200ec8be4041803a046201cc03902660faa01ec06b0282450c98a8f5c807701acb0582452a56436a01cc007006a14648bb809d1b9900d600391d31cb200d47ae93151fe604f409f8dcd270e422201ac143028a04e48448dcd025a3fca019d263000d004600e833c800300cc01a80010022012c07e801d000e002c47081c704ba2a7436f808b159a5b5401d86970dfa290a008c96b006a2b4c000804b029200ca000c007003a00d4000801115a600cc005803d132e022c15780811802079c77884e5007229f201ec007003a0004569803d01120abc600403d800e1e443c2928901160202008c011003a35cc0054011800e0074005803501160abc5668acf0c3200445218041007a010e31e8abe8083001c0458acd0dd2153c7b881231539004630c86df002100d600e8007009a012c00080430066002c04596cf0382034c04e803500820204a5080530ae2053c01c874301b629da020c01d000e5b3c00581c1006604540204035800e013402596cf01160004019805100a6010471980351c39014e00e800b010252843e98b1280a30074003804d00965b3c0458001008600cc00582ed00a20204a5080d3013a053c35887430e821d4c06d923320ee29dca6292d280a3013402580072d9e039c045804f041608542bc9106809f001c176808b0246427c6a2951923d90136027801d000e002c16481c700861afc02687fd0daa140cacd859e809b0074003800b038e1e1435f808b0daa013428187ff0e8a4a12027c01d0016071c1db87ab0f6220043c2800d009b00cc02687ed01010136105876c80870074003800d01fa00cc00581c1022a3aacb6780418416034c04e874705fd00ce019855b176100ce019820f000d00f636f88e8806700cc025800700022f9436f820b022a31344d14033806625ac5f2403babd25a3a019c00704fe00ca01ac01d00165cfc0d387aa80671b7c5f086190b422ec200ec007006a140c019833b0076024c07e803d003a0b8c045804305f2012c02087890f0a20349668bdf0bbe0b445f0401d803a010e00381fd01160184257401d800e00cc19d801d0e4200ec04982ff009601044e7811b158d00f6003801d00660cec01e808b05b212bc02182ff2b7a1c82021c007009a010c020803b012603f401a850306d90136003803d05b2022c257805100821b7c01d809301fa00cc19d8bdf158e29c42eb821c8087001c01d8093009500f60038035072e00f2020c00712d600ec049804b003a00cc19d8ad3143605245f2403d800e00ec04980fd003a00cc19d80350a060134029804b12d6022c01e87210f8238cca50836d251100f600380330076022c4b5803d067607cc00e809300be047402a83cf0086013c25787711e4a0dac03a403d800e00cc00e803b0126017c01e869d067607cc0fa83691b02016c058804080ab00cc00e811d264a01b47a981931a4100f6003803b0126007401a803306761b4c01e8b9f01fd014e003803306762972026c0070076024c07e8033003a047401a8503009a0f24025896b01160b6402991d11c66117c3e0404d800e00ec04980fd003a047401a85031146012c4b5866f1c6619d432184c7070a1f0201dc007007600d404b851c8077001c04584af000e00ec10a801d023a00d4028804d01c6035468e83f31e59014610a801d023a328c799805729420194632403b800e00cc10a801d023a0cec01a84af00aa4c3c9c5803b1e661c84a5080a918c900ee003803b0066007408e833b009a014412593731e41015600e811d1e4e0134879403b803a047468e804d1b210076003801d0066022c0318215006a0cec1688073029a19b41f9803b0cde569c02e83bd05aa56140c6811f0c6607ec34d888c8077001c0198035003a19b41f9808b00c6085419d811300760f2452e8055000e00cc19d8132807719bc00ec033003a0f2416e9025094d007633a80070066022c0318215006a0cec1f9866b080e05346b586070076360400e88c480c7001c0458033095a5ee403182d900c21b74a8c8083010a0efc98889ba810b0b64bdc84ad01ca259a041c00700660cec6b64061800e0b6401984ad00c60cec6ac8dd48067001c972802d00c200cc3e380570e4203dc016835c8067001c0418061023a00b44b580350066024c02592e5010a3d842b68a1b02922b4a042c00725ca00d40168061023a00cc049804b12d64b849d582351e16070c0424083866a001c0418061023a29c410281811e45020e03087c08067020c00dd76707e601ec9828f571eba02f400d8033084e3d62042c02d00c2273c07b8a16810702746914079a78a2a9a030c00706ea4b9436b81330d4a001c19a899d01160f2c10a807917c203dc030812b21b901e6003899d0796000c19a808b042a01e483a90dd13f22b3c56685f30be2064203cc215025212bc7dd407792da01e203aca430db229f2036c06b1ea6064c1248f2080bf1bc4020405d847601462698050809f001c19d83c9173e54ac4514041800e041c08695b92b0e4fc41e28040809b001c073808b2941010608e8041009a012c0e18e22809b001c972804c8083))) (q (ReplayFast.packedGroup 5 0x190c33786f50112018c15b92e1006e1bdc8a340038622000a00fc3150005007618b80028037014c00840158002271a008c01100050026001826d001a085403b801500ae002c004811d0596027400d82071fe9006e79089031a390056004811d01fa0134006801b04da352400a401b84da08541028f02802b0134136821518de3c0c030863f1345003e02c80028013019402187c7001a0b2c13694a126721864a9388110f661da49434003807604cc0014005911a00c40a883e0800700b40058009001e012c07e800500062f84098801a800b00cc28180150dbe00e49fe40038012001402580030039003e004804b000a003c00ec00b002a006e0e4808518020b8c002801b0d6e089c07b89772a42537c00f837b00f2209a00ac96b15a5003e2b6800b17c22b1c001c22706fe00740014005803600844b5803307e6003c98b930f02da00240148025120603ac00184650cda01d41368015014606bc0339009047a435c0028e7080530e5c0194021801a4c5c024821527ea0ddc422401b801a006a00ec7cd2a42537c014401b805a0024026811d00363c2c03980610c323d8a00dc04d0f8e1c840258227000607dc3e682351c660074841805d00d5002601680210036002408e896b024e218402d8082803700cc004801b0e421f1c02a80f7008a489c7088d6501720a5c632401b8066002408e80550036002408e80211eaa25ac02d808329e100860198009023a01544b5807d003b38cc390837f00c900262b0803300aa25ac01083f32102011403d930f250645dc825819f00b60dc42a08961003a0022010c117006601544b580210b4e16cc017803f00da0274a78886b1a82561427b941d1b9100fe4b58051006601546e291ab01aa46da017c0330b66023ca784021805e00cc02a8121004100be007803300aa00fc090842b0ee600bc063904b008226f2047c03300aa5eb2035d2e1058646d2017c233046a00bc10d401d803a01ac562408b8002285a02cc07700ad001e02c8006803b00740b84089803a0662042c9af000d020e00e81d280ef00740d44075803a502a039c01d13d901b600e872e80d7007454d4065803a2062031c01d2811018600e88b680bf15e4003405d803a27a202dc01d2dc5015eae2800680ab146400340538d7e001a028c01d0745013600e81d6808f5b3c003404384fe001a01ec0070116285453b80a322f500e6003808b00862b3201ac0011429006600089ce802f140c36a800680170074005400f800e003c6e691c30071003e0038017003226bc01a81351eba011c7029585023a49a408080bd2cfa01dc0074035803a005c98b8019211204bcaa28f5d033e) (q (ReplayFast.packedGroup 4 0x72400b872700790046006801112d60004004800302ca528451a8007009e278c1be802b25b900060b6800080130024001800d006900260018009001a0202004c00700160024171837f0045002600180090032005400689f88033000c0068ff4802b002c00386af0dbe55ac0068a77159a2c4c165837105da0fec0168026801300345db40038baa002c00a86df0d5e001c30c820b2ad6000c4fc801d004a045c00440038016005400386af041655ac30c80210bda00a40008019003e2804029836f000618f40dd83088053002c00a80070d5e082cab58619004200a431e803916122ea403f90ab06f20b241fd402984161864014402d8aa6057a00ec6190016007452640158416186400a800b0baa00b44b589f914fa16ac012825315a6014c02b809c805b1864105896b177a18f4014c165004b03f4038401592d60052010c007044e0dfcabe8a9f10aa1a1440540158002286a002c2ed000900260048014803f00044ed401d84a635840a0806e800f004400585ed0c8619b4337800701e6007c0148047004242f47af80ab004a00dc00e8069005a17c42f78fcf027641b2016c643008e426c0e4804a803f0044321866d000e17b461580f500be02740558e0f003e1bdc6ef402996ce023431985d108590096321866d0dea1bdc2b991468043) (ReplayFast.packedGroup 2 0x10c0008003001e001c5f0801301fa002c045804b039215fc09891f1162a2b3c1bc8004800f00044b58c0080070034021800b000225ac60086df17f2000c10580e7013a094c53c80070e5218f45dc4007810e00042a98bb880070004021808a8003002c00080090006006c0068011010209b435780070096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36958 : (runProg 6 (evenMask 217) (s36958,get4 s36958 0) p36958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h42 h64 h76 h79 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36958 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7261,(R u1 Z5 1)⟩,⟨(R u20 Z868 20),(R (R (R Z5002 u42 42) u102 102) u106 106),(R Z7801 u116 116),(R u20 Z868 20)⟩,⟨Z1754,(R (R Z5782 u42 42) u106 106),Z1754,Z1754⟩,⟨Z2652,Z6873,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4120,(R Z7442 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5279 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1895 u53 53),(R Z6254 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2944 57),Z6965,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4414,Z7560,(R u65 Z418 65)⟩,⟨Z1341,(R (R Z5522 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2214,Z6715,Z2214,Z2214⟩,⟨Z3255,Z7063,Z3255,Z3255⟩⟩,⟨⟨(R Z677 u30 30),(R Z4598 u107 107),(R (R Z7695 u28 28) u116 116),(R Z677 u30 30)⟩,⟨Z1566,(R (R Z5664 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2435,Z6795,Z2435,Z2435⟩,⟨Z3550,Z7155,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R Z7288 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z919 20),(R Z5024 u107 107),(R Z7849 u116 116),(R u20 Z919 20)⟩,⟨Z1794,Z5818,Z1794,Z1794⟩,⟨Z2680,Z6890,Z2680,Z2680⟩⟩,⟨⟨Z287,Z4232,(R Z7481 u116 116),Z287⟩,⟨(R u7 Z1132 7),Z5423,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z6394 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4450,(R Z7589 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1378,Z5559,Z1378,Z1378⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6737,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3372,Z7084,Z3372,Z3372⟩⟩,⟨⟨Z700,Z4651,Z7718,Z700⟩,⟨(R Z1600 u79 79),Z5687,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2481,Z6813,Z2481,Z2481⟩,⟨Z3610,Z7183,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,Z7337,(R u1 Z44 1)⟩,⟨(R u20 Z977 20),(R Z5211 u102 102),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R u62 Z2792 62),Z6908,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4338,Z7503,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5455 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z7017,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4516 u42 42) u102 102) u106 106),Z7612,(R u12 Z557 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5600 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2336,(R Z6754 u28 28),Z2336,Z2336⟩,⟨Z3432,Z7104,Z3432,Z3432⟩⟩,⟨⟨(R u12 Z770 12),Z4732,(R (R Z7746 u28 28) u116 116),(R u12 Z770 12)⟩,⟨Z1640,(R (R Z5719 u102 102) u107 107),Z1640,Z1640⟩,⟨(R u57 Z2521 57),Z6836,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,Z7211,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4068,Z7407,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5249 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1849,Z6030,Z1849,Z1849⟩,⟨(R u120 Z2860 120),(R Z6936 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4376,Z7532,(R u71 Z361 71)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R Z2078 u102 102),Z6634,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7041,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z635,(R (R Z4566 u42 42) u106 106),Z7637,Z635⟩,⟨Z1487,Z5632,Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z6774,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7134 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),Z4972,Z7769,(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z5756 u42 42) u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u58 58),Z6856,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3696,(R Z7238 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7266,(R u1 Z13 1)⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z5006 u102 102),(R Z7813 u116 116),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1762 u106 106),(R Z5794 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2660 u116 116),Z6878,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4207,(R Z7448 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,Z5287,Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R Z6310 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6972 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z4420,Z7565,(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5532 u42 42) u102 102) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2249 12),Z6720,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7071,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z683,(R Z4618 u107 107),Z7700,Z683⟩,⟨Z1578,(R (R Z5670 u42 42) u106 106),Z1578,Z1578⟩,⟨(R Z2451 u79 79),Z6800,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3568,Z7160,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7297 u28 28),(R u65 Z30 65)⟩,⟨Z943,Z5034,Z943,Z943⟩,⟨(R Z1815 u107 107),Z5827,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2687 u56 56),Z6894,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4251,(R Z7488 u116 116),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),Z5431,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6426,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6996 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4466,(R Z7593 u28 28),(R u12 Z503 12)⟩,⟨Z1385,Z5566,Z1385,Z1385⟩,⟨Z2310,Z6741,Z2310,Z2310⟩,⟨Z3378,Z7088,Z3378,Z3378⟩⟩,⟨⟨Z704,Z4668,Z7727,Z704⟩,⟨(R Z1605 u79 79),Z5696,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2487,Z6817,Z2487,Z2487⟩,⟨Z3614,(R Z7192 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R Z7357 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z5216,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1831,Z5970,Z1831,Z1831⟩,⟨(R (R Z2848 u53 53) u56 56),Z6916,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4343,Z7513,(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,(R (R Z5465 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2041,(R Z6554 u28 28),Z2041,Z2041⟩,⟨Z3071,Z7022,Z3071,Z3071⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4524 u102 102),(R Z7616 u116 116),(R (R u12 Z569 12) u28 28)⟩,⟨Z1447,(R (R Z5609 u42 42) u106 106),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z6759,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z7112,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z777 12),(R Z4928 u107 107),(R Z7751 u28 28),(R u12 Z777 12)⟩,⟨Z1649,(R Z5726 u102 102),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z6841 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7217 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,Z7412,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),Z5257,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1857,Z6102,Z1857,Z1857⟩,⟨(R u117 Z2866 117),Z6940,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4382 u42 42) u106 106),Z7536,(R u71 Z365 71)⟩,⟨(R u57 Z1253 57),Z5494,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2099 57),Z6658,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3191 62),Z7047,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4571 u42 42) u106 106),(R Z7649 u28 28),(R Z649 u79 79)⟩,⟨(R Z1498 u125 125),Z5638,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2403,Z6782,Z2403,Z2403⟩,⟨Z3515,Z7139,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z828 1),(R Z4982 u107 107),Z7776,(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R (R Z5762 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z6860,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3733,Z7245,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7274,(R u1 Z18 1)⟩,⟨Z909,(R (R Z5013 u42 42) u106 106),Z7827,Z909⟩,⟨Z1773,(R Z5800 u107 107),Z1773,Z1773⟩,⟨(R Z2664 u116 116),Z6882,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z247,(R (R Z4216 u42 42) u106 106),Z7455,Z247⟩,⟨Z1116,Z5298,Z1116,Z1116⟩,⟨Z1928,(R Z6342 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6977,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R (R Z4431 u42 42) u106 106),Z7579,Z436⟩,⟨Z1369,(R (R Z5544 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2259,Z6725,Z2259,Z2259⟩,⟨Z3319,Z7075,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4627,Z7706,Z687⟩,⟨Z1583,(R Z5674 u107 107),Z1583,Z1583⟩,⟨Z2459,(R Z6804 u116 116),Z2459,Z2459⟩,⟨Z3574,(R Z7165 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7301,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5041,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨(R u117 Z2764 117),Z6898,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4318,Z7494,(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5435,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z6454 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z7003,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4478 u107 107),Z7597,(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,Z5586,Z1389,Z1389⟩,⟨Z2320,Z6745,Z2320,Z2320⟩,⟨Z3385,Z7092,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4676,(R Z7736 u28 28),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5708 u42 42) u102 102) u106 106) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6826,Z2495,Z2495⟩,⟨Z3618,Z7199,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7368 u116 116),(R u65 Z68 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z5229,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1835,(R Z5990 u28 28),Z1835,Z1835⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6923,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R Z7520 u116 116),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5471 u42 42) u106 106),Z1210,Z1210⟩,⟨(R Z2055 u56 56),Z6570,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7026,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4554 u42 42) u106 106) u107 107),(R Z7621 u116 116),Z599⟩,⟨(R Z1470 u30 30),(R (R Z5615 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z6765,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,Z7124,Z3451,Z3451⟩⟩,⟨⟨Z804,(R Z4957 u107 107),(R Z7755 u28 28),Z804⟩,⟨(R Z1657 u128 128),(R Z5737 u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6845 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3663,Z7221,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4083 u42 42) u106 106),Z7418,Z180⟩,⟨Z1079,(R (R (R Z5268 u42 42) u106 106) u107 107),Z1079,Z1079⟩,⟨Z1866,(R Z6130 u28 28),Z1866,Z1866⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6949 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4387 u107 107),Z7542,(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z5509,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z6682 u116 116),Z2194,Z2194⟩,⟨(R u126 Z3209 126),Z7054,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,(R (R Z4584 u42 42) u106 106),Z7667,Z654⟩,⟨(R u126 Z1536 126),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,Z6786,Z2413,Z2413⟩,⟨Z3522,Z7145,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),Z4990,Z7782,(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5768 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2620,Z6865,Z2620,Z2620⟩,⟨Z3741,(R Z7251 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7281 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5019 u42 42) u106 106),(R Z7838 u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,(R Z5806 u107 107),Z1788,Z1788⟩,⟨(R u20 Z2670 20),Z6886,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z269,Z4227,Z7469,Z269⟩,⟨(R Z1126 u118 118),Z5419,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1940,Z6370,Z1940,Z1940⟩,⟨(R u121 Z2961 121),Z6981,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4439,Z7584,(R (R Z487 u76 76) u90 90)⟩,⟨Z1374,(R (R Z5550 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2285,Z6731,Z2285,Z2285⟩,⟨Z3333,Z7079,Z3333,Z3333⟩⟩,⟨⟨Z692,Z4646,Z7712,Z692⟩,⟨Z1590,Z5680,Z1590,Z1590⟩,⟨(R Z2475 u64 64),Z6809,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3591,Z7173,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,Z7320,(R u1 Z40 1)⟩,⟨(R u20 Z971 20),Z5050,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1823,Z5855,Z1823,Z1823⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6903,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4331 u42 42) u106 106),Z7498,(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5445 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z6518,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),Z7010,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4494,Z7601,(R u12 Z550 12)⟩,⟨Z1393,Z5590,Z1393,Z1393⟩,⟨Z2328,Z6750,Z2328,Z2328⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),Z4702,(R Z7741 u28 28),(R u7 Z722 7)⟩,⟨Z1633,(R (R (R Z5712 u42 42) u102 102) u106 106),Z1633,Z1633⟩,⟨(R Z2504 u128 128),Z6832,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3632,Z7204,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7386 u116 116),Z88⟩,⟨(R Z1046 u53 53),Z5239,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1839,Z6006,Z1839,Z1839⟩,⟨(R u120 Z2856 120),Z6927,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4370,(R Z7525 u28 28),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R Z5479 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2073 120),Z6610,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3120 u128 128),Z7037,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z623,(R (R Z4559 u42 42) u106 106),Z7627,Z623⟩,⟨Z1476,Z5625,Z1476,Z1476⟩,⟨(R u62 Z2364 62),Z6770,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,(R Z7130 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z808 u79 79),(R Z4968 u102 102),(R Z7763 u28 28),(R Z808 u79 79)⟩,⟨(R u1 Z1666 1),(R Z5752 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z3677,(R Z7225 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4095,(R Z7424 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,(R (R Z5272 u42 42) u106 106),Z1088,Z1088⟩,⟨(R Z1870 u116 116),Z6190,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2939 57),Z6959,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4399,Z7549,(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5513,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,Z6699,Z2209,Z2209⟩,⟨(R Z3232 u64 64),Z7059,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z667,(R Z4591 u107 107),(R Z7688 u28 28),Z667⟩,⟨Z1553,(R Z5657 u102 102),Z1553,Z1553⟩,⟨Z2426,Z6790,Z2426,Z2426⟩,⟨Z3530,(R Z7150 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),Z4995,(R Z7792 u116 116),(R u65 Z854 65)⟩,⟨Z1735,(R (R Z5774 u42 42) u106 106),Z1735,Z1735⟩,⟨Z2632,Z6869,Z2632,Z2632⟩,⟨Z3757,(R (R Z7255 u28 28) u116 116),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7262,(R u1 Z7 1)⟩,⟨(R u26 Z873 26),(R (R Z5003 u102 102) u107 107),(R Z7806 u116 116),(R u26 Z873 26)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5788 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2655,Z6874,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4195,(R Z7444 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5280 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1897 u53 53),Z6270,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2945 57),Z6968,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,Z7561,(R u65 Z421 65)⟩,⟨Z1358,(R Z5523 u107 107),Z1358,Z1358⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨Z3256,Z7068,Z3256,Z3256⟩⟩,⟨⟨(R Z678 u30 30),(R Z4602 u107 107),Z7697,(R Z678 u30 30)⟩,⟨Z1569,(R (R Z5665 u42 42) u106 106),Z1569,Z1569⟩,⟨Z2441,(R Z6796 u28 28),Z2441,Z2441⟩,⟨Z3563,(R Z7156 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R Z7290 u116 116),(R u65 Z27 65)⟩,⟨(R u20 Z921 20),Z5029,(R Z7852 u116 116),(R u20 Z921 20)⟩,⟨Z1797,Z5821,Z1797,Z1797⟩,⟨(R u20 Z2681 20),(R Z6891 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z290,Z4236,Z7483,Z290⟩,⟨(R u7 Z1135 7),Z5425,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z6395 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4452,(R Z7590 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1379,Z5560,Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6738 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3373,(R Z7085 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z701,Z4654,Z7719,Z701⟩,⟨(R Z1602 u79 79),Z5688,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2482,Z6814,Z2482,Z2482⟩,⟨Z3611,Z7185,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7342,(R u1 Z45 1)⟩,⟨(R u20 Z980 20),(R (R Z5212 u42 42) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨Z2825,Z6909,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4339,Z7506,(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5458 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z6542 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),Z7019,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4520 u102 102) u107 107),Z7613,(R u12 Z559 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5602 u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z6755,Z2339,Z2339⟩,⟨Z3433,(R Z7105 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z771 12),Z4925,(R Z7748 u28 28),(R u12 Z771 12)⟩,⟨Z1643,(R (R Z5720 u102 102) u107 107),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6837 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7212,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,Z7408,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),Z5251,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1851,Z6031,Z1851,Z1851⟩,⟨(R u117 Z2862 117),Z6937,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4378 u102 102),Z7533,(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5488,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2083,Z6638,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7042,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,(R (R Z4567 u42 42) u106 106),Z7639,Z644⟩,⟨(R Z1495 u125 125),Z5633,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6776,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3508,(R (R Z7135 u28 28) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z823 1),Z4973,Z7770,(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z5759 u42 42) u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6857,Z2596,Z2596⟩,⟨Z3716,Z7239,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7267,(R u1 Z14 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5010 u102 102),Z7823,(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5795 u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2661 u116 116),(R Z6879 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4211 u102 102),(R Z7449 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨(R Z1919 u102 102),(R Z6311 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2949 121),Z6973,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4422,(R Z7568 u28 28),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5541 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z6722,Z2250,Z2250⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7072 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z684,(R Z4619 u107 107),Z7701,Z684⟩,⟨Z1579,(R (R Z5671 u42 42) u106 106),Z1579,Z1579⟩,⟨(R (R Z2452 u79 79) u107 107),Z6801,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3569,(R Z7161 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,Z7298,(R u65 Z31 65)⟩,⟨Z958,Z5036,Z958,Z958⟩,⟨(R Z1816 u107 107),Z5831,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4314,Z7490,(R Z297 u102 102)⟩,⟨(R u7 Z1143 7),(R Z5432 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6430,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4472 u102 102),(R Z7594 u28 28),Z519⟩,⟨Z1386,Z5572,Z1386,Z1386⟩,⟨Z2316,Z6742,Z2316,Z2316⟩,⟨Z3380,Z7089,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4670,(R Z7733 u28 28),(R u7 Z707 7)⟩,⟨Z1606,Z5697,Z1606,Z1606⟩,⟨Z2489,Z6818,Z2489,Z2489⟩,⟨Z3615,Z7195,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z7359 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z989 20),Z5223,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1832,Z5974,Z1832,Z1832⟩,⟨(R (R Z2849 u53 53) u56 56),Z6919,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z334,Z4347,Z7515,Z334⟩,⟨(R u20 Z1193 20),(R (R Z5466 u42 42) u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2045,(R Z6558 u28 28),Z2045,Z2045⟩,⟨(R (R Z3092 u58 58) u64 64),Z7023,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4527 u102 102),Z7618,(R (R u12 Z570 12) u28 28)⟩,⟨Z1458,(R (R Z5610 u42 42) u106 106),Z1458,Z1458⟩,⟨(R Z2346 u125 125),Z6760,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,Z7119,Z3446,Z3446⟩⟩,⟨⟨Z798,Z4929,(R (R Z7752 u28 28) u116 116),Z798⟩,⟨(R Z1654 u128 128),(R Z5730 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6842 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,Z7218,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R Z4078 u102 102),(R Z7413 u28 28),Z141⟩,⟨Z1070,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1070,Z1070⟩,⟨Z1859,Z6110,Z1859,Z1859⟩,⟨(R u120 Z2914 120),Z6941,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4383 u42 42) u106 106),(R Z7537 u116 116),(R u71 Z366 71)⟩,⟨(R u57 Z1254 57),Z5498,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z6659,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7049,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4572 u42 42) u106 106),(R (R Z7650 u28 28) u116 116),(R Z651 u79 79)⟩,⟨(R Z1499 u125 125),Z5642,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2404,(R Z6783 u28 28),Z2404,Z2404⟩,⟨Z3517,Z7140,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),Z4985,Z7777,(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R (R Z5763 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6861 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3735,(R Z7246 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7276 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5014 u42 42) u106 106),(R Z7828 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1777,(R Z5801 u107 107),Z1777,Z1777⟩,⟨Z2665,(R Z6883 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z261,(R Z4218 u107 107),(R Z7459 u116 116),Z261⟩,⟨Z1119,Z5301,Z1119,Z1119⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6978,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R (R Z4432 u42 42) u106 106),Z7581,Z440⟩,⟨Z1370,(R (R Z5545 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z6726,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨Z689,Z4630,Z7707,Z689⟩,⟨Z1584,(R Z5675 u107 107),Z1584,Z1584⟩,⟨Z2461,Z6806,Z2461,Z2461⟩,⟨Z3575,Z7167,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7302,Z35⟩,⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,Z5842,Z1820,Z1820⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6899 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4322,Z7495,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5437,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z6479,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z7006,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4480 u107 107),Z7598,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1390,(R Z5587 u102 102),Z1390,Z1390⟩,⟨Z2323,(R Z6746 u116 116),Z2323,Z2323⟩,⟨Z3386,(R Z7093 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R Z7737 u28 28),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5709 u42 42) u102 102) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2498,(R Z6827 u116 116),Z2498,Z2498⟩,⟨Z3619,(R Z7200 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,Z7383,(R u65 Z69 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5235,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1836,Z5994,Z1836,Z1836⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6924,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R Z7522 u28 28),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),(R (R Z5472 u42 42) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2061,Z6578,Z2061,Z2061⟩,⟨Z3107,(R Z7029 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z609,(R (R (R Z4555 u42 42) u106 106) u107 107),Z7623,Z609⟩,⟨(R Z1471 u30 30),(R (R Z5616 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2356 62),Z6766,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3452,(R Z7126 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4959,(R Z7759 u28 28),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1658 u128 128),(R Z5738 u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3666,Z7222,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4084 u42 42) u106 106),Z7419,(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R (R Z5269 u42 42) u106 106),Z1082,Z1082⟩,⟨(R Z1867 u116 116),Z6154,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6950,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4391,(R Z7544 u116 116),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5510 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6690,Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7055,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4586 u42 42) u106 106),Z7673,Z657⟩,⟨(R u126 Z1541 126),(R (R Z5654 u102 102) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6787,Z2415,Z2415⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u102 102),Z7783,(R u65 Z849 65)⟩,⟨Z1718,(R (R Z5769 u42 42) u106 106),Z1718,Z1718⟩,⟨Z2623,Z6866,Z2623,Z2623⟩,⟨Z3753,(R Z7252 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,Z7282,(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R (R Z5020 u42 42) u106 106),Z7841,(R Z915 u90 90)⟩,⟨Z1790,(R Z5810 u107 107),Z1790,Z1790⟩,⟨Z2674,Z6887,Z2674,Z2674⟩⟩,⟨⟨Z270,Z4229,(R Z7472 u116 116),Z270⟩,⟨(R Z1127 u118 118),(R Z5420 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1949,Z6386,Z1949,Z1949⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4445,Z7585,(R (R Z488 u76 76) u106 106)⟩,⟨Z1375,(R Z5551 u107 107),Z1375,Z1375⟩,⟨(R (R Z2289 u106 106) u107 107),Z6733,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3337,(R Z7080 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z693,Z4647,Z7713,Z693⟩,⟨Z1592,Z5682,Z1592,Z1592⟩,⟨(R Z2477 u64 64),Z6810,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3593,Z7179,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z973 20),Z5056,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1824,Z5856,Z1824,Z1824⟩,⟨(R (R u117 Z2771 117) u125 125),Z6904,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4332 u42 42) u106 106),(R Z7499 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5446,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6522,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z7011,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4508,(R Z7603 u116 116),(R u12 Z551 12)⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨Z2330,Z6751,Z2330,Z2330⟩,⟨Z3427,Z7098,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4704,(R Z7742 u28 28),(R u7 Z723 7)⟩,⟨Z1634,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1634,Z1634⟩,⟨(R Z2505 u128 128),Z6833,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3633,(R Z7205 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u107 107),Z7387,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u53 53),Z5241,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1845,Z6010,Z1845,Z1845⟩,⟨(R u120 Z2857 120),Z6929,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4371,(R Z7526 u28 28),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z5480 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2074,Z6614,Z2074,Z2074⟩,⟨(R Z3121 u116 116),Z7038,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z625,(R (R Z4560 u42 42) u106 106),(R Z7630 u116 116),Z625⟩,⟨Z1481,Z5626,Z1481,Z1481⟩,⟨(R u62 Z2368 62),Z6771,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3500,(R Z7131 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4969 u42 42) u106 106),(R (R Z7764 u28 28) u116 116),(R (R Z809 u76 76) u79 79)⟩,⟨(R u1 Z1672 1),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),Z6852,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3689,Z7227,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4099,Z7428,(R (R Z192 u76 76) u84 84)⟩,⟨Z1095,(R (R Z5275 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1871,(R Z6194 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4400,(R Z7550 u116 116),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5515,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z6702 u116 116),Z2210,Z2210⟩,⟨(R Z3233 u64 64),Z7060,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4592 u107 107),(R Z7691 u28 28),(R Z673 u30 30)⟩,⟨Z1554,(R Z5658 u102 102),Z1554,Z1554⟩,⟨Z2427,(R Z6791 u116 116),Z2427,Z2427⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z856 65),Z4996,(R Z7794 u116 116),(R u65 Z856 65)⟩,⟨(R Z1736 u42 42),(R (R Z5777 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,Z6870,Z2634,Z2634⟩,⟨Z3758,Z7257,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R Z7263 u116 116),(R u1 Z11 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z5004 u102 102),Z7808,(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5790 u107 107),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2657,Z6875,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4199,(R Z7446 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z6271,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2946 57),(R Z6969 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R Z7562 u116 116),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),Z5525,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2247,Z6718,Z2247,Z2247⟩,⟨Z3257,Z7069,Z3257,Z3257⟩⟩,⟨⟨Z680,(R Z4604 u107 107),Z7698,Z680⟩,⟨Z1574,(R (R Z5666 u42 42) u106 106),Z1574,Z1574⟩,⟨(R (R Z2449 u79 79) u107 107),Z6797,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3564,Z7158,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7294,(R u65 Z28 65)⟩,⟨(R u20 Z924 20),Z5030,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1813 u107 107),Z5823,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2682 20),Z6892,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z294,Z4248,(R Z7484 u116 116),Z294⟩,⟨(R u7 Z1137 7),Z5426,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6406,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z6993 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z493,Z4462,(R Z7591 u28 28),Z493⟩,⟨Z1381,Z5561,Z1381,Z1381⟩,⟨(R (R Z2294 u76 76) u106 106),Z6739,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3375,Z7086,Z3375,Z3375⟩⟩,⟨⟨Z702,Z4665,(R Z7721 u116 116),Z702⟩,⟨(R Z1603 u79 79),Z5692,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2484,Z6815,Z2484,Z2484⟩,⟨Z3612,Z7189,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7347,(R u65 Z62 65)⟩,⟨(R u20 Z982 20),(R Z5213 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨Z2842,Z6911,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4340,Z7508,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5463 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z6546 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7020 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4522 u102 102),Z7614,(R u12 Z561 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5607 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2342 u125 125),Z6757,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3434,Z7107,Z3434,Z3434⟩⟩,⟨⟨Z773,(R Z4926 u102 102),(R Z7749 u28 28),Z773⟩,⟨Z1644,(R (R Z5724 u102 102) u107 107),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6839 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3645,(R Z7213 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R Z7409 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),Z5252,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1853,(R Z6062 u28 28),Z1853,Z1853⟩,⟨(R u117 Z2863 117),Z6938,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4379 u102 102),Z7534,(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5489,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2095 57),Z6639,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),(R Z7043 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4568 u42 42) u106 106),(R Z7646 u28 28),(R Z646 u79 79)⟩,⟨(R Z1496 u125 125),Z5636,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z6779,Z2401,Z2401⟩,⟨Z3509,Z7137,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z825 1),Z4979,Z7771,(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R (R (R Z5760 u42 42) u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6858,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3719,Z7242,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7270 u116 116),(R u1 Z15 1)⟩,⟨(R u26 Z882 26),(R Z5011 u102 102),Z7824,(R u26 Z882 26)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5796 u107 107),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2662 u116 116),Z6880,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4214 u42 42) u106 106),(R Z7450 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨Z1925,Z6334,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6975,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4429 u42 42) u106 106),Z7572,(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5542 u42 42) u106 106) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2251 12),Z6723,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7073,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z685,Z4623,(R Z7703 u116 116),Z685⟩,⟨Z1580,(R Z5672 u107 107),Z1580,Z1580⟩,⟨(R (R Z2453 u79 79) u107 107),Z6802,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3570,Z7162,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7299,(R u65 Z32 65)⟩,⟨Z961,Z5037,Z961,Z961⟩,⟨(R Z1817 u107 107),Z5837,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4315,(R Z7491 u28 28),(R Z298 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5433 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z6435,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4474 u42 42) u106 106),(R (R Z7595 u28 28) u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨Z1387,Z5576,Z1387,Z1387⟩,⟨Z2318,Z6743,Z2318,Z2318⟩,⟨Z3382,Z7090,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4671,(R Z7734 u28 28),(R u7 Z710 7)⟩,⟨Z1614,Z5700,Z1614,Z1614⟩,⟨Z2491,Z6821,Z2491,Z2491⟩,⟨Z3616,Z7196,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,Z7364,(R u65 Z66 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5225 u42 42) u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1833,Z5982,Z1833,Z1833⟩,⟨(R Z2850 u56 56),Z6920,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4350,Z7516,(R u7 Z335 7)⟩,⟨(R u20 Z1199 20),(R (R Z5467 u42 42) u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2052,(R (R Z6562 u28 28) u116 116),Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7024,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4531 u102 102),Z7619,(R (R u12 Z571 12) u28 28)⟩,⟨Z1461,(R (R Z5611 u42 42) u106 106),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z6761,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3447,Z7121,Z3447,Z3447⟩⟩,⟨⟨Z799,Z4931,(R Z7753 u28 28),Z799⟩,⟨(R Z1655 u128 128),(R Z5732 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2547 121),(R Z6843 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,Z7219,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4079 u102 102),Z7416,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1076,(R Z5260 u102 102),Z1076,Z1076⟩,⟨Z1862,Z6114,Z1862,Z1862⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6946,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4384 u42 42) u106 106),Z7539,(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),Z5502,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6670,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z7050,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,(R (R Z4582 u42 42) u106 106),Z7654,Z652⟩,⟨(R u126 Z1530 126),Z5646,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2407,Z6784,Z2407,Z2407⟩,⟨Z3519,Z7141,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),Z4986,Z7778,(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5766 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,⟨Z3737,(R Z7248 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,Z7278,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5015 u42 42) u106 106),(R Z7830 u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨Z1779,(R Z5802 u107 107),Z1779,Z1779⟩,⟨Z2668,Z6884,Z2668,Z2668⟩⟩,⟨⟨Z267,Z4221,Z7461,Z267⟩,⟨(R Z1124 u118 118),Z5302,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1936,(R Z6362 u28 28),Z1936,Z1936⟩,⟨(R u121 Z2956 121),Z6979,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4434 u107 107),Z7582,(R u26 (R u12 Z452 12) 26)⟩,⟨Z1372,(R (R Z5546 u42 42) u106 106),Z1372,Z1372⟩,⟨(R u12 Z2261 12),Z6728,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3326,Z7077,Z3326,Z3326⟩⟩,⟨⟨Z690,Z4642,Z7708,Z690⟩,⟨Z1586,(R Z5678 u107 107),Z1586,Z1586⟩,⟨Z2463,Z6807,Z2463,Z2463⟩,⟨Z3579,(R Z7168 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7309,(R u1 Z36 1)⟩,⟨(R Z968 u84 84),Z5046,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1821,Z5846,Z1821,Z1821⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6900,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4327 u102 102),Z7496,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z6494 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R Z7007 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4484,Z7599,(R u12 Z547 12)⟩,⟨Z1391,(R (R Z5588 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2325,Z6748,Z2325,Z2325⟩,⟨Z3388,Z7094,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4691,(R Z7738 u28 28),(R u7 Z719 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5710 u42 42) u102 102) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2501 u128 128),(R Z6829 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3620,Z7202,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,Z7384,(R u65 Z70 65)⟩,⟨Z1023,(R Z5236 u102 102),Z1023,Z1023⟩,⟨Z1837,Z5998,Z1837,Z1837⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6925,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4366,(R Z7523 u28 28),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5475 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),Z6587,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7035,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z620,(R (R (R Z4556 u42 42) u106 106) u107 107),Z7624,Z620⟩,⟨(R Z1472 u30 30),(R Z5619 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z6767,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,(R Z7128 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4960,(R Z7760 u28 28),(R (R Z806 u76 76) u79 79)⟩,⟨Z1659,(R Z5741 u102 102),Z1659,Z1659⟩,⟨Z2560,Z6848,Z2560,Z2560⟩,⟨Z3668,Z7223,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4086 u107 107),Z7420,(R Z189 u76 76)⟩,⟨Z1083,(R (R Z5270 u42 42) u106 106),Z1083,Z1083⟩,⟨(R Z1868 u116 116),Z6155,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6953,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z386,Z4394,Z7547,Z386⟩,⟨(R u121 Z1280 121),(R (R Z5511 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6691,Z2198,Z2198⟩,⟨Z3211,Z7056,Z3211,Z3211⟩⟩,⟨⟨Z663,(R (R Z4587 u42 42) u106 106),Z7674,Z663⟩,⟨(R u126 Z1542 126),(R Z5655 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z6788,Z2423,Z2423⟩,⟨Z3525,Z7147,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4992 u42 42) u106 106),(R Z7785 u116 116),(R u65 Z851 65)⟩,⟨Z1724,(R (R Z5772 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2626,(R Z6867 u116 116),Z2626,Z2626⟩,⟨Z3754,(R Z7253 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3822,(R Z7285 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5021 u107 107),(R Z7844 u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,(R Z5816 u107 107),Z1791,Z1791⟩,⟨(R u20 Z2675 20),Z6888,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z272,Z4230,Z7474,Z272⟩,⟨(R Z1128 u118 118),(R (R Z5421 u42 42) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,Z6387,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6983,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4446,(R Z7586 u116 116),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1376,(R Z5553 u107 107),Z1376,Z1376⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6734,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩,⟨⟨Z696,Z4648,Z7714,Z696⟩,⟨Z1594,Z5685,Z1594,Z1594⟩,⟨(R Z2479 u64 64),Z6811,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3596,Z7180,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7326,(R u1 Z42 1)⟩,⟨(R u20 Z974 20),Z5209,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R u62 Z2789 62),Z6905,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4334 u107 107),Z7501,(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5453,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6526 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z7014 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4510,Z7606,(R u12 Z553 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5597,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2332,Z6752,Z2332,Z2332⟩,⟨Z3428,Z7101,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4708,(R Z7743 u28 28),(R u7 Z725 7)⟩,⟨Z1637,(R (R (R Z5716 u42 42) u102 102) u106 106),Z1637,Z1637⟩,⟨(R Z2506 u128 128),Z6834,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3635,Z7206,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4063,Z7398,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5247 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1846,Z6014,Z1846,Z1846⟩,⟨(R u120 Z2858 120),Z6931,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4372,(R (R Z7529 u28 28) u116 116),(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),Z5482,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2075 120),Z6615,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7039,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4562 u42 42) u106 106),Z7631,Z631⟩,⟨Z1484,Z5627,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z6772,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z7132 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z4970 u107 107),(R Z7765 u28 28),Z811⟩,⟨Z1680,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1680,Z1680⟩,⟨(R Z2582 u58 58),Z6853,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3690,Z7232,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4114,Z7438,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5276 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,Z6210,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6962,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4402,(R Z7555 u116 116),(R u1 Z398 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5516,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,⟨(R Z3234 u64 64),Z7061,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4594 u107 107),(R Z7692 u28 28),(R Z675 u30 30)⟩,⟨Z1557,(R Z5662 u102 102),Z1557,Z1557⟩,⟨Z2429,Z6793,Z2429,Z2429⟩,⟨Z3534,Z7153,Z3534,Z3534⟩⟩,⟨⟨Z864,Z4997,Z7798,Z864⟩,⟨(R Z1738 u42 42),(R (R Z5778 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2635,Z6871,Z2635,Z2635⟩,⟨Z3759,Z7259,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3775,Z7265,(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R Z5005 u102 102),(R Z7810 u116 116),(R u20 Z877 20)⟩,⟨(R Z1761 u102 102),(R Z5791 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,(R Z6876 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R Z7447 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z6279,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),Z6970,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4419,(R Z7564 u116 116),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5531,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6719,Z2248,Z2248⟩,⟨(R (R Z3258 u125 125) u128 128),Z7070,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z682,(R Z4614 u107 107),Z7699,Z682⟩,⟨Z1577,(R (R Z5667 u42 42) u106 106),Z1577,Z1577⟩,⟨(R (R Z2450 u79 79) u107 107),Z6799,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3566,Z7159,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7295,(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z5031,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1814,Z5826,Z1814,Z1814⟩,⟨(R u20 Z2686 20),Z6893,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z295 u102 102),Z4250,(R Z7486 u116 116),(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),Z5430,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z6995 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4464,(R Z7592 u28 28),(R u12 Z500 12)⟩,⟨Z1384,Z5564,Z1384,Z1384⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨Z3376,Z7087,Z3376,Z3376⟩⟩,⟨⟨Z703,Z4666,(R Z7725 u116 116),Z703⟩,⟨(R Z1604 u79 79),Z5693,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2485,(R Z6816 u116 116),Z2485,Z2485⟩,⟨Z3613,Z7191,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z7356 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z983 20),Z5215,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1830,Z5966,Z1830,Z1830⟩,⟨Z2843,Z6912,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),Z4342,(R Z7512 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5464 u42 42) u106 106) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z6550 u28 28),Z2030,Z2030⟩,⟨(R Z3069 u107 107),Z7021,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4523 u102 102),Z7615,(R u12 Z564 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5608 u42 42) u106 106) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z6758,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3437,(R Z7108 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z774,(R (R Z4927 u42 42) u106 106),(R Z7750 u28 28),Z774⟩,⟨Z1646,(R Z5725 u102 102),Z1646,Z1646⟩,⟨(R u121 Z2541 121),(R Z6840 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z7216,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,Z7410,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),Z5253,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1855,Z6066,Z1855,Z1855⟩,⟨(R u117 Z2865 117),Z6939,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4380 u102 102),Z7535,(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),(R Z6646 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3182 62),Z7044,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4570 u42 42) u106 106),(R Z7647 u28 28),(R Z647 u79 79)⟩,⟨(R Z1497 u125 125),Z5637,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,Z6780,Z2402,Z2402⟩,⟨Z3512,Z7138,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4981 u42 42) u106 106),(R Z7774 u116 116),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R (R Z5761 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6859,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3722,Z7244,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,Z7273,(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z5012 u42 42) u106 106) u107 107),(R Z7825 u116 116),Z897⟩,⟨Z1765,(R Z5797 u107 107),Z1765,Z1765⟩,⟨(R Z2663 u116 116),(R Z6881 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4215 u42 42) u106 106),(R (R Z7451 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨Z1927,Z6338,Z1927,Z1927⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4430 u42 42) u106 106),(R Z7578 u28 28),(R u65 Z431 65)⟩,⟨Z1368,(R (R Z5543 u42 42) u106 106),Z1368,Z1368⟩,⟨(R u12 Z2252 12),Z6724,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3263 u125 125),Z7074,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z686,Z4624,Z7705,Z686⟩,⟨Z1581,(R Z5673 u107 107),Z1581,Z1581⟩,⟨Z2454,Z6803,Z2454,Z2454⟩,⟨Z3572,Z7163,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7300,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5040,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u117 Z2761 117),Z6897,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4316,Z7492,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5434 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z6442 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z7002,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4476 u42 42) u106 106),(R Z7596 u28 28),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1388,Z5580,Z1388,Z1388⟩,⟨Z2319,Z6744,Z2319,Z2319⟩,⟨Z3384,Z7091,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z4672,(R Z7735 u28 28),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5701,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z6823,Z2493,Z2493⟩,⟨Z3617,Z7198,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z7367,(R u65 Z67 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5227,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1834,Z5986,Z1834,Z1834⟩,⟨(R Z2851 u53 53),(R Z6922 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),Z4352,Z7518,(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R (R Z5468 u42 42) u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2053 u56 56),(R (R Z6563 u28 28) u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7025 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4546 u102 102),Z7620,(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1469 u30 30),(R (R Z5612 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,(R Z6762 u116 116),Z2348,Z2348⟩,⟨Z3449,Z7122,Z3449,Z3449⟩⟩,⟨⟨Z800,(R (R Z4956 u42 42) u106 106),(R Z7754 u28 28),Z800⟩,⟨(R Z1656 u128 128),(R Z5736 u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2548 121),(R Z6844 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7220,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4082 u42 42) u106 106),Z7417,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1077,(R Z5267 u102 102),Z1077,Z1077⟩,⟨(R Z1865 u116 116),Z6115,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6948,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4386 u107 107),Z7541,(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5508,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6674,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R Z7051 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,(R (R Z4583 u42 42) u106 106),Z7661,Z653⟩,⟨(R u126 Z1535 126),Z5652,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2409,Z6785,Z2409,Z2409⟩,⟨Z3521,(R Z7143 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z4989,(R Z7780 u116 116),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R (R Z5767 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6864,Z2619,Z2619⟩,⟨Z3739,(R Z7250 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7279,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z5016 u42 42) u106 106),Z7831,(R Z913 u84 84)⟩,⟨Z1787,(R Z5805 u107 107),Z1787,Z1787⟩,⟨Z2669,Z6885,Z2669,Z2669⟩⟩,⟨⟨Z268,Z4223,(R Z7466 u116 116),Z268⟩,⟨(R Z1125 u118 118),Z5418,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1937,Z6366,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z6980 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4435 u107 107),Z7583,(R u26 (R u12 Z454 12) 26)⟩,⟨Z1373,(R (R Z5549 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u12 Z2262 12),(R Z6729 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3328,Z7078,Z3328,Z3328⟩⟩,⟨⟨Z691,Z4644,(R Z7710 u116 116),Z691⟩,⟨Z1588,(R Z5679 u107 107),Z1588,Z1588⟩,⟨Z2472,(R Z6808 u28 28),Z2472,Z2472⟩,⟨Z3589,(R Z7170 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7314,(R u1 Z38 1)⟩,⟨Z969,Z5049,Z969,Z969⟩,⟨Z1822,Z5852,Z1822,Z1822⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6901,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4330 u42 42) u106 106),Z7497,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5444 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z6511,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z7009,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4486,Z7600,(R u12 Z548 12)⟩,⟨Z1392,(R Z5589 u107 107),Z1392,Z1392⟩,⟨Z2326,Z6749,Z2326,Z2326⟩,⟨Z3390,Z7096,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4692,(R (R Z7739 u28 28) u116 116),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5711 u42 42) u102 102) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z6830,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3627,Z7203,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z7385,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z5237 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1838,Z6002,Z1838,Z1838⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6926,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4367,(R Z7524 u28 28),(R u7 Z340 7)⟩,⟨Z1222,(R Z5476 u107 107),Z1222,Z1222⟩,⟨(R u120 Z2064 120),Z6602,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7036 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z621,(R (R Z4558 u42 42) u106 106),(R Z7625 u116 116),Z621⟩,⟨Z1475,(R Z5624 u107 107),Z1475,Z1475⟩,⟨(R u62 Z2362 62),Z6768,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,(R Z7129 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4967,(R (R Z7761 u28 28) u116 116),(R (R Z807 u76 76) u79 79)⟩,⟨(R u1 Z1663 1),(R Z5742 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,Z6849,Z2572,Z2572⟩,⟨Z3670,Z7224,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4087 u107 107),(R Z7421 u116 116),(R Z190 u84 84)⟩,⟨Z1086,(R (R Z5271 u42 42) u106 106),Z1086,Z1086⟩,⟨(R Z1869 u116 116),(R Z6162 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2938 57),Z6955,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,Z4396,Z7548,Z387⟩,⟨(R Z1282 u90 90),(R Z5512 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2207,(R Z6694 u116 116),Z2207,Z2207⟩,⟨Z3231,(R Z7058 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z665,(R Z4590 u107 107),(R Z7676 u116 116),Z665⟩,⟨(R u126 Z1546 126),(R Z5656 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,Z6789,Z2425,Z2425⟩,⟨Z3528,Z7148,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z853 65),(R Z4993 u107 107),(R Z7789 u116 116),(R u65 Z853 65)⟩,⟨(R Z1734 u42 42),(R (R Z5773 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2631,Z6868,Z2631,Z2631⟩,⟨Z3756,(R Z7254 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7287,(R u65 Z25 65)⟩,⟨Z917,(R Z5023 u107 107),(R Z7846 u116 116),Z917⟩,⟨Z1792,Z5817,Z1792,Z1792⟩,⟨(R u20 Z2676 20),Z6889,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z285,Z4231,(R Z7477 u116 116),Z285⟩,⟨Z1129,(R Z5422 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z6390,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6986,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4448,(R Z7588 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1377,(R Z5558 u107 107),Z1377,Z1377⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6735,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨Z699,Z4650,(R Z7716 u116 116),Z699⟩,⟨Z1597,Z5686,Z1597,Z1597⟩,⟨(R Z2480 u64 64),Z6812,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3608,Z7182,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,Z7336,(R u1 Z43 1)⟩,⟨(R u20 Z976 20),Z5210,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1826,Z5939,Z1826,Z1826⟩,⟨(R u62 Z2790 62),Z6906,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4335 u107 107),(R Z7502 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z6534 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7016,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4515 u42 42) u102 102) u106 106),Z7608,(R u12 Z555 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5598 u42 42) u102 102) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2334,Z6753,Z2334,Z2334⟩,⟨Z3430,Z7103,Z3430,Z3430⟩⟩,⟨⟨Z758,Z4730,(R Z7744 u28 28),Z758⟩,⟨Z1638,(R (R Z5717 u102 102) u107 107),Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z6835,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7209,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,Z7402,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5248 u42 42) u106 106),Z1051,Z1051⟩,⟨Z1848,(R Z6022 u116 116),Z1848,Z1848⟩,⟨(R u120 Z2859 120),Z6934,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4375,Z7531,(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5483,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2076 120),(R Z6622 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7040,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4564 u42 42) u106 106),(R Z7633 u28 28),Z632⟩,⟨Z1485,Z5630,Z1485,Z1485⟩,⟨(R u126 Z2384 126),Z6773,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,(R Z7133 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),Z4971,(R (R Z7766 u28 28) u116 116),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u58 58),(R Z6854 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,Z7235,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,Z4118,Z7440,Z194⟩,⟨(R Z1098 u30 30),(R Z5277 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),(R Z6226 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2942 57),Z6964,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4404,(R Z7559 u116 116),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5521 u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6714,Z2213,Z2213⟩,⟨Z3254,Z7062,Z3254,Z3254⟩⟩,⟨⟨(R Z676 u30 30),(R Z4595 u107 107),(R Z7693 u28 28),(R Z676 u30 30)⟩,⟨Z1560,(R (R (R Z5663 u42 42) u106 106) u107 107),Z1560,Z1560⟩,⟨Z2430,Z6794,Z2430,Z2430⟩,⟨Z3546,Z7154,Z3546,Z3546⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5001,Z7799,(R u26 (R u20 Z866 20) 26)⟩,⟨Z1741,(R (R Z5781 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2637,(R Z6872 u116 116),Z2637,Z2637⟩,⟨Z3760,Z7260,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36958 ok36958)
