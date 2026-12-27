import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33357 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 8781623064364780814404) (lf 155653)) (node (lf 8633913991695816810634) (lf 13690830872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385855918090) (lf 7379562422871689527354) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498250) (lf 114361558278224) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 24740152582149) (lf 85771235524636) (lf 24740152582149) (lf 24740152582149)) (node (lf 12886352046) (lf 1116992771199516712) (lf 12886352046) (lf 12886352046)) (node (lf 101553310987325458780586000) (lf 8486457149184428113996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 8560036922513145774088) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 954863185889493046) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 7527091331768779194412) (lf 12953559227) (lf 12953559227)) (node (lf 52232909905947) (lf 1103478674856214536) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 7674593214670058078230) (lf 3195139) (lf 3195139))) (node (node (lf 6644097059) (lf 1053965467436007520) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 1117002666804314164) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1103509462390210586) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 8781442903887011250214) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 819740897712603164) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 123157785346106) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 1130534361105285182) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 102263909990440) (lf 253969) (lf 253969)) (node (lf 169332575739954) (lf 981894675969933352) (lf 169332575739954) (lf 169332575739954)) (node (lf 1794259) (lf 128656551526476) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 1044936277747367944) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 1008908580441292858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372719) (lf 105564659515436) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853149) (lf 1130485979237498892) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765))) (node (node (lf 88253503491431971867082756) (lf 16644137080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 1053965465221333044) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 1130525563267301412) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7674638261661448142890) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1116978477548732444) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 8634058116775067467840) (lf 121510062301325) (lf 121510062301325)) (node (lf 1076488969238724782) (lf 1103512764549021776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436219409) (lf 918828891312324652) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 119853479051304) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352151) (lf 126458467762266) (lf 14564352151) (lf 14564352151)) (node (lf 9445854497302812360888) (lf 8560262102494514708488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861581) (lf 981894675969933323) (lf 12684861581) (lf 12684861581)) (node (lf 106115691421873) (lf 9150566939844758159404) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321423) (lf 1130525561656688652) (lf 15101321423) (lf 15101321423)) (node (lf 3326231) (lf 7674593222366639472676) (lf 3326231) (lf 3326231))) (node (node (lf 100067236438178) (lf 1116987273641295896) (lf 100067236438178) (lf 100067236438178)) (node (lf 57730333810761) (lf 105565330604086) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 1130531060959739942) (lf 8121032805) (lf 8121032805)) (node (lf 3195205) (lf 7969876242132420296752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014209030) (lf 3441021) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 11543085096) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7231817306008113594376) (lf 974899) (lf 974899))) (node (node (lf 14228275332) (lf 109955995041803) (lf 14228275332) (lf 14228275332)) (node (lf 1531963) (lf 1117021358502264872) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 136354877866086) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056381) (lf 8560054939110678544396) (lf 2056381) (lf 2056381))) (node (node (lf 12819095703) (lf 1053958868151468043) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1008906378532012084) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 1130534358420930582) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 855785095276511268) (lf 3309861) (lf 3309861))) (node (node (lf 1400875) (lf 1116994970222805016) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8634058111277509328950) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907208) (lf 134702523875376) (lf 16644907208) (lf 16644907208)) (node (lf 3178833) (lf 972891881070067792) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548871) (lf 3277151) (lf 8781623070961850581072) (lf 548871)) (node (lf 26941055131685) (lf 119853479051288) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206375243971) (lf 9150449853951027707962) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444022773874507946) (lf 138003608961118) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 80999653353768227677749252) (lf 954848888546885643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 102261292744744) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1008918473428697164) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 7674611221371986198536) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 1008906381418037302) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 9150404810258172526636) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844703002650) (lf 1130507969201946632) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260675) (lf 855785094336987158) (lf 3260675) (lf 3260675))) (node (node (lf 15235063971) (lf 128649974808587) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 1035940071326974004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 1130494776941264932) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 1116978477548339228) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 12483067962) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 1103509465208782916) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 128649974317067) (lf 1302667) (lf 1302667)) (node (lf 34638307680279) (lf 13422362664) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 19059154970) (lf 1053944574500093963) (lf 19059154970) (lf 19059154970)) (node (lf 864796144299327662) (lf 8043699245025388494892) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 1130493675819008012) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 936849887898239002) (lf 3293453) (lf 3293453))) (node (node (lf 94569074278532) (lf 105557411561496) (lf 94569074278532) (lf 94569074278532)) (node (lf 1892553) (lf 819252) (lf 1892553) (lf 1892553)) (node (lf 15504007335) (lf 1130496976098770982) (lf 15504007335) (lf 15504007335)) (node (lf 3506491) (lf 7674728333653995716650) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 94561490010152) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 1053947873035321408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944113) (lf 1130534362850115672) (lf 7449944113) (lf 7449944113))) (node (node (lf 1269907) (lf 981879286095626284) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 14630469672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1035951066443448416) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 7453160222693544607756) (lf 2056315) (lf 2056315))) (node (node (lf 4228112411) (lf 1053952271081603083) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 9150593961442522431532) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 1130493676490096662) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 7674611236765148987428) (lf 3244315) (lf 3244315))) (node (node (lf 26940786663461) (lf 116553870114840) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321028) (lf 109963377180726) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500738601) (lf 1130500274902138922) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457353) (lf 8781623053369664536624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13422895236) (lf 3383707) (lf 13422895236) (lf 13422895236)) (node (lf 8781505959783715651750) (lf 116553870114856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 119860189937736) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 119856096297012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 837764092583641132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 138001460928574) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 855785093665898508) (lf 2007277) (lf 2007277))) (node (node (lf 15101075615) (lf 14227767307) (lf 15101075615) (lf 15101075615)) (node (lf 1614019) (lf 102261292744756) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 765696607303057434) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260711) (lf 7674701308757696561188) (lf 3260711) (lf 3260711))) (node (node (lf 90068884532267569981440010) (lf 1116998268757737496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 8486511180285328752694) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076801067) (lf 1130511270421233712) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375445) (lf 1071975470918910040) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 15033171992) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043708269824413548682) (lf 109963645616186) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 138004682702958) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 85768618082315) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959840787) (lf 918839882200645672) (lf 3959840787) (lf 3959840787)) (node (lf 123159329751240) (lf 1035940071327170636) (lf 123159329751240) (lf 123159329751240)) (node (lf 958565) (lf 7674638242969750470664) (lf 958565) (lf 958565))) (node (node (lf 102814874558611) (lf 1116992772475125814) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 837764095402262572) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1103496267042521096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7674755344256643710998) (lf 3482023) (lf 3482023))) (node (node (lf 12013887651) (lf 819211) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 116554944118836) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 1130500274499485732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 9150422815860589019164) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 136351925076026) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 1103509465611436106) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 94567328546860) (lf 1695903) (lf 1695903)) (node (lf 65425170161687) (lf 112156897542184) (lf 65425170161687) (lf 65425170161687)) (node (lf 1531287650685304900) (lf 14227898452) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1693419988264583272) (lf 8781532959386884407304) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286299) (lf 12482723851) (lf 1286299) (lf 1286299)) (node (lf 860289795624386718) (lf 9150503889449974857772) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034767) (lf 1130500272888872972) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 8560172040397571784730) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 94561490010136) (lf 1368103) (lf 1368103)) (node (lf 126457663258818) (lf 16643981364) (lf 126457663258818) (lf 126457663258818)) (node (lf 1908841) (lf 138001058676774) (lf 1908841) (lf 1908841)) (node (lf 3309887) (lf 909828291610361904) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 900814488306286632) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 126456722931776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 1130534363923857512) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013723795) (lf 1053936877918584843) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1117015860944044072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 828747003226963980) (lf 2056427) (lf 2056427))) (node (node (lf 6375858207) (lf 981896878281670732) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 1116987273641754668) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818520) (lf 101165137092630) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375389) (lf 7010555471708161441828) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128487) (lf 128649974415384) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012101) (lf 8486421108292781178934) (lf 15638012101) (lf 15638012101)) (node (lf 7047028777) (lf 1130511270018580522) (lf 7047028777) (lf 7047028777)) (node (lf 3293515) (lf 1044939579503476798) (lf 3293515) (lf 3293515)))) (node (node (node (lf 221195) (lf 9328558104) (lf 221195) (lf 221195)) (node (lf 3288703017) (lf 136347495333928) (lf 3288703017) (lf 3288703017)) (node (lf 1827023) (lf 13422592072) (lf 1827023) (lf 1827023)) (node (lf 2023669) (lf 7969732104954111623176) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 136348770959412) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 981879282806980652) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1130480481410842632) (lf 16711950553) (lf 16711950553)) (node (lf 1941693) (lf 972878683977744396) (lf 1941693) (lf 1941693))) (node (node (lf 123158188507292) (lf 1053962166686400523) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663171) (lf 12482723892) (lf 1663171) (lf 1663171)) (node (lf 6778806339) (lf 138001058578458) (lf 6778806339) (lf 6778806339)) (node (lf 3522857) (lf 8560226089090658467876) (lf 3522857) (lf 3522857))) (node (node (lf 102815948431523) (lf 1008916274136809496) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262142083443753096) (lf 1035927976699265078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 109412288167125515646877738) (lf 1130522265537675312) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490133) (lf 7674755369545411149892) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 819224) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8634058124478159274122) (lf 112162668904506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 892973) (lf 1130522266477199422) (lf 892973) (lf 892973))) (node (node (lf 918820095354028164) (lf 10469212171) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550824099) (lf 1116998268757737512) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 8634112166567665778764) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 882806691161735176) (lf 2007253) (lf 2007253))) (node (node (lf 120409073868947) (lf 918836587893719098) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 7822284272944942678060) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224362949183415074970) (lf 1103509461182251016) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 828752501724708890) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 1117021358502264843) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965122) (lf 1053962166686400564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13208400238713586335782) (lf 1103489671851704356) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3522869) (lf 8560226090190170095654) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122437) (lf 3408241) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486540) (lf 109961632350236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 918839883811356736) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1130522267685158992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473613) (lf 837764098019508268) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 116554944118824) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368581) (lf 8634085152666482901082) (lf 14564368581) (lf 14564368581)) (node (lf 141303956185273) (lf 7969930263337716285448) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361549) (lf 12885426187) (lf 10537361549) (lf 10537361549)) (node (lf 21475369022) (lf 8634031084182186917932) (lf 21475369022) (lf 21475369022)) (node (lf 1576312102422429726) (lf 909804098797781004) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211543) (lf 6272640672762163413028) (lf 3211543) (lf 3211543))) (node (node (lf 88859811084653856798556166) (lf 981879282806915096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 8633913996089433210934) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032807) (lf 1130517866820010022) (lf 8121032807) (lf 8121032807)) (node (lf 3473729) (lf 1044936280431722544) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819243183) (lf 94564711235624) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 7822338331533634011208) (lf 6376005711) (lf 6376005711)) (node (lf 1657384043480219696) (lf 7969624018563054534664) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14295474309) (lf 11543085067) (lf 14295474309) (lf 14295474309)) (node (lf 136352328261814) (lf 136347495727144) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 1117021358502264932) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915397509228) (lf 8560027917512914272268) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1826975) (lf 981901273039798283) (lf 1826975) (lf 1826975)) (node (lf 141300197695665) (lf 136350985551916) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321433) (lf 1130517865746268182) (lf 15101321433) (lf 15101321433)) (node (lf 3490077) (lf 7969786163542802956324) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 1053942375476805656) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399305) (lf 8634031089679745056822) (lf 14027399305) (lf 14027399305)) (node (lf 16644907238) (lf 1130525563669954602) (lf 16644907238) (lf 16644907238)) (node (lf 3440973) (lf 999906881764573252) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1269899) (lf 128652189450264) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 1008906378532012072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 128656283091016) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 153937533673480) (lf 837769595577647158) (lf 153937533673480) (lf 153937533673480)) (node (lf 9224227824150620029082) (lf 1053936877918650412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762026697) (lf 1130493675550572552) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018049) (lf 6272631657866327261206) (lf 17249018049) (lf 17249018049))) (node (node (lf 2617548835) (lf 14630469643) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 918844280247222324) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715))) (node (node (lf 129205167055019) (lf 954875276826345496) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 8634112154473037873206) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900137643) (lf 1103512762401538096) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359067) (lf 8191291225207982391364) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8560289157077627813956) (lf 286725)) (node (lf 8633913990596238000266) (lf 116554944118808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 864793389747929146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498218) (lf 114361558327376) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 24740957921293) (lf 819740903416971292) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886352044) (lf 12214255656) (lf 12886352044) (lf 12886352044)) (node (lf 114912858317001) (lf 9150539935839179931724) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 981884780365135883) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 7822239236948668891180) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1130500272620437512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 8781397859094644441110) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 1117015860944044043) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 13422362676) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 1130531060154433562) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 981870486713860124) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1035930175722520634) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 1130514570298343492) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 112155286634507) (lf 647185) (lf 647185)) (node (lf 169332575739940) (lf 109957874253864) (lf 169332575739940) (lf 169332575739940)) (node (lf 1728707) (lf 136353133035596) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 1071957875511640072) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 102261292744715) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 7822320301741961707564) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 693631316683603980) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 7674638252865355120666) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 10469212184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954875284611965060) (lf 15033172020) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577798375) (lf 1103509463061299236) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8560081977201117233194) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 10469802012) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 9150566950839874437184) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 1130534362313244752) (lf 7449976913) (lf 7449976913))) (node (node (lf 1204243) (lf 954857684640038923) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1035947767908483112) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827033) (lf 9150639022727563657306) (lf 1827033) (lf 1827033)) (node (lf 9445854497302812229816) (lf 8781623031379431981064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832345229) (lf 109957874253835) (lf 14832345229) (lf 14832345229)) (node (lf 12953575613) (lf 119858310889516) (lf 12953575613) (lf 12953575613)) (node (lf 15101321375) (lf 1103509461450686476) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 7969741127546529169444) (lf 3408153) (lf 3408153))) (node (node (lf 126455515504802) (lf 11543085080) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852041) (lf 8043681236124437119030) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258185) (lf 1103512761730449446) (lf 7047258185) (lf 7047258185)) (node (lf 3227973) (lf 7969930285327948841008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122436) (lf 3473789) (lf 1122436) (lf 1122436)) (node (lf 12819226791) (lf 100059182432296) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 116561655005256) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7674539163777948139528) (lf 1007715) (lf 1007715))) (node (node (lf 116558702723204) (lf 112155286732811) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576115739) (lf 15704342568) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769369) (lf 136355146301546) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105581) (lf 828759097855049740) (lf 2105581) (lf 2105581))) (node (node (lf 14966841503) (lf 1053958870366240852) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 100062269456436) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 1130493676758532122) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 936849888569327652) (lf 3162407) (lf 3162407))) (node (node (lf 58827831877675) (lf 12482723864) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 9150566945342316298294) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 101166881923120) (lf 1925227) (lf 1925227)) (node (lf 3211601) (lf 1044949475108126800) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3293535) (lf 8560289163674697580624) (lf 286739)) (node (lf 26941055131661) (lf 1053962166686400536) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 105565599039546) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 134705745166440) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 954848892238331932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 1053944574500093992) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322191048) (lf 8486511192379956658252) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1728691) (lf 7969759126551875895304) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 100064887078966) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 100067101294636) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844702937114) (lf 1103489669972656136) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293443) (lf 936849887629803542) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 128652189450340) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 1117004865827602484) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 1130496975964553252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 972878685722574886) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 10469408796) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 8634112156672061128762) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960551) (lf 1130517869235929162) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 128652189450280) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 954875276826345512) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 7969876220142187741192) (lf 2023607) (lf 2023607))) (node (node (lf 156132597514252) (lf 1053944576715079738) (lf 156132597514252) (lf 156132597514252)) (node (lf 864796144299327646) (lf 918828888695078956) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832803997) (lf 1130494775330652172) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 972878684917268506) (lf 3326221) (lf 3326221))) (node (node (lf 11074289796) (lf 6711214104) (lf 11074289796) (lf 11074289796)) (node (lf 1695939) (lf 1117019159478976564) (lf 1695939) (lf 1695939)) (node (lf 16040911015) (lf 1103478676869480486) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 7969876238833885413418) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 819749693805658152) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 1116998268758032448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 1103509466953613406) (lf 7449747505) (lf 7449747505))) (node (node (lf 1466515) (lf 1008900880973791243) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925142) (lf 123152013983784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 1117015860944076896) (lf 1728663) (lf 1728663)) (node (lf 1007723) (lf 7674521151578461880332) (lf 1007723) (lf 1007723))) (node (node (lf 6375596059) (lf 13422362635) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 123156845821996) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7969759141945038684196) (lf 3277083) (lf 3277083))) (node (node (lf 22542605918217) (lf 119852807651352) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 8043699250522946633782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731139051561) (lf 101166479269930) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162443) (lf 882809992917844030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1638537) (lf 100064886702087) (lf 1638537) (lf 1638537)) (node (lf 1450033) (lf 119852807651368) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 9150593976835685220424) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 828752500516749320) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 123154631229492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 864785690750517292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 138002266234954) (lf 14564368585) (lf 14564368585)) (node (lf 2007261) (lf 882806691430170636) (lf 2007261) (lf 2007261))) (node (node (lf 15101075613) (lf 14228217940) (lf 15101075613) (lf 15101075613)) (node (lf 13624713411) (lf 1035930175722176564) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7674728330355460833316) (lf 3309863) (lf 3309863))) (node (node (lf 96218878664867) (lf 12885426200) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311039013001) (lf 8634085132875273601078) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076604459) (lf 1130514568956166192) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 1044957171689521246) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 126450683117592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 8043699252721969889338) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742765) (lf 1130511271360757822) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 85771235917852) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 954868679756480552) (lf 12550856883) (lf 12550856883)) (node (lf 123159329734856) (lf 1053954470105088076) (lf 123159329734856) (lf 123159329734856)) (node (lf 958549) (lf 7969786148149640167432) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 12214255627) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935570990) (lf 8633913990591875072044) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9224371956933029675210) (lf 1130517864806744072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 7969930271034297679894) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 1138788) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 1035944469373550644) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808365607) (lf 134702523777060) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424565) (lf 7674728331454972461094) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 864776897073512476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 9150485886046581620800) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411994831) (lf 1130531063375659082) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 819749699509993516) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 1035940071326973992) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287650886656068) (lf 126458065109076) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 1693419988264583256) (lf 7674755336560062316552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537361549) (lf 12483387450) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 112161729380396) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 138001058463756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 7674755346455666966554) (lf 3260687) (lf 3260687))) (node (node (lf 56628540153895) (lf 864785690750451736) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 7084387493895012302902) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 1130507971215212582) (lf 7047274597) (lf 7047274597)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449600047) (lf 954857684640038952) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 9150639008433912496192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 7231754255613330292744) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12013756563) (lf 1053936880133685292) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 15033172008) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332425) (lf 1053968763756265572) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 7453178237092054122508) (lf 2056411) (lf 2056411))) (node (node (lf 1302683) (lf 112159514984524) (lf 1302683) (lf 1302683)) (node (lf 12953559225) (lf 11543543852) (lf 12953559225) (lf 12953559225)) (node (lf 193520556769360) (lf 138001058545686) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 7231916400593078714404) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 426008) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 8633995060882726027318) (lf 13490495625) (lf 13490495625)) (node (lf 66527500509225) (lf 1130514568553513002) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342667) (lf 909834889216999492) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 116557561364504) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 426024) (lf 4362477613) (lf 4362477613)) (node (lf 1958095) (lf 9150620998433449492552) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 8560027915313891016712) (lf 2007267) (lf 2007267))) (node (node (lf 12282224791) (lf 425995) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 1008900880973856812) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1130485978969063432) (lf 16711885001) (lf 16711885001)) (node (lf 1810621) (lf 1044936278015803404) (lf 1810621) (lf 1810621))) (node (node (lf 15033958558) (lf 1053962168901124186) (lf 15033958558) (lf 15033958558)) (node (lf 1728707) (lf 105559827677236) (lf 1728707) (lf 1728707)) (node (lf 7181492323) (lf 1130507970409906202) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 8560262117887677497380) (lf 3162411) (lf 3162411))) (node (node (lf 129204227498147) (lf 109957874253848) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 1053942375477182518) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 1130525564072607792) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539285) (lf 7969903274725300846660) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1117021358502264856) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 116560715481146) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1130525565012131902) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 94560953106443) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 12885426216) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 9150621000632472748108) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495))) (node (node (lf 6862900449933387776138) (lf 954865381221548043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 8043645201829859950636) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 1130531058946473992) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681))) (node (node (lf 55528357437477) (lf 1117021359777448042) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 1117012562409111604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257891) (lf 1130514568150859812) (lf 15638257891) (lf 15638257891)) (node (lf 3359031) (lf 8560262118987189125158) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 9150503900445091135552) (lf 121509793849485) (lf 121509793849485)) (node (lf 1076488969238724782) (lf 1130525566220091472) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5435957261) (lf 864785690750451723) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1117009263874179112) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 1117012562409193562) (lf 14832804037) (lf 14832804037)) (node (lf 141303956054201) (lf 8191291192222633558024) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1286285) (lf 12886040640) (lf 1286285) (lf 1286285)) (node (lf 175926223028272) (lf 9150539918246993887276) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 1130514566540247052) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 6494001601647080685604) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952419553286) (lf 1008900880973791256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745221) (lf 102266795671606) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274569) (lf 1130522264866586662) (lf 7047274569) (lf 7047274569)) (node (lf 3506497) (lf 1071957878195994672) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 1035922479140667432) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 8265060189303468556360) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 7231799291609604079624) (lf 1007735) (lf 1007735))) (node (node (lf 10470178948) (lf 100064886702132) (lf 10470178948) (lf 10470178948)) (node (lf 16644513974) (lf 819240) (lf 16644513974) (lf 16644513974)) (node (lf 48933972287513) (lf 15704342628) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105595) (lf 828753600296828940) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 1008922874092453972) (lf 10671579287) (lf 10671579287)) (node (lf 17248559289) (lf 837769590141796404) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490641) (lf 1130525562327777302) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 8191147092427720228900) (lf 3522845) (lf 3522845))) (node (node (lf 57727649128457) (lf 12214255640) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638143177) (lf 9150539923744552026166) (lf 15638143177) (lf 15638143177)) (node (lf 15638249672) (lf 1103509463463952426) (lf 15638249672) (lf 15638249672)) (node (lf 3457357) (lf 1044942878038360132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1400971) (lf 774704900767711243) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 100062269456424) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 136352864600136) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 864791188308672523) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1116987273641361452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 1103473177297993736) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 7674584207470803320854) (lf 17248821441) (lf 17248821441))) (node (node (lf 2885984291) (lf 14630871130) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 954873077803057204) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130517866014703642) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 7674638259462424887334) (lf 3309867) (lf 3309867))) (node (node (lf 129205167022243) (lf 1008918473160097816) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 126456051843126) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 1130534360165761072) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391835) (lf 8560226106682844512324) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 8560226109981379395658) (lf 548869)) (node (lf 8633913991695749628042) (lf 1035944469373550616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416455883) (lf 8486367067296275890234) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 138002669437008) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888517) (lf 900805692213133323) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466419) (lf 954865381221548072) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 116561923440716) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 828755799051681800) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 981884783653765174) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 8043600165833586163756) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 134702523547656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 15033171979) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 954875276826345524) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1130534358689366042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 882806693175001126) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 10469310492) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 1053944574500438074) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 936856482887630916) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 9328951336) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 1035937872303685672) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 119860995244116) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 7231979435594699227144) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 102263910334522) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 8633977040986658373676) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 1130488178260787212) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 882806692369694746) (lf 3244301) (lf 3244301))) (node (node (lf 94569074278532) (lf 94560953106456) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646787) (lf 126450683117620) (lf 1646787) (lf 1646787)) (node (lf 15638257831) (lf 1103512761596231716) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 972878685991010346) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 4228259887) (lf 128653330300956) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 119859653066816) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976881) (lf 1130525566756962392) (lf 7449976881) (lf 7449976881))) (node (node (lf 1812127763) (lf 954857688331354156) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 1053962166686400552) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 128657491050586) (lf 2023641) (lf 2023641)) (node (lf 9187586568371679461560) (lf 8560289124092278980616) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 109960491728968) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1008900881242652716) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 1130534357749841932) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 8560036937906308562980) (lf 3162395) (lf 3162395))) (node (node (lf 126456052375714) (lf 109955995041816) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258153) (lf 1130534359494672422) (lf 7047258153) (lf 7047258153)) (node (lf 3342661) (lf 8560226095687728234544) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13422895236) (lf 3506557) (lf 13422895236) (lf 13422895236)) (node (lf 16040452263) (lf 105557411659816) (lf 16040452263) (lf 16040452263)) (node (lf 1712335) (lf 8634058121173113978952) (lf 1712335) (lf 1712335)) (node (lf 1007699) (lf 8559982879317617229832) (lf 1007699) (lf 1007699))) (node (node (lf 14228357252) (lf 116553870114827) (lf 14228357252) (lf 14228357252)) (node (lf 34638576050203) (lf 16643981352) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 137998776573974) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105565) (lf 7674638245168773726220) (lf 2105565) (lf 2105565))) (node (node (lf 12953313437) (lf 1117009263874179083) (lf 12953313437) (lf 12953313437)) (node (lf 5570650179) (lf 12214255668) (lf 5570650179) (lf 5570650179)) (node (lf 17248821465) (lf 1130494776270176282) (lf 17248821465) (lf 17248821465)) (node (lf 3211559) (lf 972878685588357156) (lf 3211559) (lf 3211559))) (node (node (lf 90067113590792198824411146) (lf 918839882200645656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 119858981978166) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030211084331) (lf 138001058758704) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244369) (lf 1071971072872398928) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8781695128555888640080) (lf 548883)) (node (lf 24741897609229) (lf 14630469656) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8043681238323460374586) (lf 129207314800843) (lf 129207314800843)) (node (lf 893035) (lf 127555697860712) (lf 893035) (lf 893035))) (node (node (lf 81000834017446539126980612) (lf 981870486713761803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1116994970222805032) (lf 3959873587) (lf 3959873587)) (node (lf 114912791199944) (lf 9150593979034708475980) (lf 114912791199944) (lf 114912791199944)) (node (lf 9224480056518695862450) (lf 828759097586614280) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008792731) (lf 1035927979182309430) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 7527109346167288709164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696388194831515674) (lf 1130511267736879112) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 136347495727115) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 13690830900) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304034852) (lf 1103478676735262756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 100066027552796) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531337228) (lf 9150639005135377612858) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449960527) (lf 1130522267282505802) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695883) (lf 136348770959400) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 981896874993221672) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623812) (lf 1035944469373681748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2039929) (lf 8191237149027105013768) (lf 2039929) (lf 2039929))) (node (node (lf 156132597514252) (lf 1116994970222805003) (lf 156132597514252) (lf 156132597514252)) (node (lf 864796144299262110) (lf 8486421102795223040044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 1103475376589717516) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1044936278955327514) (lf 3162383) (lf 3162383))) (node (node (lf 94569074278532) (lf 136347495235608) (lf 94569074278532) (lf 94569074278532)) (node (lf 1892547) (lf 15435874356) (lf 1892547) (lf 1892547)) (node (lf 16577781927) (lf 1130500274633703462) (lf 16577781927) (lf 16577781927)) (node (lf 3244351) (lf 855785096081817648) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 837764092583575592) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 12885721152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726385) (lf 1130534363252768862) (lf 7315726385) (lf 7315726385))) (node (node (lf 1728659) (lf 1008900883859898412) (lf 1728659) (lf 1728659)) (node (lf 9076626847213796245654) (lf 1035951066443415592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826967) (lf 15033204832) (lf 1826967) (lf 1826967)) (node (lf 1007707) (lf 6051225687487578062860) (lf 1007707) (lf 1007707))) (node (node (lf 4228112407) (lf 13422911560) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 1035922479141126188) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 1130496975025029142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 8560054952304818077732) (lf 3293467) (lf 3293467))) (node (node (lf 57727112241189) (lf 123151745187864) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399365) (lf 8265060179407863906358) (lf 14027399365) (lf 14027399365)) (node (lf 8121032777) (lf 138001058709546) (lf 8121032777) (lf 8121032777)) (node (lf 3195211) (lf 936853188446388286) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 85771235328024) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 123151745187880) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 123158724870216) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7010501413119470108680) (lf 679987) (lf 679987))) (node (node (lf 10256632915856673923078) (lf 9328951348) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105016045559963) (lf 900814488306352172) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885013) (lf 138003608412254) (lf 16711885013) (lf 16711885013)) (node (lf 2007229) (lf 909828289194442764) (lf 2007229) (lf 2007229))) (node (node (lf 12886196380) (lf 1008926169741606923) (lf 12886196380) (lf 12886196380)) (node (lf 14161584323) (lf 1053944574500094004) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 7969903257133114802212) (lf 3408169) (lf 3408169))) (node (node (lf 102816082665643) (lf 918844280247222296) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035209) (lf 9150593966940080570422) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288176133265261609034) (lf 1103496269726875696) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424597) (lf 1071984267011932264) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 128649974808600) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226456714) (lf 918836585276473402) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 893029) (lf 1130514569895690302) (lf 893029) (lf 893029))) (node (node (lf 112711552966797) (lf 1053928081825431563) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 981890277923356712) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 1117004865827799116) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 8560081958509419560968) (lf 958517) (lf 958517))) (node (node (lf 120409073885339) (lf 864793387331960843) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 9150422824656682041388) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9224371956933029675162) (lf 1130522262853320712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 6272631660065350516762) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1053968765970890854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 1117009263874179124) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391780391) (lf 138001058660388) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473717) (lf 7969876236634862157862) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 105563585773596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 109964048269376) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994799) (lf 1130534361910591562) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 113261375897738) (lf 837764092583575559) (lf 113261375897738) (lf 113261375897738)) (node (lf 11437512784544503578662) (lf 1117004865827602472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 128657088397396) (lf 14295916741) (lf 14295916741)) (node (lf 1693419988130267224) (lf 7969903241739952013320) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12684861595) (lf 105559827677195) (lf 12684861595) (lf 12684861595)) (node (lf 175926223028272) (lf 8265096202707324796972) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1130507969470382092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 8560226083593100328986) (lf 3293455) (lf 3293455))) (node (node (lf 56628540137507) (lf 900814488306286616) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 8043618185729653817398) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 972878686393663536) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702699) (lf 981879282806915112) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 128655746220096) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479536) (lf 7453115184498247565320) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14161240211) (lf 1116987273641295883) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 126450683117608) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769429) (lf 1117019159478976612) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 7674539165976971395084) (lf 2056379) (lf 2056379))) (node (node (lf 1302679) (lf 1053954470104891403) (lf 1302679) (lf 1302679)) (node (lf 12953559217) (lf 9150638997438796218412) (lf 12953559217) (lf 12953559217)) (node (lf 123710025212113) (lf 1130507970141470742) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440925) (lf 7453277329477995986980) (lf 3440925) (lf 3440925))) (node (node (lf 26940786647049) (lf 954863182198259736) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335817) (lf 112162400469046) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 1130517867088445482) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375437) (lf 936856486981271620) (lf 3375437) (lf 3375437)))) (node (node (node (lf 614411) (lf 119856096296984) (lf 614411) (lf 614411)) (node (lf 35737416572945) (lf 837769590141796392) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040845519) (lf 126457259802696) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 8781388844198808289288) (lf 2007251) (lf 2007251))) (node (node (lf 100066162565266) (lf 1138740) (lf 100066162565266) (lf 100066162565266)) (node (lf 102816351084699) (lf 94564711301164) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622493385) (lf 1130488177992351752) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445858999802391134396) (lf 6272586621870053474326) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 15033958556) (lf 1117012562409111563) (lf 15033958556) (lf 15033958556)) (node (lf 1859779) (lf 1053947873035026484) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 1130511268944838682) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 8781623046772594769956) (lf 3195179) (lf 3195179))) (node (node (lf 129205167038635) (lf 1053952271081603096) (lf 129205167038635) (lf 129205167038635)) (node (lf 50032947060803) (lf 1116992771199893558) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900334283) (lf 1103509463866605616) (lf 130307900334283) (lf 130307900334283)) (node (lf 3178841) (lf 8560199085085080240196) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 15704342552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921925) (lf 8634058113476532584506) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 1103509464806129726) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828892453707914) (lf 94567328481320) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 837769598262853778) (lf 918844280247222312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 126457528238156) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 936849886690279432) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 981886979388424203) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 864785693166534700) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1103512759717183496) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 828755800259641370) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 15704342539) (lf 55528894308389) (lf 55528894308389)) (node (lf 918844288368394372) (lf 14630469684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643239) (lf 1103496268921569316) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408183) (lf 8781623047872106397734) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 116558702215196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 112163071557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344681134) (lf 1103509466014089296) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 3288473609) (lf 900814492802809900) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 14227767336) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 14630551642) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136904835801273) (lf 8560226073697495678984) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1548445) (lf 918844284475113544) (lf 1548445) (lf 1548445)) (node (lf 21475369008) (lf 116559775957036) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195727) (lf 936825696562053132) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120685952352403462) (lf 94564711235608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274537) (lf 1130525563401519142) (lf 7047274537) (lf 7047274537)) (node (lf 3522881) (lf 7674701315354766327856) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 1053936877918584872) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9150503904843137646664) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7674521149379438624776) (lf 974947) (lf 974947))) (node (node (lf 116558702723204) (lf 102263909990452) (lf 116558702723204) (lf 116558702723204)) (node (lf 136352328261814) (lf 1053968763756265512) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 16643981412) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056429) (lf 828755799320117260) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 116554944118795) (lf 12819095707) (lf 12819095707)) (node (lf 17248559281) (lf 954863182198259764) (lf 17248559281) (lf 17248559281)) (node (lf 15101321425) (lf 1103509462121775126) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 8560081973902582349860) (lf 3195173) (lf 3195173))) (node (node (lf 10920940892388331929636) (lf 102261292744728) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14564270217) (lf 116560447045686) (lf 14564270217) (lf 14564270217)) (node (lf 136355080093896) (lf 1130531061228175402) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490125) (lf 936859785516154954) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1663115) (lf 774704907143184412) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 1035927976698888232) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 8265096220299510841420) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 918834388870463542) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224218816401005428890) (lf 11543150636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454554312) (lf 1130494775062216712) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 141303889002688) (lf 8560027923010472411158) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2886000675) (lf 123152013983755) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 1008916274136809524) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 1130522264061280282) (lf 15772442787) (lf 15772442787)) (node (lf 3326251) (lf 7969786164642314584102) (lf 3326251) (lf 3326251))) (node (node (lf 6862972516324592599178) (lf 112156897542168) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 128655075131446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 138001461477438) (lf 131407411765419) (lf 131407411765419)) (node (lf 3440987) (lf 8781587035567761784900) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286727) (lf 3244383) (lf 8560262142076933308496) (lf 286727)) (node (lf 1417261) (lf 14227767320) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 8633941019886220738618) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224435015574619766954) (lf 118759604838488) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 981886979388424232) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 119860458373196) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 7231889363602151653384) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 1008906378532012043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 819749696892747820) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844703002698) (lf 138001058430984) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3252619) (lf 7674638250666331865110) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 126453166162020) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 112156897542196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 1103473179177041956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861)))) (node (node (node (lf 873787397950750852) (lf 3457383) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130303739125925) (lf 9150359765465805717532) (lf 130303739125925) (lf 130303739125925)) (node (lf 12248998395249496195084) (lf 1116994970223149114) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307833036972) (lf 1103500669115629636) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 81605370723245044590002182) (lf 126453166161960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 1117002666804314152) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569923) (lf 1008922871475208276) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 7453367386077380771848) (lf 2023655) (lf 2023655))) (node (node (lf 156132597514252) (lf 1035930178205564986) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911309471) (lf 109962706092076) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 738667312957390860) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 909828290133966874) (lf 3260685) (lf 3260685))) (node (node (lf 11544076450) (lf 3489988632) (lf 11544076450) (lf 11544076450)) (node (lf 1695945) (lf 136347495727156) (lf 1695945) (lf 1695945)) (node (lf 16040911075) (lf 1130534359360454692) (lf 16040911075) (lf 16040911075)) (node (lf 3473723) (lf 1044936280029069354) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 136349911810076) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 8634085138372831739968) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 1103509466550960216) (lf 7449944145) (lf 7449944145))) (node (node (lf 1237139) (lf 981879282806915083) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 1117012562409111592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 136354072559706) (lf 1777815) (lf 1777815)) (node (lf 9445854496202495295672) (lf 7231799293808627335180) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2080595991) (lf 1035937874786959432) (lf 2080595991) (lf 2080595991)) (node (lf 12953575609) (lf 8634085127377715462188) (lf 12953575609) (lf 12953575609)) (node (lf 14967070879) (lf 1130488178931875862) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 7010528450110397169700) (lf 3195163) (lf 3195163))) (node (node (lf 126456052433063) (lf 112155286732824) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333745161) (lf 8633977046484216512566) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 1103478677137915946) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408201) (lf 8560262124484747264048) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13422895236) (lf 3539325) (lf 13422895236) (lf 13422895236)) (node (lf 16040583343) (lf 109955995041832) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 9150566955237920948296) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 6125057697579801018376) (lf 1007667) (lf 1007667))) (node (node (lf 1237015) (lf 119852807651339) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 819749693805723692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691900407449987383320) (lf 16443179131) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105533) (lf 8560081960708442816524) (lf 2105533) (lf 2105533))) (node (node (lf 15100797085) (lf 14227767303) (lf 15100797085) (lf 15100797085)) (node (lf 6644392003) (lf 981886979388424244) (lf 6644392003) (lf 6644392003)) (node (lf 17248821457) (lf 765696606900404250) (lf 17248821457) (lf 17248821457)) (node (lf 3227943) (lf 1044936279626416164) (lf 3227943) (lf 3227943))) (node (node (lf 90068884478223274941366282) (lf 105559827677208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 1008906378800791606) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 1130507971886301232) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342673) (lf 1044953873154637912) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 8781695132953935151192) (lf 548899)) (node (lf 59926403964965) (lf 1035951066443415576) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314768067) (lf 9150485882748046737466) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742821) (lf 138004280049768) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959840803) (lf 12482723880) (lf 3959840803) (lf 3959840803)) (node (lf 123159329751244) (lf 123158993305676) (lf 123159329751244) (lf 123159329751244)) (node (lf 991349) (lf 7231916385199915925512) (lf 991349) (lf 991349))) (node (node (lf 120407194837147) (lf 1053942377691824182) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8043618180232095678508) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1130514566271811592) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7674728322658879438870) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 136348770959460) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1008922871206674484) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 792723702625468452) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 1044936279760633894) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 8043618171436002656284) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 128655343566906) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 1130525565817438282) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433759) (lf 327691) (lf 1433759) (lf 1433759)) (node (lf 65425170161703) (lf 1008918473160097832) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531287650886656082) (lf 1117009263874310228) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 13872496543863466164312) (lf 8560172030501967134728) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19059154956) (lf 1116994971498381370) (lf 19059154956) (lf 19059154956)) (node (lf 864796144030826654) (lf 8633995055385167888428) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1130496974353940492) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7674728324857902694426) (lf 3211535) (lf 3211535))) (node (node (lf 11544076420) (lf 327704) (lf 11544076420) (lf 11544076420)) (node (lf 1892559) (lf 15704342580) (lf 1892559) (lf 1892559)) (node (lf 9076870068535266394278) (lf 134702523793446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277119) (lf 882806693846089776) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 864785690750451752) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 9150620994035402981440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315529777) (lf 1103512766159634536) (lf 7315529777) (lf 7315529777))) (node (node (lf 10403111059) (lf 94564711235595) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1053965465221333032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060246) (lf 128657893703776) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1007675) (lf 6272586616372495335436) (lf 1007675) (lf 1007675))) (node (node (lf 6375596055) (lf 981896874993221643) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 1053936877919043628) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457315920) (lf 1130500273559961622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326235) (lf 828759099465662500) (lf 3326235) (lf 3326235))) (node (node (lf 26940786663433) (lf 6711312408) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 918834386253217846) (lf 14564270277) (lf 14564270277)) (node (lf 8121032745) (lf 1130507971483648042) (lf 8121032745) (lf 8121032745)) (node (lf 3244363) (lf 972881985465417790) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 94567328481304) (lf 106507) (lf 106507)) (node (lf 26941055115281) (lf 6711312424) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714443) (lf 1117002666804543560) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 7674584199774221926408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632915856606773254) (lf 136347495333899) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 954857684640104492) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 134705744666728) (lf 15101272265) (lf 15101272265)) (node (lf 1941725) (lf 936849886958714892) (lf 1941725) (lf 1941725))) (node (node (lf 15033680028) (lf 119853479051275) (lf 15033680028) (lf 15033680028)) (node (lf 15235326147) (lf 1116994970222805044) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 101165405528090) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 7969930278730879074340) (lf 3457321) (lf 3457321))) (node (node (lf 129204361732267) (lf 954873077803057176) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668906121) (lf 123157516910646) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288176133265261609002) (lf 1130517867491098672) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473749) (lf 8781695118660283990078) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292772) (lf 136347495727128) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8634058123378647646346) (lf 9150503897146556252218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 893005) (lf 1130517868430622782) (lf 893005) (lf 893005))) (node (node (lf 774704907278172292) (lf 1116978477548142603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 105559827677224) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 13691027532) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 855785093397463048) (lf 2040053) (lf 2040053))) (node (node (lf 120409073901723) (lf 900822189384204346) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 102266124582956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9224371956933029609626) (lf 1130525561388253192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 6493992588950267789338) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 14227767348) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 1130507971080994852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 7969930279830390702118) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 9150485866255372320796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 8265060184905422045248) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 972891876976427088) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140957193) (lf 837764092583575563) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 13690830888) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832836821) (lf 136353669906516) (lf 14832836821) (lf 14832836821)) (node (lf 136905775456441) (lf 8560199052099731406856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832345243) (lf 1053947873035026443) (lf 14832345243) (lf 14832345243)) (node (lf 175926223028272) (lf 954857685714108460) (lf 175926223028272) (lf 175926223028272)) (node (lf 1576312652513787934) (lf 882782501033508876) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162391) (lf 8781587012478017601562) (lf 3162391) (lf 3162391))) (node (node (lf 88858040197222780681601030) (lf 954857684640038936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 837769592960401462) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1103496269055787046) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 999900284157935664) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 1008900880973791272) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 136352327729216) (lf 5436465227) (lf 5436465227)) (node (lf 1657385143260282928) (lf 7674476113383164837896) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14295474323) (lf 1116987274916986924) (lf 14295474323) (lf 14295474323)) (node (lf 136352328261814) (lf 128649974808616) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332377) (lf 15435874404) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007725) (lf 7674584201973245181964) (lf 1007725) (lf 1007725))) (node (node (lf 1564831) (lf 13690830859) (lf 1564831) (lf 1564831)) (node (lf 12953526449) (lf 128654404042796) (lf 12953526449) (lf 12953526449)) (node (lf 15101321437) (lf 1130514567211335702) (lf 15101321437) (lf 15101321437)) (node (lf 3473693) (lf 7674638258362913259556) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128485) (lf 100062269456408) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638077641) (lf 8486457137089800208438) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093896) (lf 1130522265135022122) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391821) (lf 972885284000301124) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155211) (lf 9328951320) (lf 1155211) (lf 1155211)) (node (lf 4362477609) (lf 918834384642424872) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 9150639012831959007304) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346057) (lf 837769590141796359) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029098) (lf 1035922479140732972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930389) (lf 1103472077786349576) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249018081) (lf 828747003898052630) (lf 17249018081) (lf 17249018081))) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 12885426228) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 909811795379175450) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331))) (node (node (lf 102816082649251) (lf 13422362648) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979623499) (lf 12214632502) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307900334251) (lf 1130531061630828592) (lf 130307900334251) (lf 130307900334251)) (node (lf 3342681) (lf 7969930296323065118788) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 16643981336) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 119859250413626) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1130531062570352702) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 9328558120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 954873077803057192) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916691) (lf 9150639015030982262860) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 972878683709308936) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 981886982677020730) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 9150449846254446313516) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 1130534357481406472) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7674611231267590848538) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 16643981323) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 123152013983796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 1130517866685792292) (lf 16040927463) (lf 16040927463)) (node (lf 3473719) (lf 828759099868315690) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 9150566931048665137180) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 116561118134336) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1044949471014486096) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 918828887084204043) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 9150621008329054142554) (lf 1777875) (lf 1777875)) (node (lf 9445854497302812360920) (lf 8781587002582412951560) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1810589) (lf 954873077803057163) (lf 1810589) (lf 1810589)) (node (lf 106115691421881) (lf 8634058105779951190060) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195679) (lf 1130517865075179532) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 7010510435711887654948) (lf 3293463) (lf 3293463))) (node (node (lf 100617059360931) (lf 1053936877918584856) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 1103509463195516966) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819226795) (lf 1116987273641295912) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 112163608428616) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 828747002958528520) (lf 974931) (lf 974931))) (node (node (lf 14228357266) (lf 105562444922932) (lf 14228357266) (lf 14228357266)) (node (lf 16644571321) (lf 1117019159478976552) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 128658296356966) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 116557561495636) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 981884780365135924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 1130531059885998102) (lf 17248821471) (lf 17248821471)) (node (lf 3227941) (lf 8781442902787499622436) (lf 3227941) (lf 3227941))) (node (node (lf 10920940892388331913224) (lf 1053944574500093976) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15638012041) (lf 8486484158687564480566) (lf 15638012041) (lf 15638012041)) (node (lf 136355080093896) (lf 1130534359763107882) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539277) (lf 1044946176573243466) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1155085) (lf 85765396856843) (lf 1155085) (lf 1155085)) (node (lf 11879694508) (lf 1053942375476805672) (lf 11879694508) (lf 11879694508)) (node (lf 6510223433) (lf 954875277900152908) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 7969741112153366380552) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 954863182198259723) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 6863008545114027376684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1130496974085505032) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075))) (node (node (lf 3422871587) (lf 1053965465221333003) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 1053952271081603124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1053968771877191842) (lf 1130525562596212762) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375405) (lf 8560081975002093977638) (lf 3375405) (lf 3375405))) (node (node (lf 8633859947400709554314) (lf 1035940071326973976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 136351656640566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 138002266783818) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p33357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c0be914d03ce455e3b288590ee9449e8938766a2ab013c8a651538e5a215c390515180ee00dc04b50ed88c643b28a7c177040945360be81b8a1db01dc36986d121d9452e863825f22930084102514784be08128a1c6d5054a0ca41a38de4a27b1b4c368845f2237424c6f550db80f2436a003c073041602e40034d33a2364444877913d1a663732896c0c3018a43fc6b5510ba12635e2699d1431c22446c89e911104c61b540ab832d06620a94162910b1a6503a602c800101d1416e01d905aa217354c105824d00e6442c0a380c5009a02e4105824d00e644b405a8455227145163258e04a25b1b4403e88d30bd637fa885c3331ae2431c88580150042049403181a51b2a02e4018912d0f17022413c872310b21e2a8a1d13d1bc9450601c8062a27f01f423180b4a27b098c883513b908e1cea893c8470e61446e88d9126a273029c39887070e7603ba3c6c64b1a251c36386878c8dff1bfc6bf814f1a8d1bfe0a3814b1ab5001e12386d30da209e486c8789000e013437f8d4d0ee6424c0f385eb1aad44c603880731ad544be06080bd1a25449e1318077224e384436a8157065a0cc419982bb058a02d488e912f226237346a98de51ae209340a3807108aa013486c80c108ca381289bcd6d028e353a89acd6b028e3532898cde522623652869c0770276434a898c2091b991cde42b8736a25f098c36a8331057644c401b912ea20b013488250d7814e435c38a5133906a1d2a898c2630daa0cc415d8063225f3654896cde503aa341a895c6d115c544a636a81e3151d449e36a86d103160812892c6d5068a0aec1945123854a0ccc84751218486013c36a80a721b21cc4199870706521d9c15281b69c23055c70850f7a1ee1d8a86ac6d321aa436472190d1035d43a60a380e89c233844874911f827605b288ec1332215446e0209119830606aa847c279211e06da88bc8570ec538467089115a1ea4442889c8590e8d444637086dd0daa1b4411c823d00f6097c887c185040944363a388590e5d43d60ab86d504b20d2c1964e11a1ea3842885c6d50da6442603c811ea1eb43d4883c6d502ae0d1c1965105818a440e05387310e0e440639d80eaa1ff057486350fd818e03d287ac0ab21de377c87a82591bf608246d3820b1a8a010409d80968ed31cf441a8768a1f703a402c90f98e6e43de42b8714a1eb43dc70883451bf6055c53086d5034e369c0e48dc521ea0aec19850f782ae1b5419690f594c2098c12c8dc51bf607240d38da6a1e70f6403250f188360ff2877c6d50da2438e03d90e2a1db10d420a507180fa41c2875c03700c520ae42f882aa1d30d1c70850e7857a03d2872c76b014e1c3439a50db8daa1b4c86d50e384be08020d7d0411c99069e0d38017035d438636a82bd21bf0d1c19450dd82fa06da86dc0cf0245436613c80a70f12435e42b872ca1ab1b4c36880c104f21e2437f872d014e115c86750d3807e025a868c6d30da21174867d0931c69433613190cb8306070a41ec6550e231c4441e50c9807a40f242dc85b0db1431e36a86d3218b01e409150c389ca270a860c6830cf20cae1d88471099d0ca619580af065142fe058832ca17b1a641c88529097942be85787a0a1771a6427686c2a17306340c7868c8e271a5c27c85d50d7d1ace25787f10d661c4c42950b781fe04a285ac84b0f23217c3c850b384d60cda858c6a50d2e1be416986c28f3741dc013479390d21e6a387c79306721c3c3db50af90d21e3a856c2a120f31b6483c8792a1571a3c35950a98eaa1fb642787eca14f01140d450a58fd21fe643487f8a1471d54850c84f0f25427e01080230afd427618486f4a13709740ff50998c42147c2058448902321344278810a12f0be4846807b030a097c0ff50958196036a826c3712099424e03e846b06e2106264dc0c701b5324664885b30b82326a648cc950b723242363c6f70d8d424606d80210355423e3b188570f110bf636a830305f9423636a82fca1171a8c3625089860e1bd2843c0b102dd421635383b0a10720d439e508188d641fe1d885a38b36168c346507d815a009a83dc6d9103a41e64278860a0ef061c0c4868ca0eb1a9c23583b0a0e701f43688d1720e311b420c506f8d461afa836c3eb00c941ae0aa816ca0d311d405a50678a4a113a832c67b0d0e133a831c6a10d890f961f28064a0c313fc8209048900b215c402505f818e037282ec52508a5302658f83031811416e1f68066a0b3157482bc4670921415636886d5185d414e1f38066a0a30d5c140504f84b618fa826c07d08d61042825c679099d156e2b385610de915562ad85550de9412668785031a2d155e0ac816d02de1bec2ab86f4a08f133c3539044a07701f41b5903aa08b11941e6904386d20ec2820c1590aba119c2a4503f88ca0f641d8503d87c6019281dc42f08c6104281cc6d9066e217442f87b4a06f1a7427186b2a06b14b418586f4a06714b437a503190d2216a817c18b03f940b634786b10b0e40ae425881b90be206a814c217204f1b643c1883f10c5409634186750c4a149437a50238d1619f40ad815d0595408636683f70a19407e24380b4a03b035408e501b8d1e1a74359449f893a127c01350198c3209cc32c50178d9e0a3418882e6a02b185c212501384e6186410b501183660772357c68f0d5d323623d847f1919) (ReplayFast.packedGroup 6 0xd5c1158282a30b1b5412c9184a3d31cd40f2877b901a1dea887c6d10daa36446e4807b221d1ec60be83170da21eb43d88847101a1d9c39a81bd014e163c23090d104b619028f3d1e71b0947460c291d0a3cf0b946ef47c3908e1f0a8f2c1850471478e06390e6a3c301dc36886d5044208028efc25b0c79477609d8c9aa3b7454c05351d9808208940c281a4a3af1cbc053510d85ca029c8868104a3ab37241728de6a3a701ec8d851d18da21b5403d821f0405473e38c8724a39b0b940f251cb8daa05748e4c2590659471e03981e4a38b360c090c0790da61b54090411f8262047a8e1c26d067946fe37086dd0da21b5411e823b2373095410251b18da21b548d847a390be1e8a8d6c8350ef144ae02281aa9b0746b46c18d6d225607540e78d631aca446602291189b07450467a8d83231e360c3d086850cf246e41ab82caa373360c3d086850cf246e48c8c3570591360e3d0912b237e43d48c891b90d0a19e41648d6503a6360c35e82dea3731e8415f8d70a32343d48dc9190a3831f9c3d9872aa37f46fc33c86d50d060964196816102c6133a8dfd12b1ae646e46b291910396093c0638d63008a036c09281a70356081c115821f02ee34946b59131016e00ac0f38089237b1dec394c80d0e5146ee6b1822b04f946e612b8280a36f01dc115915aa36b43d46b651b3909a1eda034c03d00d10fbe1f7806aa363062c12e8204a35f08ac13f51ab8d6246a636c884b10be21728c9c7950edf20fc3b747a18da61b543d0807902411e863d0918d232644ac8d28d47235246ac8d6d14119e946ae07b8d711afa0d5c6b681db1b061af416d51a98da228728d2c0c7233f055407a519b8c7a3582359c68f092a13743594de590221542090c0c9026204823d0d12b0f4237946b98dfd05aa0d5c36886d516da1b8436e8de7233e054c88e8d97047a06645894de58daa44ac194919b02ba0cc41318259235246946d88de5039236528d4c6d521bd469e36a834506511e863d09164a34b35c48d1c15721ea43fc88e8021002a44440d251a1804200540d5519f80f21b8436986dd0da21b541358153024644740108015034a018c11c8d09040a073c12e8db2a297452c6d647fb90be1fea3d0c28d0da22ebc34a912b0d920ba43d088690f1e1b445d7829f033a336a8cec277066d466e1a38d70909b213c4265199a1b635c23f5c85f0fd5465e34a8289054146561028dcea31b0ccc8c69054a3271b4436a918d180d453e02786d10daa43740db914f1ad546466b28d730d0a19e436886d51a8e0b44156918d1771463e1a28d70a31b1b448b2831118a945360f48777108e1d9c8a6918b8b1e18da8c4c289053d461e70a845f1c41460603c86d10daa46028c2c15d066146061018201004202bc863516b82a6447286dc15b21b54516368826720b711a431e426f84de2982707cd6b0bd635e2137c26b22d634cc708826f1b6207240e781d11b2a341c707905b228945ae137916b14c236c40e481cf1b2a341c8b6c03b00c541268248cf4a2d7099c36885ab0c7145a636884750c7944d623480b49b1711748bd426f84de09ac6c5914aa25f099c896c6d10c79439e0b090e6a25302c431e50e188aa18f2137c26f1b17099c883426fa28209bc0a286d30da21b546c58b3f14ba2c4c0e79179020233d48638021002a06a26c5c26f1c2243bc8709107015602cc6c591692269362e2f58d8b039e29826c5c1450da61b446798d0f028e106467a8023218d09be135826e8ee7215c3b94d299b1634a469751218c9638aa830c6d30da231068498dd28e0f1b440be912122522b8a137d14b04de384213ac07b04be1b543688201040a081c0bb912084df450487082470daa1b4c3688157220e0d1c05580b304be0ca40b682a50e0e09bc8888095223a10548b5912d017a44bc67f8cf520c217ac6208275158944b6898912ca2d744c46bc8d571a1e031405e91388e0f1b4c22d845f08c245bc71590411c5d09be36986d121261b541a38329054a441c12f804f048e09bc6878dd3017a073c03980a7224e4372381c8470ecd09be36a834706520a94883825f02ae4384027824700ea1c0c88e87070bd609bc896d181039e33cc67a80c5227109be36986d1017a44bc67a9061158a09bc59f47079a9a44b48b5916c8e0701d402782472306029c39787310e061c1c3ba8767230a3534896813122d9461603a804f048e05f486e85eb039e079c1058cf0a30702f405c8cf0a30344c402780a70e621c1c3b390dd1a9a44b48b68dd2a2f307240e78cf89b17084c1058d8a8e33211c38c51738da61b448498d0ea2974384699914b22f238443698d4b22e6053c6de90410c9636e28a5c6d50da201b403880731aca36a40ae914aa2e734cc6a591731c2245f412386d5068e0ca41529138a2ff0134075517d8da61b4422f917ba12636d289cc04d227145e605e80b919fa43ac6955173818603148b9517790d21e828bac0bd017244bc8768cf0a2e743fc6b2517181620cc28b7c6d30da2424a8b6c075226a44e28b5d0ef018202f405c8dd519fe34bc0ab8347006e019403b809b091205ca8b4c15d0192431a694c2091a51459e01c8064a2cb1b445fe51638daa1a1433c8157220e0b34198472390b21c8a8b0c2a521b940c633786d92062210a8afc4cd1c7545762668d40a2b7010404b515980e6)) (q (ReplayFast.packedGroup 6 0x412c15480bf02b238ec058920ca1cb158c24842a9800e02c405786d30da20aa484990e523290aa60a9800723a644c40a280b1015e012c154815502ae05648fa91f1014e1cbc3998859106a1d1c3ba87cd1012439436886d3212648449079209018a042c172921385563852907cd61241e3882908d0610f623762907c0c505ca042a904cd551aae481615884028553054c00391d32262051405880af00961b4c368815502ae05648f791f523d647c40538733106a1ebc903909323f247f417286c923fe38bc675850120aa0aa418c51ff85ca1b4436a85eb185d47f66ad85031aad47e67268503219d47de6b0845f1aad47d68fa824b049a439471051f5a3a6373c87290faa37743ec8dd51f1816202bc36986d1225a43448ff8844a19f1b4c36890cea3df1b4c3688e1b2126140c70a51eba0c2140c6ec51bb9b9e093471042a98bca17a4154519b815e09fa8cac00723a6054c8a7d1c51c1e3612201c5eb080543ee12590faa24b449470450e58da247f2158c24b05ca0034007810b07f607a2154c2b1055240c286ac72d014d373690082451b9d365636986d108ba442a6b8c59f1bed357e36986d108ba33a68498e1491f723ec12882531b6523ee6e2824f1c4121168498e2e866b1c5419a47b18a0614e239fc6d30d921b4436a82e5183e0c6461785030a0217a42f28db519d60c5e15782a72061039e2f58c1c800f05540ac800702a6051405780a900961b4436a8d471a96356c03880e723de0c5c6a68205004a06146a481cb240e3584128873f06ca02f405b91f11a9d1cfe05886790d06163c2c88d5f07621c2e1ed84ce86cb43940dc4317800e02c405786d12336001c0ac8d5b02a6351c36986d122de355c28182ab8bd63312073c0af01521b4436a817702fa08146a640078d0a19e407391f90556001c18782d10f620ab43858317018a093c0a2804b06ca05e439f47b1a3f20aac00382ad01ce1a1433c830f05a21c2c18b804b017a481c3d881591c9a01c412786d5108a37641728a74908b051405880af01521b4c36886d5040a080401282070832436422f8e2e8f63012c12782ad0e1602f4903831700e2054c0a280af015248243d8846123e91ec636886d521aa479c1038200862f093c0a98145015e02a48a78767108e1eb418b470b855a093c0a981450162012c0e781cb0e16244c6b88d6d1ac60d5c8e891eb11f61ec46b5470b8396073c1568365815e4824172910f05660d5c5e042b39b9a47446ca4007a3f247dc00381cf1bfa379c1ab82b2800f054c8fb8d7323f2039c057815923760aac9088dfd000e0d92298c0af0c790d960a983651ae50d9e2f58dce86cb1b4c36890931c2a140c54a400782a635cc0388145015e02a402586d10daa05941ab91ed017a090c9038e2108c2436410382011b9e001c1048d3522b6365a155c0e702a602bc29881590556458c6b942ab8a620ccc8fc80e7015e0aac0e79163056702bc1408de6855702bc0738531237647e405886850cf21b448fb82d1241e46540628071028a02c402586d30da20aac70b80bf08b2029c396872f0e62215c42c88470e2a1c043a387cd0ece06e42c790931c2a140c083812505660d84002833587620ecc02e42b38152012c00883fd005200ac20d80991a690aae9088dfd05660aac8ca80c50666039c025836503721dac406916f1c2a1174281833486cb02c405786790da21a0c2c786411c42164470f84cf0d7a0b6219acce900e2051402586c90e6a1c2c3a680a7020e02f40929205066a00443da836506ce217c422866ea423465406281450096484439fc73f036d484605880af0da2483e128863d1c4147de07380af22c51cfe3b5880d0e7e03ba8ddd1631c3514c619991f901ce1a1433c830f055a0b44298815923762a0a394c0890e521daa8ddc0af039e0a046f9491382b235fa298d18d055a47dc12783330a62244c29780e702a6051402586df0da619e436e86d10d06133c8498d7908ba0fdc5ea920f014e44e4398800b108e1d9c0db81bd2376163c2289045089d483e0a980b1017e35ec906c56307aa1242298c0e70a5e47dc0a286d30cf21b443418071018a140c90480ff145a059c4ed8bef0a6244e426780bf00aa424c5e483d51c55482636a8bbaa3f3039c0a980af0da61a1433c86d11aca458c0ac82d11b6636f48fc920923f71b4c36a91f70622307a8fcc0af01621b448fd91f8a4171b4c62251fb82b236f405780e722c636cc0a98d650da61b4436a91fb1b520b9460f92098a0645ea8fdc1591b7a02bc07391631b66094c6c581531aca01c40a280b10152012c36986d10daa08141008025030a081c20c8d891b6a140c6228db106ae36b405e91fa97c3012c0e5802d00b118b63168be0a40f02c4057912ca1af435c0305205815200a4015802f1a6a48147095195815e02a436886d502ee05f48ca5205887e0262901cddf23a2369a8ddc153015e073c0e591bb1ad9310636986d100e601d46205201849609046f351ff816202bc368845f1c9a47f62d58640a3f7075486c51f98c7a37126c5c6d30da2362a87dc2531bbd03a602580e9101a1dac0db800b000643ea074c04b0e3a1cfc07450d188c24342893d127037547de3698be4a3eb029c18b8733106a1eba8f9c0af050147c68f08d20a3df1b4c368845d2126355a8f6cde7055a353a8f5c0b71a4a) (ReplayFast.packedGroup 6 0x130c4038da91bae37246a680f7039e0ab40744593848a093c6d643f588ea052403884cd100e36a418cc1031a990b8e23a82a78da2477a081c0c5055a44e207ec6d30da2424c87681031c9a38bc07e80bd016e37cc6a090f51c360a9c157c25523c103f687681031c9a38bc07e8e1b055e37642f582e31b7a449469942e382061b441718df3039e2b8a171c0070daa0964704832c855f001c02586d10daa01ec8d8825f21de36f41028331065a081c1288177030a0a941998da1039606dc3b188570f1209e490640fda1da040c72680fd23a60a9e8ff8dd881fb43b40818e4d08be01c40a4804b04a6029c39788590eea36f407e8dd90bd60b940be81e881fb040c6de90ed1c9a117c03881490096094c0538733106a1ebc2828ced0d9203f46f981cf0c8a0b8c18c9055055e0a9c2f3903085c71914038814904a60b8c0c085950b2640c207ec07b0e5e2164380872d10ae1c84081807100961b4436a825523c208041028d41040e05dc01581b501120fd407e80108bd343d470b4591805a0172280d14b1b61040e36886d32126040a18bce111c410c560d48d28836b00ac04641038a0643b4868814b00e237fc0818dd3036a38541318259241e487a0dac5030206374c6ff823f21da43440a58071000e012c17281b504ae37ac05e80a70e6620d43d78809062a0ccc0b9854b0a6d06d687685031c6a040c6e982e51bfe08fc868814b00e2001c0258db502fa06d40538317054a0ab487e91fc862f012c36a83190f5a211c4f1876700a606da0dac5031b6a1b4436a82e5185e17a42f28ceb0a02052c3648733106a1ebc18b8318820737fc11f80ab21da140c868814b00e2001c025825f2362095470a8db51bd602f4053872f0e66216441a87470f5e040c18c8315054a0ab419991fd02da03d409280c30209040e87690d100e2052c6ff823f0096140c12a8deb017a029c39788590e021cb442b8715015646c46da81cf1c6a097c70a80b30e7e33ac28086c902060b8c0c0858f0b2241147198e2307ae00bc1d8805d06c20ef40088e2d036a131c89c91fc8303029c39888470ece0d940dd8181055e19148184dffa1da140c71a850121a2052c0388007009637fc6e9824d242e488470a920f014e1cbc398873310b2211c41a87750ece1ebc911921aa41f02f49075221a442374a90bc4650e7d37fe87685031c6a43440a580711bfe485c19a4dff817a02dc6f591e11a751cfe876850321a2052c038804b1c5602fc6ff823f014e1ccc41a87af244a374c39f8e1504c6096490fcdb51bd6073c383473f8a0638ac71a873f04ae487a39fc5030e7e38d2912ce2b1c6a095490f4dff8a0638ac05f90ed1c6a1404868814b00e2001c0258dff066a374c12680a70e5e1cc43998859108e20d43ba87670f5e486c9108e15244743d469952218daa0b9449980b4a43f192c6f5521b849a001c36a8db524363854198832d054a487a90dcdb502fa0934675814b00e21b2417281e503d20c6430985e9062d0cd602586d10daa01ec8d882051b6a00940bb818504a2366c05381cb005a1cb41b288570b1e0cd26ffc5031c5602fc8768e3521a2052c038800700961b5490b8dd3049a029c3988733108e20d43b387af243647bc198832d054a487c6da82bb1bfd487e02590dd039e37fc1a28deaa437140c71a824d1c56052c17283150666192c1408dea8e7f052c126873ea42f02b487685031c6a43440a58071000e012c36886d5236208146da802102ee06141288d9b014e072c39888470ece06dc15280f5066247f41568e14a1db1b4c368909321d9453638c8776a1db486c876807100961b44717921708d2487c11f825b04ca099c1308df31b7a386c6ec80bd02fa073c0a4922107f24532910c469009648663689218a43f465490bd21b1c5e01c402586d11c7602fc22b9217016608fc12d826504ce09846f98dbd1c3637640e7817d02924862704c3451c11028e02586d10daa46c41028dbd030a093c0518da0a437485c13391ef242e140c0a590ed00e21b4c36890932435487605e80b71a61486e130826504b608fc059804b1ba637ac6da81cf02fa1b4431b858f03721d9c42387770f5a0794139831480ab01540535219a3160d9290bc6d1242b11cc31e520fa1ea37aa880c07b016943b608090ed241e099c8808e1aa41f440470d91071c114656234912ca1db43b48ca826723dd46563689195241d4846104826ea41f43b42818e1504ce441c6ff520da1ea37ca880c0710da21b541728dd900f646c41309101040a36f47178177030a093c6d081cb241a416c71d520d80961b4405f845706ca163c8f8c4730c814656237863ca1db140c08080710da21b5417291eb00f646c4130820502ee0614880905b21d9440636a807b0da2098410280250da611bc20c50ed80961b447158db51b3611cc05f8459049e072c320858f06c9412e11f863c900f1b44154c2610c79028e05381cb005a0156398871900b9001e36880af0162054c15480b7017e001c6928d7b21da18f48ca4007a0961b4c36a8c1f02b2055433c8683099e055c05882a9017e001c172920d1c2d001e00382a9017e474c0ac8dd902aa35340628dd52096028c0a2804b0da619e434184cf0a720f544038c69108e0154880504b82b2055433c8683099e02c415480bf22de412c9068e2aa09705640aa86830a06))) (q (q (ReplayFast.packedGroup 6 0x3762383c149082b03f429c43198292028c07e807100961b4c36886d5015a02cc23988fb014e1cb442b872108ca307c1728dd51b760814100802b002e0084103808901d7049406d40a3863203ac0518071009611c415388fb1c590d8642c87cc81d703ac18cc45508b6115c15390ce81d7052405180fd00e2001c02586d30da203ac15388fb014e1cbc3988859108e1d1c3ba87cd0e761e240c09093099a040c9048319066b01ec19a417f80fa1052075c471014711dc07e807100961b4c36880a30c8a05fc70d8db30296424c70a82a711f60c5c053872d0e5e1cc442b8859108e1c543a387cd0e7637c41b0800d001e30341d983c3076238642c784c706ca355402b80ea8c8b1b4c368845908ae21120bfc0a301fa001c36986d5054e23ec0bf8c1f12f60b946d4833584aa02d20bfc6d10da6424c03881490096029c07e86d502fe0cd42f48733106a202439788590f9a052407e80710e0d0cd61d980710292012c07e86d306c2003c1d8858f06ca015c506417f8da603f436a817f066a17a61728c1e866b1b4436990930e6620d4404872f10b21f340a480fd00e219142f4853518d215346e88255066a11f41fe4dd1a0c2375c1fe83cf083a37426ffc04b014e1cb442b871500ba000c1b240a381fa01c402586d30da202b405984550146386c0a5909308e6385447d8317014e1cb4397885710b21c843e68df1000a37fc155c2ab1b9d37fe36886d5055e080469a8207083e02326f8c40307fa373c20f82af1a69303636886d32126385407e807100961b7c36e8361000a00341b1805d020e384c0e981cb024a387c6cb83d1009246dc227839c8e0f11dc36f86d30dba17a429a847907fa321c83082af089d17a67178dd907fa0abc20f8d408147012c07e847308aa01c40a488fb014e1ccc41a88090bd2028c1e1814908aa040c29c8d5b098e39122f4c14908aa0ace29c8dbc814705fc36886d321261ccc41a88090e5e21643e680fd0daa028c32282e5074e3032051c14908aa02cc05680fd00e214e40518e2f080637620bfc72f10b21d1c39688570e2a052407e8071000e012c002800d00ba042c08381cb05ca0494159835702d903f607e817f0bd202f405f8e2121ea37fa2f4c0fd0e0e17a4825826322d234ca383ce230da603f42978df120aa17a482080710da61b446dc8def19d6073c84981471c56117c38382751ba917a671180fd02fe17a282acdf10c5205fc36986d120aa435e84991869be337c40bf8317225e412a860d12f062d412e07e817f1c42388e6f8817f1c46352c18b845b218234cc6f3824720954306711825721ea05fc6f88e231a960c5c22d91f52095388e07e817f1c460c5c22d905521ea1414266864b00e203ec89b8d4f018a450c89c505591f6412e07e817f00e2012c716c4cd0986355470c80c5028e03dc8814e239be21b44825817f1be20a9c36986d1225e388c84984571c29388e07e817f00e2012c6d98de7039e13342618d551c32051c07b83c321ad388636990411c2d17a636990410bd1382636986d1083301f420c4df188e203f2282c24704a236b20bfc0fd000e1b4c0bf80bd016e02fc6ff8df105ca382403b84710a0a45bc8208471061e14bc34286790da21b54715915f19d636e416882ad054e2ee42f58e429c131b4c8208d3e9bff1b4c8208dee9be31b4c8208dbb9a7e0abc6ea4da19bbe0abc6a2417f8da61b44849817e8bcf1b4422d85e7219d277e1dc84808e7f01f4282c257016905fe0bf82e501fa1b4c39f845513be13346d08d4b1c6a116c2824da19aae0c3c34286790daa36d41688d71855a2eea4efc0fd02fe1cfc172845707f214bc36986d10daa130c82089df19d603dc71c473f82fe092c0a480fd00e2012c0538731108e1cec39f91ff099a355c06284c301d603dc716473f82fe092c03881490096029c39888470e7603f423887890e7e352e36885e68f13012c3c484c3018a03ac07b8e488e7f03f4238817f049601c40a4804b014e1cc4423873b05ca1b440c0817d02061e2439f8d4999ca18da675d15f1ab13396025858f06ca073c0e98d708e7f096c39f4789899a3582081c14900e2040a39fc471061e001c34286790daa44b426687af05a2358415688f88b2302cc13f417f8da61b4484980fd0da61cfc0bf845b08be14168208e2a82ff1cfc129814901fa01c402580a70e62211c39d817f23a606ee2668d4d018a130c07580f71bad05fe39f825300e2052402580a70e62211c39d80fd063233ac0c0817f099a040c6ab417f81fa052412980710096029c39888470e760604282817e8303012c2668d4b018a130c07580f71b7505fe03d82530096029c39888470ece1cec39688570f120c3c34286790d921b4436a84cd09860b4467681cf0b22080c1038279231a18ac1b281bb02fe0ab467281808b231cc442387670e5a215c38a804b004a05dc0c281b9036e163c15690c11a920ecc2c84ced809647b46f88d4f01ee03b2675c07b01fa001c12a87af88e202d218cc25300e205246d484cd06311cfe07e85950da638d439f84570ec74104721473f9bbe01ec8d88dc5061e23ec0a48071099a040c6b046458e62211c3b38ddf00f646c46e2830f11f6001c02586d10daa480c12a81cb02f208140db8021054a0ab407a8d608b2b1b4423a85950bcf099431e459588ea05241718593099a) (ReplayFast.packedGroup 6 0x3f43698a868377082c58741af81ce003422a809f01fa1b4c34286790da21b5470b8d4b05ca36e48498e2b08ba33ac8af82ad05a22ed20c0d1fb2415039e00686d301ce43440c081af08be410436986d1108906be36981ae8303003404f86d30da2390c22f90931c55042689e8dfa81cf00340738dcf20c211742ca8dd881cf1154403400d814603f4129800d01ce34cc20a86d31591039e368800d04ce027c00386d50662094c07382410212416c15280711b720b146ac80c5028e44e2084c25301ce0904003800d0daa099c19882a5013e01c402586d1039e43743b5880d0e6a029c0a5897b0c79039e129809f001a099c8a280070daa0cc4152832d0666012c3688dd500f646c487782051b72081c0bb81cf0486423a006c253013e028c07e807100961b4c36887630302474c6e680a70e5e21643a387750f9a04240738dbb062e424c70a83670bd6100c200800d001e106c08381e7024a081c105809d1a69039e084809f0ec601c40258253014606048e98dcd014e1ccc41a88090e62211c39d8dcf01fa06ec29c80e68213027c3b180710096094c051818123a63734053872f10b21dd43a382b302120ac470b410984ca027c07e80710da61b54172891f02160424005812503ca081c1058209232a34fc8ad8d9e8567474c6ea82b188d2352a0c0c09f0ec601c402582b111f6029c399883510121cc4423873b01fa25440c082b292a3094c07e85e78da6073c56442b1813e1d8c05180710da211cc15892010bce37fc6d945e780e2012c053872f10b21dd43a3847304a6028c07e86d30daa0b9448f810b0212002c09281e5040e082c10485e70da23522158c4730562201c6e742b18562027c3b1847304a6091440390611b5237c41d980710096029c39788590f9a11cc05180fd0da218dc672848d001e43c23b1c1491c421c1a2f3cd2b22b63622158c253013e1b4436a8db91baa385c127807b04c20814100814902ee081c6e84253813e028c07e80070da61b446f782530bce37ec6998dad056211943228dc90bd62b140e98df707ae319402b8a0a8c8b097c88045e784a60c3c04f80a31bde18a423490c084a7028c07e80710096379c0a485051bf6094c053872f0e621ccc42c8847106a1d1c3ba87cd0e76202415885e723a648146e445e79bce052407e8dad19da14e46f94505813e028c6f7846901fa1b4c36a88070ec5027e07e86d30d0a19e436886d5013e115422d84570c8a433c2f3912f2126133470a8db50b2a0b446ab850185ca0ab45da42b18da61b4488d409f9bba027c708864b056110560e785008563028c6ee809f1a663844282807101f6012c6d682b1014e052c89b84cd1be50ac6003804b0da21b54397873110b2211c3e687670562372403d825f040a0cc48878177054a072c0db42b18da21b4c8498deb01fa01c42f5840308022b141b181d308f637a46fb83d118c9027e20a864b1bba027c8e991bb00e2012c07e84151bae0524053872f10b21f343ba87470e5a215c38a80fb0561027e7098ddd082a375c20a864b12a201ec6ee88fb00e2012c053872d10ae1c5420a90cf1b8a073c04f805d0786392426381031ac1027e038804b014e1cbc42c87cd0e8e03f401480050002000c01583fd020e37446a2841b024a081c04f49519bba23ec4a884149ba301c402580a70e62211c3b380fd039e43640db82a523f52546038804b014e1cbc42c87cd0eea1d1c39688570e2a377407e80fb0c960ac68678ddf23ce0ac46e8847b07f910560518ddd01fa01c40258de71bf625440a4825300f646c40538dad0e62211c39d8ced082a37ca676c4cd098633b220ac14900e2012c12984149bbb3774716c473225d37766ee8e2388e6352a6eecddd1c2705240a387071aab13346aa4ddd9c2611cc05180710da237746d98807048637fc6e74ddd80e2012c7098245014e1cbc42c87cd0eea1d1c39688570e2a11cc05180fd0da61b4431b8ddd05ca3744085800d001611ec67283fd22f5377670984730da218dc31e82611be2167c1e28ddc9c27028c03886d11bce052423988071a9637246d685931bff05f46a44df180e21b446d481cf231637fa6ebc64b062d374607e80710096042c000800b00ba09c40f249518da61b543b1d1d5183d141647d85051c21028e07e80070da6028c12b876308aa25426ddc6d30daa17a2606c0a706c21cba4bdc47508d238ea0ddc04b0375039e36986d10daa3764726909305ca039c71747638ec6028c12b80fd000e1b4c4a8c97b01691e2620f89508ec743d43b184710e0d1d8e05191d308e603f436986d10ec6373c18b909324251d8e05191d308e646ec038804b014e1ccc41a880901fa1b4c36a85390bd211c46ec4415814e1ccc41a880908291c1e0a4814b1c3518b689380a6814743d4051431984924372155ce211c35028e18c80fd000e1b4c36880a3054e0c5c8498e1506ce02d412a82aa86cf1b4c368807b06ce25ca051c0a30632119470b4319814603f436986850cf21b4418c84550e0e0a9c84984cd05a247dc3b1917d055a18b23b1c6d30ec51c1e36986d10e0e4344726845f10891c1e22a82a686330524038804b063211c415388fb014e1cc4423873b03020c640518471054e23ec369852f020641046754319829201c40258319054e23ec0538733106a202407e86d30daa17a40038707066a)) (q (ReplayFast.packedGroup 6 0x1b4436a8bb9176a17ac8fc42b3a40e0162129c15500b3016400382c519e9016602c8007058a342202cc07104a61b5402c86d100f609541008207055e47440a482e3058a0c520d7c6dd0dbe113c0d7836505660ab46dc86471b810ace159862b22c90d966e282ad06c90d9e00b83df00cd0d963698e431b4247e420f8bca862b001c0738d0e85c7119405a42c580b201ec36a86d104aa081400b80b5074e019a073c0071a3e117c67e804f01cd0ace36986d117be2fe41fb8bd0854f119c05a425380b211cc36882550c7906be36e86df089e1b4c8fe8d591a42107c64340fd802e018a073c00719fa344c67c8cf1049e00c420f80bb013f476c046405980b2027c709914e813f039c6b982e3013d039e171870680b344c400380fd01ce453c05180590103450468440598d0a19e416886d505ca01646da8d711aad0166342867905a2016417280810da21b5412982e50da21b5415682a71aa646340d742759b76140c8fe82ad1b79020617286d30da21b5447b88f9176a2ee41fc82a70bd60fec0628dc502fa040c077873d0e7620d442387090ef21d2400881e5020a00a40408207024a025c6a242539b8a17ac8c68db1035f0d5c603411f87a6019a084c6d323d62f92073c6850cf203f416886df0dba096c073811f1b0635cc6bc8d651a8e35ec1568473016a01dc08481ae823f039c12d80fd0dbe1b74368811f08e619042cf82530f5e01dc26183a9089e09d470a8e211c3e34d470c841f078224f213ac6d505ca24ca129c0e704b61a1433c82d10dbe1b4c36e80b500ee113c1298e1523de385c3c48d3484a71b4c36886d505ca23e448f892b123247f41fb82ad1b69048e342867905a2001c36986d519fa33cc68490490a01047e073825b0d0a19e416886df0da61b743688dcf1ba636a46a682ad08e602d403b890f120a042622783f711f903f60518253229e4504074c0070da61b4436a8d091a1e347c17285eb183a133482440a58a06001c36986d50bd23422051c007228233fa050c733106a202405084cd1bb102866e98ddf08be1ec46b5405980b2092c1248db280b304246e7400d84b60a02003c05921ea001c00680a300b1001e02c800d000e474c050811f223a4444052826f234634a2052c00d00b2047c6998007014201e413186d5066202d423a82c501fa353c0a78df28143016400680070daa098c19882c523a603f437f80e90565003636886d32126016400386d30da21b540508079024600848a386d30daa028403c800702460054010836500b200348e280a505564474888831504dd029602c90db04ce458a050c36501fa02840528059001a001c02586d10daa35946b681cf04ea01ec877825f040a081c196833102ee448a13ac0590da20acc13392148147028c69940fda2de016407e811f1a6638b402c411fa1ea016207ec0590d0a19e407e827521b6047c8e59185068a0b3213ac0bd00b200348da40fd80b203f411f827521b6458a13ac6d500b2001c11f832d001a3594121918f1ad903f607e836500b20c3c0068d6d1af2359413a845508be430213ac1cf001a35e403a8059000e012c36a80a704ea1cc41598d6b108e099c3b3916106610d9602c800d000e1a1433c86d504b20cb4198834523320b3202cc00d000e1b4c36a805906ce35ca074c4751a95016636986d121260162051c46f1a950166074805923a603f41594059814603a447d80fd001a36141598d6d1af2359403a845f00b2053404f84cd1a8d01660e780bd001a471402580a70e5a1cc43998857108e20d438a8767101201646a382ad0c5618b202cc1cf017a031c03d800d00960d945f080591ac600a40178185004e0da46ba4365801a001c2668d7f009603d415284c7036e14dc6be800309c20172153c2a71ac10aae6f58dc90bd637ea074c4731a9611cc05180070da61b541b38593001a35b46bc8d65017a073c15584cd0986351c6be814d055a03dc07442ab801a201c6b5817d00ea35b405e86d1013e35fc6ca8d48823f001c88e921c81fb1b4c36a8079000e047a051c00d238a1b4c368825301fa0c5c05185eb19d1028e07e80a304aa373a07ec253000e0aac1b291d304ae03f439f82b286cb1b4c368909304a623ec00386d30daa0d941b3c079023d0d9600691c5000e012c6c28d651af20acc03a845f00f6474415782550f5e358c692809f02f2072c05b862b06c90ace006914e856302cc82842ab801a0aac05680070da61b5408f84651af50aae0568253001a001c36986d508e2027c15891d321f60aaa158c00d08e2027c12988fb015a001c36986d50557047c05f8455016602b400691c500961b4c36886d51b0a424c7078d7923a20abc10080751ac6349410380a7005a107c8a9808c854f17ac6a642538da2096c90a41af8dbe1b4c36e807900ee01f4692844f0f1235e2084c24f1b5103f603c80b481cf11a415340a3801a001c36986d10daa35cc6e780792292048a04fc14d02a2356c86d8d7e80a721043df87bd0679003607e800d0da628340298ac8801b03f4051800d013e039c7088d330212179c8be40e7813e003422a912e813f03f436986d501ce17a4006809f0da61b4486b409f801a027c13286d121c1027e006809f035e357c15541af835e1b4c82082530daa1b4c07e80e705ca14146de81cf150d094e00685051b16073c07382e50daa) (q (ReplayFast.packedGroup 6 0x1e0a129c4430ab50796279906e83771894224410b80e2042a0d7c1590ab205ba091c4b701c9042e085812303d106062a484a10a31048e8d6874a824343d402c41098f661f4a081c8570e8903f612180b921ba082c39440e980de02e4109803101110166090805881cf01e40af82a681831b4436a91b8814b018c050c0071a0d02060ce902c80b301648e980811c46453a040c0a1000e0202050d141014201648e98e23000e340c3698d1f014a094a050c05923a61b8436e80c122da028412b827e8183095c14080a7800e0d5c68340a3814e03a439940a1a1d608ea02cc0a100b235946b6800719ea1b8436e916d0376358c6b582350392082453040a180b2028470a8de701820c5c051864b1c4103066d98de7000e34240518e21018245b46cb40c188ea01c406081471aa903060e481790182115c121804f2431028e6d98e1b0a06379c0038d0922da365c0e481bb1bce365c37086d30dba373c11a820914a900ee01d80668143016436980a3014241040738deb224238d2073c05901461b4c050904101fa039c08140a5a0820292081c0590146028408486d3208203f48a080a481fb164c0a480711bf63714721804f08ae0304053872f10b21dd407e80070376347a07ec0711bbe479c0be81e5040e082c8698d4481cf06bc05290eb22da01ec37086dd0da21b5407e40a5800e1e32050c059000e028468781bb000e0292050c0e7014601640038123020602840c08d17037701ec36886d522da06ec031418188be164c0a486850cf2140c0c082d102aa4504038911f0da625dc8c180a702e61ccc2a580e9906a202429a40a180b2040c12980a101d23762050c0e70d0a19e42818dbb030236a4050815505a1094e0038cff209236ea081c1af0205048e2c98149000e1a1433c8d1f1bf63714726804f21a2140c0c0916d054a0b446d3815502f207240b981b70a961dac406880b0a65039e05180590b26052403880070666039c6878db51bd638bc8b6804f21a2366c0e4827521d634ea073c0590146001c36980e702460aac67e8dbd0a0625dc87582528557048c0d7804f04a643ac00390490da62b248ec917884a7117c0d7807b0b26052403886e10dba1b4436a825322da03f611e80fd040509d610980b921b1094e00390491a2e460c0538733106a202429c4123835e0ccc2c9814900e2001c68f8e4d22da434409190eb1a89048e6d380b90426048a0d7c07b000e1b4436a8d0322da06bc0ddc017006e46fc10141af800e018c68140e780b2001c08180e7014233f46d480e984ea0abc0dd40e780b21b8434286790dba05540b282d101ce06bc8b6823522a1028602c80a30206094c22f86850cf2028407482d121d606ba074c45f014201dc051805904d202d415580e9055e09d2155c00719fe119413a40a1809e016408180a30b26052403880e7037634bc05c80a1014d094e00386e10da61b7436a8d1f1bbe479c726916d0a0608d46d38209161d040e0038d031b92040c13a41239b8a369c02781c921b1042636886d50556475461740a382121b44051826122510426051807b04c211cc05a40a38da2028c058853081cf016407381bb0246040c12940e78dc21b7411c86850cf20b4400386d319fe37246d48dd91a9a140c15681091609028e02c8007014602966878dd305ca43ac6e98deb0dc21b7436a82391a76082c58b40a380b21b4c07390410146040c0dd90eb01490abe01b90f2814b1b4c8208007014a345a0ddc2e500b2164c0a480710dc21b4c36e86d10daa08e40dd82af041602e458788b51626140c1fc8dbd014e05f48f441bb800e1b4c36a9049037633c2081c2e50da6410400386e10dba1b546818df30a0645b411a8d91161e08348698d3081cf016407381031b520b948758dad1b5236e437086df0dba1b5411c844f1a56107c1058b0c82070164073827521d611d436985490a9614bc2c986e10dbe1b7436886d50472113c15982e5020637bc69f820b16262c3c1fb8b0c8207115c1628d310182040c8ae8d20858b115c172804f029201c436a80bb083e029c586872d0416083442b8d910fc200ec24083b300c90ace2c98dc91a5e375405c845707e909d687582538dc21b7c36986dd0daa08e4227825305ca0abc13a8def1c76082c2818b0e855f1b8436e82390da61b546988d410a06042458742758da61b5420f8b0d1826082c2818df284a71b8436e82390da637246978dd91baa140c20f8b29021345b469440e78b260524038800719fa344c67f8d03009e030422b82e502fa029c39788590eea0794103820b21a633c202cc0070cf21b4436a868300b202a4057814501ce35cc6bc8cf51aca01d4027824f240e453c6c291d1055e0804102845f1ac6349410380170062042404f80bb1af6244c297815520da133a084c00719ea108420f8d75207a35ea073c0e700b21a1433c815505a237f41ab82d481cf016405780a9000e1a1434086790da21b5415980e71a1e36d471a825305a2355c15681091ba6081401283670b5e38cc81f86471c55042636a82e51775039e02c81590d0a19e412982d1056601640a280af01521a0436886d5021207848e882af04020814103802501ce06bc1b385af207d06be00386d319fa33cc82482ad17c9039e03886810cf2039c1b385af035d042608482e504ea0b12084cda91a9a0ab408442c58da6) (ReplayFast.packedGroup 6 0xe6400c83a29b3f1cb438886589b370a1c3c6829e9b2f1de43984d958c1e34a26c8c66b0b09362e3f5881b0b0a19a42564d8980de01cc10c4d858c2e34826c1c6ab059535fe396876b0be135f62058cf88f4b1e9485091969af707d417e4d798a5e14526bac51f0816144a6b8c5211ae135ce3ac87309ae3045428a4d6d80e201d468b84950ffa35ae3f684ae9acb11f430b84289ac7126c2894d61822a357e25085149ab70c0c37a4d5989d215a26abd1b3067135560b380b4843309cc10c4d5384ea1e9a6a7c7df0f0e086a6a6c76b0e59352e0fa86029a931d543ad884d1a8f1b6432d90aa9a8b216c144917705d535068d486ae9a7f1fe468b4d3583ea0bda698c28905d534ae0c281fe9a4301d40378d209a5301d40398d1a9a4b46a48554d2188fa10a268fc07100de04aa68dc56f0be1345e24a850c8eaf1d8c3ab4d1580ea117c3d84d138a3e1462687c0430131343605f80b7017a3b92153c159054d34262ba86009a0f033c8cf4d038a8a12842894cff82b6033c08d4cfd8c4a1142287c50f0b2500f601e905299f3128428d853b0a2533d606481530262046a40ec24902fa2072676c0bb0066108c04640d58236442406a851299d30564676423182aa0d2c0b9422f99d2434c09d803f046208bc0ba80e50d32156a679c15702e50fae1f5806a99e300b402e42af8afa0aba676c25b016933ae2bf868c99d3434c09d803f0462026407285290d32304a672c0770169321e29586f498cb0dd41b9868c983b01cc125910c98270d741aa86f4980f11941d84be187b201aa5efc49909792f2e87b81b697730f441d84bb58042036a1a8c3510de92ca601583b908462c3e02d8b0da39e022a562c6210c0d2546196832f060a2542543c0af02d9277e2ae817092f709641a5828092ef14a437a495185264232489c31f0169219e0b1886691f718fc31e88f78aea181a45ac4eb093242f2434c475109d219e133906885cf0a2417348658846022a420c3331081209e023882690c712e41cf48618e2a1cdc11b485f853e1e443da8336891741dc0d5444188ca122a0a1c143088202621a4c34905bd21761a486f490b345dc42d4857804a0e7241bc621106d213e133863e908f12e41d14319a1ee0c62422c4732085210e0ab8347223d210615282d484a702641298170907f188c11a416182c243f211bc147018a45fa119c2370de208ca41bc1a50312181a41ac6150e5d20be31086f4905341ec2c54827897220961b4839e903f188c11c481d811246f40f34817a29a017240ac6d90f560ce2406c36f06da1a32405c267065d202639b917e900f090c0e4878b817200c4109878a90031dd439847f7840e429a167c6ab05910b1e163867f059d1fc606280ee8f1701bc3c540fd80de03f204fc06f013d18b6027862c8fcf41d426747dd86e242023edc07323991f5e05f89de8fa71a5c84547cd808a42423e5c6d5212d06d603781b48f9309248ac47c5800e41223e0c6d320e50176025805c80bf012c02f405b8096016a030c04b00c117c636585f08bdf1b2c2f745ed8d9617b2285c6cd0a15141e36685068b131a442c4458b8d22162a082c071020906de02781b6811b01bc04641e780e6079a083c071020d0226037808887ff01d41ff41bd809e06f20dcc04f037103be02680ee81db013407643fd80ea0ff2200c0750801022e037808a8f7f11f480a42a18d2a0a82151c695054512ce34984b289631a4c25844af8d2612ba14fc695053d07a603981e88d631a3c35842e78d9e0b9a286c6cd0a191426366850885d71b3c17542e98d9e0ba235ac68f0d6912b634984ac8b1b1a442c645858d2216122c3c6910b0d079634b81e48f7b213c40e472f90be1cba3d9c85f0fad1d4e42f87528023211c008475f908e1d7a3d8c85721a91ebe42b87ca8f571efc3de47998f7e1eaa3c6c7bf0f311e1e3df87868ee31efc3b8475b8f7e1d6a3c4c81710291e0e40b88008ef3205c3f84775902e1f723acc8170eb11dae41f882e8ecf20fc4134763907e1f6a3b0c83f0f911d7641f881e8cdf21a4337474b90d220a23a4c86910491d1e3d988368e8b1ecc3fb473f8f661f9a39ec7b30f891cee40687608e032164380473590b21f02399c8590eb91b6643386d88e63219436c472f90ba1b62396c8630db11c1643086d88cdf210c33740118e0a0042380c70100210c6602783188e53031402690e88e271a548c447098d421c4a37fc6a321751b1e03d909a8d8b1a5c36346c38d2e418a360c0452129104603e8410813701dc04d441380fa104a20bc07d082d180e3688602840b01ec10241fd80f607f20ffc07b03fd080603d82008d7f01ec817420380f6080a17cc6d505f1190634b86be8a2b1b4c28a46078da2181a28bc6d30a2d146636985188a271b4c289409980ee026204bc077012d027603b809c897b1a6425e46058da21812304c6d10c11180636886008bd31a5c36045e78d2e1b122cac6970d850bfe36a82fe85f71b5417d42f78daa0bda2c9c0792039047603c811c823701e408d453987e60482060c07b018114de003917287cb00f41f24535800e347a298c0071a2914160038d128a03001c6874415800e3432201c0071a050fe60038cfe87eb001c67e4365800e33e218bc00719e50c560038cf0858b001c67a42b3800e346a157c57b004d0aae3ca8275907e))))) (q (q (q (ReplayFast.packedGroup 6 0x20e04181a9125e069447c869d1c9a08441878f3f0d3a1a3c45c8f1500f601e442588490f261cbc36686670d96372c6a88d6f056a09240be8147018a042a108c083034a23e445c8e4d015600744508271038209fc7828f79055a3eb20d4c08311f2069437c821107c61a8c2f48859124e249445c80ab00260074450827f035209c40cd81b31e75216649088b9015a02ac009801d0baa228448b827f092224940d48271033611fc7ab43e38df206940424083834a0f8c37d8085010626821f1c08307c6268241bc19b0b190f8e05483e302dd18be03e807b0c0a02b4055807d00f623ea1f1c30907c50fee2b6869120610f8e37c81a5015602a4198827f06bd0a462798e48851f0a3c765841d1d8d0a3e20f84211e1d0846055801d0381083e6f48550810b13c47244083834a393403e83e3041e21b41088883121220dc84b8901207e1a3c36780ff092a1b6442d875b0ff21d2c68b8509010623f4043812a8107117407f903f10d601dc036807b00f21494445890f03c60fec7678ef510b2020c042814f0cd60a4414785ef0e0218bc8eb4837a136241407f807d00ee004c03d80791e3a3b440f18087041a243c47e88371e31084672681a507c6083c43688c110e2084430c909b11d21a3c367902e90e71e348cb42118d1e02ac03b807b003a01e407f828d0d9e3c747688ef704221b643cc82e9055a070478d4871910221cc34786cf0db21e3443888929183083c436801b00260372445c07d00ee007c009862121c121b60b5886d121121f63bc84ac90db1a740b588eb232e1e3442a8f46841f0f8c46088db10da083a438c19f0e2521b634786cf10e221b481b884b0e5e21ce30e889290e3152c34786cf10e61b64397878d109640dc8cb887090e714ac056807d00ee182c30f88dd08a24374227420f91b6083c2a586cf10e6135443e487390e618744af487d8d1e1b3c03e807710fa1e242a984772036212c397860b0c3e237410ac52d089d083e0d288db0d3a1a3c367807700f6222c26a88812156212c3c8872f0e2608541078edc918304942a5909090fb1a3c36788530e62406c81f43e39166231445981a51c9a426c464807d00ee01e443788cd10fa03fc7688f271dee126484884e91b7a3cac27280f7117a397c85e83e31182107c79448cd8d1e05ac46690371162212c3c89196918b22c4437828d0d1e231426e82a10f2e1e343bc8855095e40dc24a904aa1c311442278489073d43761c88490a1b70a8485dc78d10aa42aa836c077002601ec00e906ca12b01dc03d9055046513d627a84bca0df161c7a8c75d0f293d1e35889458b8216e42e689870752251279fc8ed11413ce614382a09e2b187449248db8d9e1a3c81f902f11b5243634e869b121939b683c8712834b069416d49538d1e254a4adc56f0b0d254e8d488ed8b9e1ac2439c68f10e624044ad91a9206d237630e8952834b39340558013003a1be403181c1212a0c241ab834721763c5446e889f1e7206944588e6d033623b2736c07b1cd93c5603e8309068e016437c869721aa14ac84d8f150de93ce6009801d035641ba78ac60b050e1a54150878d2142436c36686d89df30fdc2f64e6d9e2a3be41728f3f1cda073c7a84ef99e8e3be41568f38a1b7182c34a891f0d9e1c1286bc5c50b0d435600d801301c143461509075219f135c860c495095d42ee00d801311f2236c34a828905421e3407086cf00fa016434b852b0dea182c36c509b80fa01e428e9072a12f33e448250958036004c06d5091815205ba847c3f70be1422e2579081854241d63c687f29e2b01dc03d80791d9a3c541058f16a0e7126c28c506f80ee01ec1ab82329acf0a0411948598d9e01ec03c82eb1ace2162836c1ab047520f641e872ca0d31cb4831c75d0b09418611c905b81560a0282ac013003a06aa32bc72d0e22195a829c6cf0e5d412e03e88c919f22332824c6150c1a262a719c78d1c6540fe30e890aa07b1244227502f851242b280ec07d00f2405625085189f5700ac02d91cf0369393600d80a901e9392635185949c8b12546b5cd6b0e09390e6cb84ac9c771b343974e358d1e1abc425881b0e5e198c2c34e3390aa1ac2717c25d0316070a716c25721952a7e55c8aab07022a7a0c8c19103261a32715c68d032642325dcc369177109f61ab827c9c47104c20c851f1abd38860ed8f8e9c3f072c0bc81a09c37055c05a4e1986ae0a0a70bc1590169385612a827e9c2711942464e119f5609547e04e0f8c2a37126ffd02b0d6137f62b7858a9bf7191405a8079211937de8d4901a9be709cc81c4df18e2221426f7c6f70d4613c46f5c2d50b293456015841f01151dce28183fc83d3082c0f44401808a03820f4c089237a471a080c147018a0412004c45f0bd6093405d841f01161c843b987af07fe1004004800f1a2a04040f44de98f121cc26f3c6210c05377e12c832e9bbb01240d54dd98092009a6ebc5770d521a326eac24102f608240f34da788d6369a216c087085a374e3ab812c873713a4277839a9ba342843db4dcf827e1bd26e6c31b05260bda6e4cdc914e217145d34dc98b9e17045374dc58ada161a6e0c6f90de936f629184bc9b77032408d40df81ca005406f4db98ea6203a6dac49b217936ce12f832e9b5b126c25e4da988fe154a6d3c371076136862ed8640874716143de882c8733) (ReplayFast.packedGroup 6 0x182c274894912c122463778d611122188c4c486950c16250c39649898d9a25e24a1c60b04ea248a454c3851285224649f8891117e226c34a86ef0dc6182c038807500de25c4366872d0e621d8c3c184291a2e11dc6ac8960912324fc44d860b1a421f7c3b187871122188c4c448918d2a25c4366872c8fb323cc49f889b0c16224445f8d210ec61f7c3c387d90f7a22a24c4c60b12452576305897f12ba188c494497f8d2a1b3c396495d8d2a182c39686cf116d22a634a860b0e5a198c454892380de01cc46c897d132122de0378073124625f445b48a9927e182c31188cb21ae22a2448c8f3127e226c37786e30c1601c403a806f12ba15a423b816b08521f7c3ad889102562252448c07500de182c44d847708521f7c3c3875b00e201cc3118127112221ec4bec19f0435257649f889b0c1613a44ae897d128525264bf84ef129125fe268807500de25fa4a1c4d100ea01bc277894312ff11ec1bf84290fb21fb425948cf9196233a4bec4d111361a54305807500de0e1421587d90ec61fb425686650e592576305807100de01cc4b08623118625740cf821b0f0a1d640b5812b1111232e3118988917f182c037807312fe188c46588bf12f934a685082a292ab0454890493f8c1624fc6948990927f182c36588d18d2a3532451c4fb09ee250c1c2893e9137264430588d11136188c31289551a5215bc41687bd21ae228a468c60b00e601bc45fc19f04361e0485087870d2a0a7c33386d89137182c45f862111a234a42b7882d0f7a435c44d515185260b2286bc19d21ad453e24d8dbca29b16dc0cd861d1b89452e12b81c6a293206c3b65147856e07128a2c1830389450e30a8584a27b11bc13085fd0c7544e60b18548924f05f449351378fd612ba611c5c10b72308a898c3851bf944be30686170c2a324a892c5c32249326630a8e0f0b0e15bc64c512d8b8616ec2e68cd4a25331d43158c7898e731cc2dc85cf154931ce55385bd18e5449e8928c6f0b9e2a8a892c5d10b9a2b6254ec38507062a72891c179049e06da890c49b0a2936ee0af8dba813f02ec22d809ea23f1a34406911d8af2009a88dc363083a0ff2198c331065e0c04846510f8b3e1d32363c18b0d8d44360988592a213055488f51058c4215ec20486008c7300641b589968c6f18dc0598638a20707d411a51018cf619cc34086872172095c0e150fb8086025a87cc16f11fa05b287ac61b0b09242e34d856d12161ac2879c133013143c624a84aca1db18543294de99bd2154a874c511023919f633e868b05a14386139833ca17705ac16f50b5842602321acc8510d690d461ac8350a12f05e40db5091860a0472844c78d0545412e35890b5054140fe8838058a06f18740cf9033854640c67a8858ca03f09248aa501b893236f229cd21107f1140629c85009caf3acc2108e569e8f42ec8cb4f3f8a522f7a795c66105413a062b7860f0b0d37366e68e809e4f15b42c24f1d8f220a8a78cc40b0c013c56312809508a53c3e0a391049e0b067c30e858c8e1f1c3c8cb4ef7805e016c1c4c3890e6a1c5a41bc61d106d3bd635282d307c53b7635185e890bf0a1c42f4ed184ee0cf2765c1c903963a4a763ce0f1d2b3d4414f4e6d8df2392272fc6a307c537360e48e949b97148437a4d91a0ea465a6b7c1cf03963d3a076d0f901d9354618182f8932f038406d89878a5612f201bc03700cd1d3623983b083d315d43044105816205ca005c43900070dac208400185ca082c00181050002002c0f440038e9a44cc3bd87270fb6000c044495f860a40ca0f4c24103d11fc60a387f0928f128c1bc868c925f005c06d4927849206f2492c1391b75248628f84051a05245e277901f0ad124463b587fe921f1d2c3c7490d86023732485c84b10361612484c6d506021bd2482c49912031aac34648fd8df6422247cc6a51b4123de27c90bc91d719ac14f48e98ade161246ec65f0cc2422a46dc4a11b4e144a466c8cd0eba161c32e866b0d6242d414f48cd8f2a214414f86610d6123260ab8644918b18540ce829f0f2a1e5c3ae87790b0e19a425748c19072196245cc40b08a122b685087bd1b220a82455c6e50dc6101c22747bf90021efa453c30b0c4a025411c48a580fa01ec47b48a18d2a39b2438c1a510e22284351887091431be41f1859509e6176a438c5d910e1220e7bb8f870bd63e42438c87101060c1c0d2807d00ee01ec4508883114e188c30388a5047208ec302856b0c2a09ac0cb86290caa20ec2c348a7914e02b405588ab0c7618ac7f64883921a21c40418307034a02b4055807d00f6220c7d38fdf0d62212c40d88ad0c7626542f58fec915b01f403b807b0c46181c4c3823b0ad618540cb8586910721c4055801d0382020c18381a5015a224c441863b115a18544854883815600740e0889311063fb2456c88300ee01ec311890b047208ec13581970caa383c41dc7bd1075220e03e807b0c5218ac441890e914321c4055801d038206944cb8911115a224e0d98f8e9107188c3024871834a16c4438888307c6224c4cb85bd1159220e43888831127173c2dc88a6910721c444186a31159220e2d885d10b7a265c4a388818df20792438c8710d4225144364871928a06942d883e310db22b42e2898e90d71a5410848598d420f8e37c85e884231c140d4d0a1053d042e3978665095d)) (q (ReplayFast.packedGroup 6 0x462438286611a8948760cc8acaa437476c4545219833629b290bd06f05454856149832505ed484e354911ea4231a54649520f8d2a32c48fa8b3ca41b1a5c36a82930d4a1a32905c199042d482634a872ea40f183c6ff88e890bf09b442f52058c3a1cba901c8e910fb21f44104a4f833e06745275201a0f623a28fbc78d23ed12b626983830959257e36a895ea3ff184c39851fd892a390a8fdc3851b1547e60cd902ca3ef198414f51f5833e460a8f7c199157147b60f08d1aa103420425951ada35a20828f5c293121a0c6c35282d30d8e0b228f4c19d14c1479e36591bea3c31a9416982c88cdf0a1c34f866ea1670c3c85951df833a294a8edcf51054547562e48abca3a31eac8e14e438d26390a6cdc6d5060a04546cd51cd89e215a28e5ce950b15463e34d918ea38b067c89851bf870a184434987310e0a25743ba87bd0856083449147d98a420c143ec5089a1121b628ddc3011ab146ce8d98ccca373067c15151b58c1e46d26cdc5150cea1bd2649cd9b0db12d3e180829306360be2597cb4f0c3a186c5974b4f969e187c64951b58c261844595421ba04e086a8d9c4d511b946c61358234a1af118c2b448dd91ba435a8d6c7790965468e1878336a333065c14f51958952046428a518f8b6a1ac28c6c7970f1a1de436c86650961242e30d890aa31725bc25851898d2a34928c3c37108d6104a8c2c7530f69460e365856f0c1e45f683d8586a2f71a9c3464d5b8daa356a052c357014945ce2318490a2d301f424f84bd06d6459606b8026a2c710642318452a2c3137c27189f2865f02c419748118aa22044357515f860e35628aec0c901b5456e3478691174d456612a8204a2ab0084011820501661062874c0af016243a28a9c25f02ba0cb28a7c4d5214b18548525147804600640705131850e0a7a88dc6970dee1bd2886c4a3004d346e3078d1aa05f1b3c34a8615205d442e3678695205d440e25891018ef22082874c205004a10620adc15b019e047286bd0ab109625c63c887eb12e142d633684aea15f134484550a58b822522795c84b0d693c5639787051096428479586b09d8f19a46914e1f8ada16cc30a90689b2f365c2584e0f905620e43294dfd9e3a212a6e9c02705363706252868c9b13125468b90a5095935fe6c5884a9aef374419e40818b9202026b4c019035535862e0902c9ab31a5c6e04d53815e05ca698cd31215e1c4a6a7c62b1965193e2a9864f0679353602484529a930e4c2294d45a1420a8269cc68f0d262e52175c66b05d5348e3658d7e9a4309541404cd990961aba60ec69112b92db60c5825d04092ca606480e293bf465c604497f82a605c24aec6cb0c1e25724b8c4af12df19b415049618d9e35124aec56f1afd255630a8cd8929346a435a49438d3a2d9249fc6cf0d962db249bc5b31d8d00061228000926b052460e40fd809e03f2485c5b51215224e2df8892885b187c21649298c2a435a491c60f2261246e3119102922b00c485a48b98a3e22e2482c6991209233e0168e1e90cb02ec43248cb84b2386a463c0bb16511f6e12587da89eb148c27a47df8a421f7a461c51d12a906360c69146917f115c88d48bb82be43a245bc52d1e29222e292888a9153183c6fe48a38b66383a44dc5211ac122560ac89de836b02dc0da47c1800e1f02448c0710da21b4c03a910a8b3b167488040858dee0212287c15f0a1d050e01f81428d7f097435f48018cd214323efc1150a2d1f6608a85150d1642323bfc4eb17bd1d5e03880731a61142e23a8261016910a685182a0825723cc3bf812b11e6226c305807500de01cc311850b0d9a10a4463896f0fb2067c1c2821b0fbe10aa214c8f30256142c21486cf0c46226c20d807500de14443ab809d1a711f66311860b00de01cc463896f12b2067c6a787d88fbf1e1c3ef450b91e61a54305880111e604ac285893f1136182c69088bf02d623cc09580df0fb301d4037860b113610ac1bd893f1a4222fc311807100e613a46de815921a6126c8868ed30bf23b3a285c60b0a161dfc311807100de248c3c28759025a22623bfc93f1339142e49f852f11361a54305807100ea01bc3bf862311961f64396885b0ec61fe4690842b0a1622fc1bd838512e2250c8a789608fb3188c038806f00e61b343678971125204546b482291a451dfe49f899d127224fc297889b0d2a182c038807500de1dfc6c488cf0fb21cb442d87630ff23484215850b117e0dec1c288c7118613a48a747d98c161b343678429118e045445b477f8a5e1a54305807100ea1dfc3c382750ff21b644bf850b085225e43abc115126110a6038807500e635dc2fc8d68825723cc3ec812b112224fc305807100e610a449b89150c460a2445d8d5305d510a649f889b0dde1b8c305807500de22546908429117e11dc2b489430c461d5a44ac7df0ec61e1c4ae4757927e226c37786e30c1601d40378d21085610a445f84770ad213a4454891b118625fc13a8d888257226c34a86ef0dc6182c038807500de25243ab842b085211dc23d856909a213a445488a3111225946a4812a8eaf1d5c311860b112922ee0378073117625f449a49498eae188c49f889b0c1622fc69088958fbe1e1c4914757927e226c3058895129222fc69087571a3d252644d86ef0dc6182c038807500de250c2b484771ba610a24a1c93f1136) (q (ReplayFast.packedGroup 6 0x20e43a5865504124b2a3b8c7710d6926068a68cbe92b718743078b388ee340ac4ad45098a121e3a108c8230ee240420d4c21103523332108c1a90d222ccc5a3861d1742067c62391eb17d60a1c4c08d9f197208426cfc6d5022a148444d85450a8e461c0c0498183522ccc5d08c4723d62fac5a3819f0c3a260465c8acf850e1a441084981988e47ac0d48b3317422d1c08a830517d60a1c0cf861d1302226c4908547016a0a7c18e879505f609d40f0821704e22b3a623d2c503522ccc6238b4717420c1465c819f0c3a1a44396921104ea2fac6f9901298ab1b2c62a4b338352367c579856f0c1e1b2c3488b329b3f06a46cf819f2431367e34891830b8a2b4a599c72d0eba2cca649c5c514f12cce4948a5692471ef445141a98352336c0d4892323d61be434b86cb236a2ea43bb8bf683532ccc92d8691124647ac90581a9248e2d5c6498bfc83531be43078d9f0c1e1a4438290a10fda49a4967828703524b560cf91e6a59f276c8678bdca4d346e45a1520b8d221be45d78afd173a274c3078d9f172e29cc26b819b23fa460c1c185b103ca2e0a599c9230d461be434b8305022a148480e889b0942242429785450a8e146471583f3050a461c21b80b524be0c7417d81e124d20a843ca879704ea1dac3c4920b1a362ccc50e5269983a2eba8dac60b12be46d252ac19d14a923162e288c4a41f3d4449451e98baa07928f3d1e915f9248e962925b24d2248c6268b2f25a946fe0cf826d042d367e35186910a5613b491c864106f616c49004c5587ee46fa599c4d70aa1248e93492c518aa4b3c3488b2f24b6248c5998b5707ee1efc1bd838524be2cf2491c691165e496c1398923194211f46cf85c515c5248e348925b165e1cb43ae856f23ce067c49488a906f62adc491925f241d479e348925b171a0fdc3df91e706f6497c5cb52cfa58a49a462a8b2f259d3156597869124b630f45908c4518aa0fdc3df91e706f6497c61f52d788fa37a2934d2c524b649b49348c4d25ab2d4c5d4925d84e64972969d26d24ad42d626b8705215a1fb485a4df383c20a4c17b830f1be54ade13b92b6a59b13cc2f352b78b8a195232bc3f304e61a4436c8787043a01fc809872d0eba22a42f5837b256e195a907cb97196a483c2e28abca4d34b34348926d258a496c96792d313861c143f69269164e22d48678b3ca5a74b1493692cd25a31a4492d90e0a59f1a4492d8b4321c31cbc3da90e0a59b1a445908c5516ee47d42e28a9aa59715bc2f751d1989a2d4c8e88adaa5934b0c4ad52c78c562eb2962c89b0a8e05ca715c6d51c5648b2900c6cb24014b0e3c38822934f066c4d352c181b20e3c93c4b3f8d9a1b2c59f52bf850e4af60cf92bb9d2a256a029c0530cb14ae641d8658a56f11dc225526988fe49a295ac3830b8612549014dd18672374415045978ae61a7c31581b30b2d120e24180b4a3972cfc0cf91caa0e714ac08a907296ff0fdc2124b25978e2c946498b7ea3db362c3e383ca9b130fdc1c290f11b121fbc07d876b23da423258dc2d505212a5658d819b15294ace3489182a5630e1487892afa2021632956c4cf08e21522955c03f01c14aa614390d0a3ff1b2c8ff52a789b62df2952c1730162123a549c27304e22a4a8e8d1d10db14a8e236817ea54309c432a465784e6195a284c7f90a114a7e00b802101c136ce8468db305f14a7613986548a9f1b2c671410b8a9e203c3f5810aa53711b420952738d961cba8e3c8510ece165a3bbc287215900460bd80110eee471a763c18524e537de26e88dc96bf37dc5af45078ec61fba215c3f7084a10ac2a6820d1d8e141a932c31b24c932e636686cb1971496e365925a9a8f351c3c6829f0cce19846925299991e0dfc636529789aa136426e89f0a52b32ac26f8c62a41749b455e8b3d04e2482a949d1a5208d40f603b807d015a40f2948c07925014a3e93c82f6a51b06540fb80b4a51701e400e922c97f71a7434d8bfaa513137c4e2528788fa11fc5bc52858d9a1b2c5cc528388fa194a4a4c68f12914a0617c82fb00f649e293fc07900f60bea93ec0a902e549ee1829279004e0444916527985320a6c01350ad8d2a42b293bc27316a949d636686cb1985351e42a8d46a2c7458c228527384aa07fa938c85b0ff24082937d24f21b549b63069246a4d722d4248526989c237a24b7c96f0a11499e3068619167d49563069254965f183459752658d564542931c199053d498607d9020a4bf14ac91cc49924711e0613983050f021edc80981e123460bda92ec69524ad496e3668cc4a4b3066489851fd8d9a47f292bc72f0f6a0cf292ac61916a9494e36a80270532447a4fac4e309be27d2928c36b082d493e34e8bfca49b12f4925c4d1243f487c32d866721b5025e01f80969bfb37f435a4c93833e324a924c19d0545491e5ab861d19b5491634a87550eb6428436c92438cce0a82913c6d5244d49060f08c1ca47f067c108523d833e067452b523b833e486a91cc4ed097948de0cf9210a46b1aa42bc868ca467067c0ce8a5ea46314a4048922f872e114a916d08d05f2097c0ff521f8d1e487a915c68f1bee2fda52ac19f14a935063478d40a45313445ef50ab8d120bda6f2cde52155489e149890488530a1c214812ca44b066c539408196161a740408a60a447147424d84bd06d64886023839ca43f) (ReplayFast.packedGroup 6 0x1e060cf8783033e1b2c9088bc28caf2e5c95f8bdc88571a44040842b0f021f2c44d92750cae327c661838521e21fb459787048caf10ac3c0889b01021f2c1828656913710ac3c08cb68f9714ec44d47818102149c18286d50c4e446a215c8a9085612160b580808857153c6cf869101021f2c65b842b18a6330c397885b23fa1ed43fc837b070631dc244878124ee12123c0c52701f6345c1f98133089510ae2b7854f1b3e1a44215850d95f61cb43ae8ba088571f2c65b854f1b3e10ac3c084950a191e063e58b9b033e2e6c694878088572a841d4842a9543310c95a8c32915302040b589f5010202140d386f709e22a84040855d11512a860408527060a15a40b3854102624a2c17c922d211a0aec0c9928c94371a447218383164927d66f78080915302040b384f10dee0c14293928b0ad2083c192813105f11e0e1c188a88caf331c6c48ca28a1b2d6462b854f1b3e1a44040852704e621e466391ff0e5e1e0c3da848501f6143432b819f176121e60408305022a0be4846825f02ce21e24e5c3610fc524460cf8b8290f30c149458081016a101429e87de90ef0e0c62e4485860a468c17c442b98a6313c2d9862b1665083e24280b4835324448104081810233340408cdb041e1a2c0d48081085614ac43c84d109c6458425e887701b20e3493c4879841e0a4c4e5420f841e21e4295926d060a4a2c0d480810daa27d44868499120a064c50d84d122c212f41c6839524f5286e365868f17522d4c56d86d91a4a06648fb49f5a4da06a436580811396138c4eb8777139d272e04089cb0351083e0d48081041e2ea446e8cb093971b2c5a98613245521e60d4808110f21b2c4e549d189c628624e5c68f23a110ae0d48081085621e63098b528857083c3478ba916a6351c0cc8ada841f13542718a02835302040d48cdc8103083c0408cce841f083c14d82990d1606a404089cb0a5610ac26884bd01b227444fa84e3071a21e493c49d19336286c01384e1071a31da215c20f010210ac4e88293050a49ba4e8c42b010206a46cf8b550a9e2b3a4e5c08118aa272c26a8cb49397083c14980810856272c5ab925b0c3a48dc5fe49cb841e020462a868b1ae214bc149924f1bc910ae5d78081841e0a4c14289d10856272c2b7860f010110ae4e8820f05262bf45b2869d085629ca4e3c6cb050a271a505c285215927464e8820f050a06a44e58b5893a306a45d849cb8c1e1b2c4e3c691247d26e6365927090bf139486d45778d4e1a341acc5772239083e1078ccf06b2083c42f495d8c1e1b2c567485f8c1e1b2c3488ac716951f2e59f895c86b32e8c107c20f10be1f2c2718a1c841f217c3e584e3041e0d6436689c30c1e2b3a4c0c61d159d10ae2b7860f188d083e42f87cb09c626c44e8856f0c1e217c3e584e309be13441ac86cd0d22083c2958499138a12f48ff88b506f61dd43c18705138e1ef4215858a8f970d64366885f0ee31a44852435990be26043e5820f0a5612643b8835909a2138c25e89b914160dec91d435993021f2c6628771130249b43e5885f0ade29541ac85c70b922b0c1d48aa086b30d642c34771930249b43e5885f15e22e644e584e314d6066c2e48770958716d45614981860a083c24c89810d561a64715811524b62d7c9338acf16852d7e18284990d561a64715811517392cfe182811511360be42a38545064a37ea582cdd7246a49ea4aec305022a257444d498190be083c4c08b5f24ce2f8c59f8b0513721a74271918897c72d7c24c852b159e493433186670d960dec8e548a99d2a22a24c0c20f10be26045afc3051971260657889cb09c62d7a42fc1a91302217a567c691158d26063668d9f0d2226045d84ac7833e42224c0c705246634a242fcc550d3206a46cf86d510be12643e58b9b24ea2d040cf8acf17c624343558ac703222d040cf8699060a4a2c36a80d9054649ec3ca8dd70eba26024adc4bd06f6486a42fc85f18aa1a640d4830509321aac7158115198d217e62a81a9060a217c4ad8cb9918604544aec5471b65256e52a8b9a90bf06a4182813105f20c3c5ac8c5717fe2ec442f8ae4841f3154347895b1972083c92d895d198a1c143f690cf1439257626a8cbf12ba479c3b84cbf89aa1a3c2e091f5244a1dc2107c20f0f970c1494587ca9973183c923495b92b63152623c5c923f1083e62a868f041e496c8a7895a92bb1724530495b8d1e2cf465a8b9723aa47d2107cc550d1e256c26a820f16ae491c6238bae841f31544ad84d5060a045484681e10d1e1b2c307895d07e61f7c297820e92b70c1408a908d03c230fc59e8cb512b62e5c0cf8cb898ab06a466e81a919a206a462a8b588f97045484687cb245a1b1c1828115211a064c17c831f113615149464c5598aa32fc0d48d9f20221a442a78cc70e0a1fb48678a1ea023367c2a78115169e37ce5d8923717fd315665f81a91b3e1a442a792c518aa2d0438287ed219e270262ac1a91b3e1a442a786d90f1a31541498bb1238a2ffa62ac1a919c606a465f92c51b3e1a442a7885b0ff21b643c383051762315c663819f18aa328c2968df301f6195c68b4df39b3e42340f091bf15c9367e30e860f16a932fe0d48cb699731704964901296bf18743488b5f188f067c6a34b5fa50a2d7a5d0c92914bd2d1e3d7872086b31d741ac4b338c3a1a44397885b2306)))) (q (q (ReplayFast.packedGroup 6 0x135c4e04b3589c6137459a51df8da218846ac50a9893e12f23b5c56f0eba1dac85485869c1f383c2f651d5809231528e8c435091d472e37b84fb0c8146fe0fc81ed01011f4631282828ef71dec3e84055809601528dad0b90389227603d8077046622728d1c07b04ba02d2587c3bd08422c3a0c9c20103fa064c3005183819e22ea1a1c34f06861bd2154c5fd0551448628e9120a2c302f402e515b840e02228a7c5751a951efe30b87bea23b045434582f8a22b0c1417c50ff89c6436a6f8cdf10d6143be344867b059943861468311056942a6854819703c208d269ac3031a69430e6a581f52155352e3118d4a9f5b1a8c7d6495b812a256a3b8c60f0ee12a862908aa0a153183c96548e98c1e23a248dc3031235245605c89149173188445c4e1387ae384a2f7c51b0bdd34962908d249b5b14746d64dcf8d2a456a623c6d5188d18e61bb8638889b0c246e7444b889a1bbc22550a5877200bc02d4f0f80e23c3a818cd77232d40ae3489204a02709ec05a50118c161c127d6c4f10c813e9685b90a3232d355e6ab86b09edb125425790a9216d3d2e11e823b04f60812778ccbf04fd3ba603b807d08a13a5603c807d0a310cae078832a9c5703c41664dfb8d16360a6f9c67f25592546182807900f602a405589512521000605c8000922714844894deb8156009a6f2c4950961244e48985191a06057c05a4dc1882e01626cfd11500b136260a990c49ae30a5c8624b95972a315a63ec02702224a02487c4e318f9085e0f182168bdf14ec6af4315921e17ba137c40304de0c526b7c6cf0d9630ba60fc6cd0d9e307a6b0c6a71b8134e603c807b2119315603e8c549a63058c17c45398806016429c83649a530b7c1644d258226226a480c4a11201330e0c08516997f095412d860299733eb477482131ec10fe613681de84df43bc137820b07f121960198864993f05748624c5586d6009a629c25f040914e636890e30a71313e2f581e6988f009401086d3218a43fc0588c339c1201625f1c37708212f6e74f8fb5039e3e2a5e1c6951a712e8613181c2973711c41d84b9598620c445ff44a98a4212a40898b9517334a6c28c4b958a42244c28a8413022641f25bac10f0a292d7e3548b230d192d565418a8f06222a6a5a1c1991a61286e50d8e6b1ade3cf259fc19903b92cce0cc871296470a5459944c189821a3250dcb2314352cce14b8026965f09940e14b259f163d940e58e9e964707540e48e78960b3a847dc81cf1f1d2be635584a5052e1a32563cac7252e4a52578c09504292b3e355868b0591258634a8960958f31ec65b84d319a12b0e18889e294373de46b78e8c93eb0a7440649c7808e03824dac527223525760658dc0865b055c196483d907a3de40e98e8c82171a4c085495b8a5a33f2489c5210a2522ce1728f2291631af47ea489b8952145243bcf1d107120f60e881db1cf1195e13b883c8a1b0c74489442b810205ac32b842b0d320c141498a1a885749b432b842b0a1a21dc92d869115f21c14850924914b9143632b887724b649b4215850d24da256a286c691158e2dd2215d26d0856143445988b10ade17045cb819f1ac2198495d450d8ade195c936842b10ee496c34880811136143435584d10dee19042d8869123ce460a44dc42b0cae49b4355887724b6020444d8c5710ee4b424adc69121c1226e26886910dee19042d891f521c22dda43cc19f242d21de14988788caf10ac26880811136195c43b895b21862c9a4adc42b09a2226c32b808110ee256c63c84e51439256e04084d110ee149c4ae819f0932256a4aecb8309ca274a32bc89b0856195c459cb3d09ba270a32bc89b085649b432b88b2917b27242728b7a916732d426e8a1c8caf195c458c4dd12ba274a32bc5c10cad22a645484d909ba26d2454cb2309ca26da44dd26d13ea2d642a78df2886710cc37a48779b6a2b0a437c6a70b5d217e818829e8857121421588a910ee0204293868b138e12f444d86ad05260b6414c80d9035a3d940cf885f165e487a42fc293050a0e4496088b310de22f434e885e913710ac45488770102149c34589c7097a1ab414982d9053203640d68f6511624b04597837b0d321a4418286d50c4e1bd444d85c10d6a212c40d85850cba2b3a458c07b00ee22c47d2820d1de12b3e9428d2490ef10ac43b83050d32286a561c5270722122485e849d15861b8c09d84529587149c2b4813b20e2112a550c1150a31286e24c86ab026238aa454c8a9138e10ac67180810a4e126425e8bb106f648cc90d48a9938e020437b88a90cfe0a4c6f548a9938e10ac43b8081060a149c36a911b0c4e1bdc34c8499116a036445488f890ef04c443b49c7885613a404048a9860a4a2c36a8b0490ef020418281671b651f2e16f82cc8f073d2c7b685eb1ee91dc62b785ec88571e0c215925b0ee11e0e3e580808f030e1443b442b88561e043c1489b81021a2c2af8d708f0702043e592751b3e0a4c34887831c8a331a3c1d2751b3e2cec5ca923717b51e0604083050a4e1b5488d860b052619fc3e5878102d6496c3c1889b19691e06040829309e21f2c18285270daa446c305816b0dee19fc32085b1050a1e0c4548a1b0f0212544e3920307062c9a3c0c7811685286e5ce849524060e0c5c148a98b622e5c95d819f23bd226e662849514351e0e37b84fb1bd5) (ReplayFast.packedGroup 6 0x1b94229532d8cc2197465e8b9d241f2b240ce920f053d47867a88588a1233f447d382e51e593d3630a91629dcf015c7504ee1a1220bda507c0230032036a502ca0f1409385e03e846d1c2d3b667a68ee71db208247704d7189124172597c2931ae11e2e5978602848f091c3c5459d8aea175a260c6970d4a1be477a90b123c20b2c1af859d09814cae0a9816e907718542d9856d0ca620ec2c2421b8c3e021c10d5329a0f24962993c19d15a544ce31181f50c0d3e8e45c838f004e15f40fd8e1b88162b12578c6210c4a0202393c62515e10ff622c81510f61099e1338e1a820f116405d841f0a06041c3a7913302121c9c1fe800501153d367a68fa3041a3d727a6c21304163d32992c6370c7e11bc303532380ee0c149914e1584423852991c09118f94c86203931f8c423422981c02f07724c0a39dc4630e754c760c18ddca63712349878491260f189447e473b87c24c1a0d1c1cb02f200b498181a30e761c7298cc62b15c54c5e05a801f07614c5685c81c2a3e309548f8531387da01aa97ec36925f94c4614083510c4a09fa987c48d0a4a1242986c4190826147c28a45ad8b5216b434646c79aa21b1c17f5161839e458289ac25b2269313e1268c4ea617064410253098aea17f42d75307885e1232982c3c5017e116402a51f1843e09fa3f8c45706c60ffa132c26523e11da61ee806a837b06f43b487f0a1ef43dc02e4dd9901a3762981c0bf00b94c062508418a5ff0f4c03452fd87a2443a653c4dd09c6329a97dc1db03aa3dca561cbf7189a0c4461449c193b62b0c4f5415d860605724dbc9b713814be6229852d01bd4bde07992f58d56133a5bac52116e94bce29684489f5702dc7d540e3807e038a6c1c2df1b054bb621a9186a52b1a5c16b8e0a9e77010c94a4e779cee3d9c7c781cb1d4139de73b81d3039a39aa73bcf3d03b239e20aec2fd02ba0bda582c83d1609330e2a48cc3016937366e68e771e764bb46e68e771e7639a2978ca65149e2a5a977c6a309da190273bcdcd03ae07640e68e76a5db074473352eb8d9e30424dcc611137145ee24c917a928b11f42a948a58c1622948244331928a0cc248fc91f12320fdc49552e980ee01ec40f4cc38da602b4054807d00f2330a81ac3011a7121b631188a490b3189481a41e980fa01ec0f4433190da0cc42d880a91f5a05ca198c5b11dea0cc40d2885910e10cc605480ab0b623bd403d807925c60cc433f834707c53cee0e981db03b23cea973c2931a714b9603d807905260bf2971c07b00f24b7a970c07b00f20c0c17d52df86020bea96ec02500460a72937c6cb0c221cba12cc30304420964846815d0169458e2e4926e91ef23dc1c8849d22c54b6e18192db03e24a3a96dc02702324a0296cc29b08014b0e0fa8303247b026411d458b870a23a210ec61d043a4b0c2c5521d8b8216e45d24e3382ae360a5cfc0bf017a37b2579c69d1c6644c2536ca6d173e066c5794b45a47a48745a252d18d2e1762967c3d70bc14b3634b85e095df066c57752cb822a2d3a964c61520654b163148d4a919b185446652c1886a118c24652778c3a49da95fc1f512194aee33886750a8e03cc2674917922e02d295cc251048637e295ac179048606e2687c43f1a1d4a5e1e683d71c51480630a856d20d1429605f90a49aaf183c9004ca98d3a355a171cca905c54a5634c8824995319c433a815902aa133a48bc541122d281665484e31409283e26a84dd141d4a461d4928d8d2e263a945c6a905a121be43791938752178259fd193167d4a163a4878ea4f70c4480b833703c246c23b5c26b0ed5321e34c830b190d49de0cf88cc916322c47fb52759b163362938c1f105f9215e00b8856a4df067446652698d9a1c127bfc3b91f8133a623a8ce89e8b4ae42c64d3188161f7a0afc15f1a612f8e2508be29b9b3d146e68e729e8b3d140e781cb1eb93d167a281d51efd499e37086dd046a14e21a4c6bb0691294e13b8a52a49b009400e8017060a4a3a924c6990da6147437a50a98a5642a2574cb1115d20674526524784460a0a91fcc3306d6016264dc499097a011c64d48ed8a4613a445dc047097915c634e88ec81a7188c0fa82fb05ee1a2406988bb0c0d003e109800f000a1d943918733122a068c30a857106fa41a204dc435007e026a44dc0c9113548ee03d826122690e26017836308420e2491bc0b700b948b61308204a45748ac7b38fb903923e3a915d22b03ae07347bc522b9e9e074479e4b638d261cba56fc6f709ee19024c7cb63131e2b642d98ade9be306640cd8ba699ab37c432c4b638b9e17042dc8ad495cf2b9c5b18199160d2b9e0ce819b15cd263e2e285bd19a9235e4c788d7033e23c290dc02d00b5486611681a68583071c0e182c12171485e36690aca42341dc895520b818a041a902c19103f903560ae82f301a9000e2368002a40713fc08e51ff92ba036a8fec02b00b547e600a91f885d30a3417451f980460e724fac025004627d212ec30b0c4626d201bc3ed092200dc249846308a1062e0c5825d0381344e2058d12a3ef09940e350d78a7a435c28951f58602145428c846d06d6143494041ad809206b27d6c6f71f5947ae35192cc9c6b170430a86911c6a197432d917c86f31a1c28a851906f24a6a8f3c46d08212cd6345867f099d26de59a89bb09aa26da4e0cb3b1692)) (q (ReplayFast.packedGroup 6 0x1d6419c89a3216e283219cd1970d2a126436786ab0672291c2728a39116a28ec30b907886731e443da878d10aa1e5c3ac90b70672331c996830f0d624e042dc8cc0912b2374268830b0de61bb4370889511da28d400d80da912b4de418586e70dc21bb4379830711ba134444a852f12761cb45128a7314562e7413b90b7230a0cf2512c6cf145e2ecc512935314852ece81882771f4a2b22517cca50ea228f249dd37906061b8437686f306162374268893b183e28bc51a8b71151e306c9a98c28912b22542b44a359f5a1aac24c88ed2036326c2678a0f07a21504591907e9467037c47680da912b22548358b3502da055c6de4a2f86161bcc37686e10de202a487c49df8b82449a4b7c6150c2e305249dd37d11ba134449d854301e62cd4719493b861625ba396c6e1060e0c0c7b693850e5a24ec185937918160a843cb8759146a42dc622493b850a0a1c144890517651cb6183893b13be15f43968f6d11ba134433d901b06de4e1437086ed0de60c1c181830b26f228bc1bd8c1f11da12641038027018e133c5cd88b5146632446018c231811300e144936a94671a546018289232e42b43cb8c050eb242dc5194c0598864cb48254c039806480460249df8e5a0c2c497472d9eda2374268901b0ad64e1437086ed0de60c1c181830b26f228bc1bd82070aea307c3968c0318920a2430690ac8e5b1a5430a872d0db21d743c685850b82277a9c2c30716ed28be80d88ed09321a8c5178faca51718549a84f6d8616037a6dec6a31f5a021463283d7180e169494582d4977318d4684450981fe125428491968ea303fc3a840a380e2140c22e80a291bb237418583070de61b9c5dc856902da055451880de97730c2c2a1896f8de61bb437086f121f11fe61d9805c8ea304a43aa875121421fe44b74a2f993628ba51fc59b177128c624c90471b7928be2678a0f07a2036c23880cb20fd237627484f126f20c0c5178a31147e23746188f6d198d28fe60d8fa5194928c65cb8b711eda2e72517c30b145613c418584e926f20c0c51e8a31147e28bc9968f469463364446e8a309b2336448605379a70a0c0c9bc538b8d9e0c4440a538986220ba29c3c6890595243e26e890e95631854558538586160c1c0ba4c5ba70a316c26b89eca70b134c26d89faa7070fac22945e98bb617a28d9d1b317514e0637686e10b5a0b429bfc615192d4df618382de942b18543068a14a6f718544fe424b849e092c7bb50d7a1ae12328d9d1b31961226e44d834ca6f333d42f74d7981f635e29bac67f0cee1a14345930aa45b1a2433f86850d1606445b6922d0b5d4a7630c929ca3f7186c8fd533ba6ae4dd2999c297266545ee34c917a81a70c0c06942178c26085a933c6d524cd435e28d90d689530084254400182920002710c1cf1c414c1e20e87f0a2231494983426f8da24cea132c5ab04c90976888826e835b1b4412e4189831206b28fec0b723f948de0159236a3a3118c8e842a988de0aa2009c01f0025358e28e8d62a57b04ec04c512d826244b2476c49911d931f61828c7c922712844894f4b860e3d2a6a3c6951a8d4636349918c8953005425452b18c264af28b4c61b256125f630e897c92a314ac8b445398daa14e2009c01312a124063698900a46b0a5491a4d9b8a42366a695c3cd08811e6e022879a869b036c06f80471b590d061a0834d0de917f613085fd1a550fb606c80d706b10f9e1f683e7116d098e13181c6a4eb0e1426a92749aff35fc35a537789da4d6a9bac08126e718944af537187b6443a9b7c52b0efd36d627c8db4a507185c9414e458d2639129b6c6251ab5338e9498dbc891b12342b4473387320e7c02190668517331c07f8a46834333843158ce2801f07240bc804f042600c40378765001e1c8c3998701122a0684145936b8c2e42b29b4c2cf01e928ce30a8a32a6cf244c20680b516eb151c5ba46bf8c461afa9b2c6070c024d8e130863ea42714a425e4cff827a0d4c0ba4863808e218a67cc49b21361b4c34c84e90a7617bc67c88ed01920dac3f391a519fe0a4c9098da6a5274a4c2b45361a5ba31922cbc5bd0b2d211e0238846a3b7476c451535f833a476c49442cb85960b3413193148d8b13dc36245ed84ee3ee20d4c3f7035217b29aec4ed21614b5e30b92d69ad71a4c6b5535b893212f49acc04706d20e729abc62112bd4d5634e91ab8d1e46aa9a9c19d0c2a1a4c39687050eba4284475c8eb12514d460ce934aa69f12846ba534b8d2a1cb436c875d0f1a4d2a9a6c61d033e206c3c8934b91d6161a9a4ce1b0d0e344a85ac69521694d1e2e185c118f524be507857f213e24ba9a2c28910bd16862d091f69e1b3aa420f8ea6953f0a3c7864a9d953a2a7c5585343808e2092551c38516f52a7e54f8a9d06fe2a8a54eca9d153d242637d8908a6830c4461a533f88c610423b9c45d0ee54cf638286630b094436066910ca677188c8af53398c36184466d4d739ae642da90fc0c9023944b606481530239026601f8098954b487c5c1400b8c0e08ec237800a8b772a942d985bb15452a9655285c315a931ce8968c728a7f14fc5ba4f198c423c62983c6710cf24c1a99bc02503fa080c1309104a3c306748f082a29a8313546a053358c4607d4181823aa0731a5481c5333969e243418d80cf1c5e0b42998c38521e940b6331902ca65f) (q (ReplayFast.packedGroup 6 0x102c6ba8d1320e603ec08c80d314722c9c29d807f09ee11d401f82ae8a773e8c1cb88b8894f1b34634821d25d6317c2538c6d092611f429d87df20e6389439947df98be0bb43658c7925d6034c51c8b27010e027469e473398f61b34634821d25d61b5c839922324962e0a29dc4a70926317c636847d18e21b34634821d0a3a126c289922309da4d1c2f08e3e894f1b34634853b094d13de9a386cd18d2087428e849b0dae198c27b84d1097a0dec09691850b0913de63d89111c69129e3668c69043a147424d86d70a26488c26884f7154a31ea10ec6cd18d2128410e8c7118c2129c97586cb18f20bb43668c6908161f7c0698b270a5e1ccc36486670dae198c23a857518ea16cc5c1819f20de0a7a23acd130d2e102c5628f1903f23db423a86a10c7d1f7e182911d15411cce636865b18f62b1c9a38810894f1b2c63c86cd269e31a210ec6cd18d214ec3668c690a361b2c63c894d25d631c410e840b0c4235d428b8687094e045c56281f9041e1ccc84c421d98c61b2c63c86cd18d24bac3318c5f070a21a437b8c6f0fbe0c041818a39186a2c9c5c18273010e067c10e486998be196c3318c7b268e37fc99842ed8d9631e43668c6925d6366c70d849b05da10b643482f31a250bb63668c691c36147424d82ed18da230c3658c79129a4bac62f847d09da488c25e90730a32011c1bd8a3901f60464157842d1a6d386e6cd82ed0d9631e43668c6925d6318428f840b10d20bcc80a48698c42102c70d86050aea21a26cdc8c30d9631e43668c6925d603546cd8d631c4b13b49114d9b85da4bac3668c690d9631e406a8c609a6f44cc59340d59aea34c434380d498c331c46318c6d18be124c1cc8c6085db1b34634853b0d9a31a428d88c30dee1b2c63c82ed093613dc6cd42ed8d9a31a446192eb18de0bb42f74c6f98c64bac3668c690dee1b2c63c87df1472146c34b86c9223646f43118c5f18e20e645938385010e027469b48c398f631bc4618c6d09c627da461c8c30d9a14ec63448c398de13443658c790d9a31a44618ac70936358c6ba9222918731bc26886cd18d24bac28d8e25232a318c461834c9c4b31bc63d84dd13ed31be63d86d71549318623e8e2481ab147c2058e1b01aa145a3c0cc610f0231ba6cdcd7521ad1f7e3ef8d9b0bf21f6293ac2af0d1946f628f882e9c4b0e147124cfd8c461bd21b6c1f10a5a02548de836d06ee33f28dec0cd004d44d60a9813102d942f61c792128fb74af409d80db01be033485e417b806208340bd8089237a1f6a786c623194a07d489986050d12057489a4e539e1a394a90bc287209544de33291369df3184477c5201839233ea8e6c6230c05471e36691aaa20344048a151ad82d6036a8c2c7bd0ea9449e315929ca1f7445c38a916091d7206c3c888ea91bb0a1c46e50c9850e485a844c30b012a189411e50638c2a16cc831486190c247f283cc61b24e941d630d91aaa0c715b4831506b8ada471a832c1d51cfd40262b685b30b093fbe0fa8d7b05f61a2414981631016352a70fc6911c3d3db634682f524093c560d08fee9e23180430382612409365e8c682a10cce19b46cb4ee18d32257425a879a968b107c0da4a6d968a29b2769c6470ca23f2258cc5eb1f61294e5298b189a673f8c7f6864b1f712a9e6998c328f0f1e1c10b49df93be449489385c5154d2f8e2358be285ff144417f4b2f80de01d476942ff965e0bfc86245ed8b9e17b2764c30305ed38ce2f59306811b115c20f84812382023254fcfe90c963ed2147c28f153e3b242118f109bdf18946b84a9994be09cc54c4dbd8dee47326b9cbb926c9355e2498f6e998344cc2378d4a808301040d54c318d9e30c2124c4b901bd079e0be824903cd32a6311857d03e6180a652c30303ea207a624c6952111311634391870a250bfe77082fe8a1701ec2854c43816212424bbc69912ed308e18082f6982b2e6c8324c0ba5aa29cc604c19b033a2bf2602c4a1099d300e80486491f852ece19492791b65219e056840d0a2e146443386870c112dee1c291ad26612d9e33f86890b5d291e22790fb0891187e5238c950c3e2d42523c61d0c362cc251ec5c526a121ce4398822947741d48604a2d947628b49538b8e947727144e684d3139128d636686cf16cd28be348861520a528b627084d716f528363488d56934709dc348861524ad25be30a870491bb1a74825472d88fa196236cc68f1e29173627580de806f432401b43399646009c2be890485170c1c185828b02e90ba63068948851b11bc208428b86721cb42e68311051a23749bc830b0db22ec4150878f22ee0a2c17446d986721cb42e693790606307c185868f127625bc1888a2b173a03fc17487990f461b643da89a292df0c44654493b86220a346e845cd86724de41818c1f11ba30c434e8f6d16e20a1c82590ad12761734608493b916a25ba19cc33906060c2c9bc893b1775268e326833692772f945168fa516c9237619c83071bdd22562a192f68ea3185c9bf4509838638bc12b8232867324ec39688dd09a24de41858307112a0ce4517852f0a12268c51e84dd148d14263a88a0d140e14244e947518ea213746638fa517611d465cb8751194928be0b680f302ae2cd46c1433991da036c14b80c70d9e0ce44e98bb114562e7434784e5170635cc45a8a258c2e2e3219cd1970f2e) (ReplayFast.packedGroup 6 0x3502992d341099d45c62f09324963345c458c4f7f9efe4d4c1de83c31f7d4d4e74883b51d1d3dfe7bf8e929e87277c1594d638986461c6b14eb783963e5a757c36921090f062818eb687773abc7a183c707760f04754534f8da215d48bd526798a6499a9a3c3af268d3abe7a18eaf077a0ed475e4eaf9d5e0f0c7fd534784d202d29a0c0b121f90e7e011839ea67b11fc23d8aae9e873d0c99e83b707723b0299eceb9077e401a635cc5d08fa31aa4f6c9ed08fa27c2996c62124dd27ee23f847b13f54c965fc8c10a4df14a422852178a4623f28eacf8b01ee3bfa8b8d1711cfa0ef47c9517187860ed473d5065a64a180a830c26103f9403e7ff904f264a15ec83e4fff8c06181403e82ae9e873ffc7fb83c51d553b2e7a18ecb1ce2073c7ac4f439efa41947a14f9f808e0e7a7bfcf7f1f852c6673f8f9507723e5a2a8cb19039e154258ccf9f16323eea7edc0af02dd3b1e10f8ec69d3711942484e99a33605ba744ce8b1d8617ac75a4e859d0e3ac42f58ea69bfb3afc75985eb1d11375e809823297f32fe46eb83c5076e3a626ebcea107723f6a601cc03201e3f1c32590069b6b02cc8b84d7997420b3267cd08709212fe67f18e9d077e3f525f5c5231f5a0f4491c4b7b8b6615b45bd4bd98936242c1b5851897a7375c1ac8b5e978f4224399825526152e6684488a7116e1c9c0c2807b00920dac8ea8c7d1a4a455253fc6b11096213440d91f493b301ec03b90609393148408a83788ee301ec03b823a849b22d467c8ce2802336543b88d1b049a0042188c3112339154674d8ea30bd63a1214cc5511af204a20aec303053207c4846815d243d242e24d8b9922410ba617489c914fe276427284dd09c62f1c5ec8beb116a338c1d48bd306f62fe44858bf294ff272434e8dc5242e2eba4e4c9c913b6272417484dd17ba0ba427184e51392371453f8bc919c60dec34788b507522fec3589207109649bc5e74a7f8d962f9c5e2860f23561a6c1d48be893933714365860d26a91abe4e484d513990ba61748baf05d21abc6e28a7f17e606746fe46af9b8a1a74357884b0f220ba46da4ad78c2a2b5a983c19d226149ce347860d24e54bae8448d210e654b862748fe6a2b308ec8ac823c85d3371436582e8a5b717647f34aeb916e31543934a4f949e4bc40cd8aeaa5ab11fc6444db59e722eba47bcdb511ed2c3e05b8b0e8cbf135432f48698a5a21a28dec6d3237928c62748a30a45b19dc916502d8cb640b283cc4b520f1402630a9008843b0c0c10e44a9804612a2597c071165d4b0e09f84b701bd030637086dd047a030411d400b8016180a260c2d3098147d6348933c9ba71b546e94e959d2a47d231cc0230c71096603b825891ef14a447b4e0f8c1a383a587c033161d4a9e2509366835318440d4502d8dae40b2083c14b020d4a3e31192c28cdf1a5433748a18d9e2282925d2e125b5488e93f928ea3bf3fdc7e0864b2001465602383a0a3130e0c1c089f89da737148d54c039da6300a784c6e30dce08d24bbc60b12ee44ba5b0cb6109aa2d7228bcf0901ee3a5a0afc69d0d362fc208bc1172312145c345815ea313045c28c5185879e133a88ec6cf0d962a2a87accb109ba286286dcbef09aa2f7269ec3011a7930ae36786cb1855435e5078e52a18718944bb50ab8d3a0a1c26e90daa0e738bc839509d8a4e1bec84e5079819a271a571c6cb15c541ce0e1825704692176059848e867f0cfc42e432b8656036a837c49909d22252280c50100b1406e3bf84eb0a3a406c267478b9c5e1e2a80dc1632559400e3678c1a86571aac19542c184ae0b027fad09f15f13fbe1c691649fbb064411a4dfb8a361bd2612c6cf1849329e6fd931496eb41143bf4a0589422dd22dfca050b7e16d465389aa8327064c3024fa394862d4c0438c969edb1a64369849b0d191406280825c9e8f0e5401c83f09e6322ec0134f2b807e08f2193c325064e02d2776d0eb1dd70a2c11d4041846a010411c4e57898e0b1a729c8ed1ca5271626e84d91389395647684e91ca70e7480d4dc58b82371271fc6cf20550ce636883389c4b0e2c2244e1b8c2e49a26ffce07231137763658cda984b1b2c6124dc58b9e2b6a6cdc30321852a7e54f8fe097bf14ac5ef4d75868a246a69ec50d251d34de1bd8ce389d2406a66cc523093213a4671440f881e180263cc7e7075a369a63ac4dd1e8d30466088c7a98df31c45c1861522c62aa2608c0d318e22f24608861526a930469a38c70980318cc31a80b4977b30445de8c1126823002634c63308d63422608cc1106222f22631c23920ee0102630c69120d10846108914c98bf15ac8a14c35816205b2593c10d2025299e5338b27083e10747754b279fa6108c7764aa59ca6395c20e84231ca9299e7778fdd08423f52528ca5114cd2076779802b016e2072528c19f14a11cce185873294730a0411a494da0ee3772488c1971b89230e1c289ec90fb0abc6a54869a6da4d5c21548118b8a4a2a19bc33703c209ac45347df8c4a457a32fc38520f2197432f887d21e91e1e8fd8cd889ef137427b476b861214b48ef453b8a763a02399c625012a08ea364c7110c2a1dac32a453b8f0e208a27bd1fb1e55129e30a91aa88eb400c7fa85031e610bb61818fee843b07d4855913281a71b34634821d09360bb43658c79129a4bac3648c71094e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec62f496f89aa0ba414c89430d62212c42687a316b62ddc5418c1f0d2225ba5adc9430d62212c5178b5a95074d245b84a4583f6488a3d0c6b1109649dc81586cd173913562e084d50c1e1b2c9ca860f2179135614c918d0c4a135434c852915062ebc522924f17fa0a1c3d0890919891e8634c8bfd050e493c61787a1198b333c87f8a1c8f430c1c47e93930f4203fc6624a83a31a46ac14c869112861ac430a884b20a62dc406a8e3b1739135626a8615150513568c68baf23120a645cb90251746185406a84d5250e2e728c4c6d105321894292888b11fa19dc3399189204946ae30a90bc96af49dc5ab518da31a2bf430e92251811463693b918b91ba2c2a812c94316e21b3c25344f5a4ee2c2a10ec3070df6409427a40d5881644cc10e868701a9462669a8cc10a1942ce42588358d2220d24e2c38324e923360cb88cc8533271414c8c96938b271430b91889457173c54449c585322ea2429c09922b112c61c284b085330a6430a939b17191d4e69a90b31235160e151858323150a666e28d7f242e186c51589c506f60e045c1829923561a6c1d48bac85331b3432d8b9d0d62147424d8dad1096214c27a84d10ea61e2414c8ba29aff37146bf8dc50c3646325afc57516bd485e30d91899b8a42f26bfc61b1afd41a630d8385138929fe27f904c938b1a3c53f865d0cb641a2487d27716951e1e48784e30f0d22f64e288bc93e727f4501837f13e5230e8c488c2a1af13a486b50bd8db2196c333904aa037341c6af4bd98a3a2f62485c51d121527be34c89ee893b15ec9aa425d893a42f2090c6d320820164090825d22d61f12788c6d30da2424c0904d378932406a0a5c6d11e21028e0a580a296eb0ea45ba436d80f60db23edc03f0fb510b63678e1e81ab10b406a489b8a3a226a53ac19d15e52746143828914e9254e6e289d112a634dc30a916315c61b624e8c9531a6e325c6ee93390db1254e4a989d11a6e185490b916315a64e6427189aea31b458c55e83852319254e90b8953164e274469b8615251e4e6e8b18ab6a51f442c5478c1b033a0e14819521792a6274469b92bf0ea22a0e8b188dd150527464a99217199a1d449478c290d9e27444a4528fa4124a3a90bcd370ea2485c8858c28a42f254c0b5928ea413246c99a8077011e27342868cc10d120abc0888d7a882344cc6608410a2fb186c904507ba25e46aa7d1c385172d35fe5cb838513a613746bf4d3797522e3453985c91a6e2e8c4e98d4789c61ad44298789128934de5c68ba914e617244a98d47175e274c27b8b971a6e28326a3cb8d1752274c27b8b97164f1a646a349cd83ea087496f8d9b08de2c9a3c3cb8f0f0e27327a8c6232735351e3688623242d349e1a2823292a7349c4a98b2b1b8a49dc8b18a60981340b48be91aa92a7349c6e28a73181240b4595868f20f640b42c3865d12a5349e5958ba915b62d4c0cc8d4702d6349a6a3cccd13a2351a693cfa316a62ea456d81991656371404e8d270db13c167a88f04a74f49dc5cb53a594c22b6c93b8a72a74738344a44add975e067456e53a18612372a69ecd3d20e5023605d808ca17f02cc85f53878d0e1a049c3539f875a009a195c4991176283c195539d8636314a0dfc1bf20c94a2694489cca7372814290830b1a064a9c80981ef0469490e37e8c86a31b1b648c692428e5b185c39652878d9a25225bec47b250e2df27b2cf651d3e07547da539992924e5e3678a8ea72b250c8d54c8f8d963282636cc6d08f6323a523c469148d34f671781bf1471103e0478c01081d07de0fb8d3ca7271bec6fd527589b243c23c3c4dd0f0d3df628d8514963f1b4493a4abb83a63df2005c1f300152a6658f8a98935b2b444d684d71575455e241845295af183456b43e587ca455a6b3c07b00ee02ac6b35391803a007c2bf538399ca4b528abc6f30de243ac9c141e7a2ae079a58fc277163d4e3e20380b499d741dc6754caf957617146574b1f84e22c7a9c6c6170c2a30e2558c617156116462c880b49dfb3bf407b8e72a713122499f53858c92085a8f6c38323d94b56107906692ab18344aa4923928e1142382c9230e09323623d92d48f0332343c048298d2220a2616c6cf0d9630b29c0c027221a031c267528fa51e00fc99a4fff87e20e9c24749ed93f627b2207cfff00f60abc2078026a2fb19748be5349a7124d2480b537f8c32185458e534983c203ec9a44cc78d9a331a62ecc7718ba0fdc6335103870a440c998537d9b4e2114300537b8c3218545a849ef8a5220ba461c9ef118627ca2f9c57d0be54cde30c8615137945ce8b984508be70abc2f9807b1ffd4bce1d5936487170e2c310840909124bca197c0b3065d1b262d986c89b971b4c6e545fb8af64cdc9aa45f38c6e0abc2fd85f3015641f26a7cd4f19692f963668be49e2b175c6398f14991b32349bd8caea0c3188456290610c014dee1bf8383192932361c08383190531ae6468c6a8a2f145c7e753798c2e185464a536b8dee16529b3c61726f520be368882e9bf71b4c6fd517d8d2245f23a6c3b10e9a369c0598192a0fb15ec7ff907d0c7d4d562048ac4a6a718ac66b4d03881a340a722c6cd1c894d063678c289657186430b861516552fee5fd86b09e8717844ef93409ca713a467183691ca5220e2f08f428aa31544441534189fa2b1c7f34d418d3a) (ReplayFast.packedGroup 6 0x2d6e8f9817296af0744749439f802a0e7a59cc10509212c5e352936a962719447f24aef9c5a08e22f4c2910bd126a613b827314b126964d2827313512bb611d8d2104790bde7178ba105ed1f7e369851f0fbd25be355896e953f11a49b24a958d9a32f2549c6930d2a2e42545ccbf201d29ae851812e94ab220c8614a53833a066c5764a47833a2bba4e2ce430cd23182260c6d5098126c65d7819d13610e2e3458295052e22ec1c580da937745cc24949b1975e067c52e49a78d4a1a5c65382c68f0f1e1c4d2819d136125be14b8e2a928f101c523819289830a4c18d8301098123364a38416917b13ac06c838a915703c419c48a984ba03648b2488b8b662eaa437c2931a69213e2bd8c14895b198c33280d3095a170c88047e799460e1465b47a1832248f23c3c19f134d1d366008de68d5f1b445af45ff80f601dc11c45ed83e249322e3c6150cb116263688cfc8727024c1c98dee89df1a2c45d44dfa5662eba26ac31b22a10e2e7f790a885b3020c1748621093a1b4435682d907160c2c26a84890bc2170494a855a89ab4bac31084a7035607cc654800d114d0e2e26a82d90106127435682830716137c2448c6f0bc2170427282dd00d63ee475081a70b8e3d9c182814103aa0ca44e08cb91349137e1c582d905d2188424e8589027a13ba1c5c0830506135416c86ad05ba0e2c2448c6f0bc222a42e084d915263ee2253c52d012235321c5c4d50d5a137c1c583a9131d0e2e24e82d902ce135426f82e911161ab46be85ed094e0c141c545ed8aea3004437818b1bcd171e16c869905d21884368855a89df1354268825d05b20ba4310849d13de12648d2813b0abe1f9c83344df98de22a445e85c724ed0e2e04182e905b213546be84d1093a14b444586210aee059c1c584ef0ad2129c93c84df1b6515de29680911a9113be16c85430a82020c1748d7d111612742bb84a689ab0b6404182e90c42127435684d5012a4bac2f682dd09de35c41c889cc8bdb127404182e909aa4bac18582d90aca27bc4e644d585b2020c1748621093a1ab416e84d509d213bc2c4c391027635c226ac6ad01060b7414182d905d2127444584d509de12240b38589131e4b6a2c4cc01153d13be35685e10b823f9a26ac6ad01060b7416c82e909de31bc2f085c11afa1ad442587eb05063ee40d38f6709aa27145498a5289bf12241c58621026604446b888ab0726137a2bbd27909be04446d944ef89de0b62285c6210c02142c56244f58222423226fc2af162e213c3d042d98b82020c17486210da2127435682d909be13d49218f4289eb4bac8d088b50801137e04186ad09be185416c84f50bc24e8a27ac8b509e9137e27a849d0a5a22d4637922909ca137c1bd9289206e26ea27ac61501061ab435786b510960b6434884f50e5e13f470344f58d6a212c348872f1c0e0f6c70644d58506295454a85ed14d510ae184835d25d1020e2e0849d02d612743c3852d0bfe1a640418625012a0c2426a884b1036059427a837b07220e3c1cb903d08561b444178c13114e42240f78197016a162445584070ad611a4300442b903623a424e87870bfe020c06b842b004d13d624e87870bfe020c4ad88b708c649aa215c791175e3c740ce9197032e1ccc0f88a8a810712740b585ff0d321e1c296830901061b542158af106864b8c27a857b01b21e8227ac6990daa14b40b58af106864b8c4b740838f0e12740b584d51096206c041837b11d217fc1c7839102ca04c48d284b5097213d43108d13255a1a9c3a644f596ae2eba041c787093a05ac2ff852d0276020c310932d08a6101c9354083893a04ec3c3816b0bfe14b445a808322e6114a041c5ff093a1e1c296816b093212f445a813b0262036406b80830d321b7427a857725ba0ebc26184911c46112a27ac49d02d61e1c2ff88b51b4e3a6c46644a789ea1a7460f84a6919b04ec22545ff893a1e1c86a81650bfe233435682db1e862c4c13d9013090611ac3934b13a11227368d0840089ab1ad4358869d09a926fe522879a921f273465245ff8bfe233424e80811ade26fc307890e937f12740408baf249e49dc4df8b3918ea2c4a487c4f5121e35049d38b3c928706745d745ff919a12743c3852d0d5a1b44310894305b643547a1896f0ce615ec2be834318fa0e4c2ff496f8d5a0b6c0b281a70c423bc44b78b0b23ee176491593a4962f44146f381fb004d2c2e600896e9287233435786b51286212a2ffc57d0af61a24310852d18464c8c2ff84509507102c55046af8d5a26dc93b86af09ba138c5c7496f8c42379c30091bf271d250e4a18a2f162d250e93b8e3f16e123360b5849c8f0f1e1c46689528f0f25bc2688953032e127430a89430d62212c40d858d06f62f7c4b7849d02d61e1a522c0251ad125be4a981971c691e1e5b086af0d3a1e1a487c90f17451e865228c7c89eb13d45b246d9834e254a26acbef21b6137c45a8bc8893b170426a82e9053225bc36c87a124ee2bcc0cb918b060607d448d9335093a01dc049927924460cbc12c47a18d3a1ac4426869116ee18543d08afd01aa49a45ce47a18d622144388884b1036188494e87a1203218a428f840b08ee3c6454184488db325bc174829916ca49dc585861501aa2f9436c4753832e1d4a4b7c96f11ba25bc5ad884b0d62196c330861521592d6e5178bba9507)) (q (ReplayFast.packedGroup 6 0x39421d90f902a6055c78d8f8300e226b48db82211cee092c98240e5a1a600fc09d92bd024606ea046c0091b5e36c495e813b21a6111422390f902aa09248ea40099db603940a98f1b020e002477f808d1f0a39e48ea84b9018a055c7c1814901522cdc02680bb01be04940b289351a423dda083c08d25fe3e12072c009011a3e1407291d525fe39e2072c08d1f0a05240048eff009a3b6c05d8daf1b62011c4bd8f8301ca05b40b99135024a04f409f85590aca3c6c37a8f8d018a116408389351f0e3ddc1b585f904aa088c940820081cb02347c284b9008e047c0b580e4823f05241ae80091dfe36bc4bd8f83009a3b6c05d8db102de0494098844d1e3603142618f8d08b2041c49a8f871eee17e412a8223139500260aa800921f903ae08f8e78801325bc0a4808d1f0a3b6c0238261007a0da4105807900f601f478d8f771f0e03ac73c802b001206d2130c08d1f0a05247c7833106d2082e023897b059d07fe82a89be836b4bf47c84149811a3e144db8f78811b02341d983b9019f01ac73c408d9db6108c1bd84772282023406780ab12f606d414040cf966e39e40258423017601bc6d78db112f63e0c0ff820719da1cac391873f0fae152c5ad835d06aa033c0b7814502aa475c8ea824b04464b0c37a40cf84f60d741038ced0e423e0c59b8daf1b62059480980cf0496088c22640cf9f0602ec03787b107fa05340a48f8d1dfe3c6c23680cf1a0e244c9b482931b1107fe4bd8f83166e39e402580bb00de07fc09288650e421ebc13f919b047e095412d87b107fa3ddc7c8814d02923e347198eff1e363e1c06782ff1a0d07fe4bd8f83166e39e40258423017601bc0ff87e30fc20d8413f823f04aa096c3d883fd1eee3e440a681491f1a38cc77f8f1b23063e1a0ffc7d70a963a620dacf8300f201ec03e92e31e363ddc22582e5123102368a08e791db63de40da87c3228239e47bc8edb036a1c64549842300660dec23b84a300f601f47bb8f870896082c1b1893d011a0e1c26b83db1f1506d621187250f9e06d448a864b040e082c79e8f911eee06142fe826103fe3e1c2f187f089473de473c837b0e3248dc5498a1b008a1d0c25184cb098e265a251cdaf1b6247543258f9126e2128c26289be8e87008c06391d50c964dc47c840f98e8603e259bc45b08b23e446748f8c96672ccc8ea4511a25a13fc28888bf1f0d2cce683829319e92cc622b8f869527388491b4a6b898e3e2a4dbc64b0ca23e4497e8f8e935b19447bc46879f562454103820b1e7a17f47bb421184e2066c108453b84e2066c2e2853a81cf102c3128f190c0a1a1c0f780e71a251f6670b82a70e4d0cde08a81f5066d0b3e59182ce81cf14b439380e70a251e3e36a90e9218d13be12e8529060635442779280866f0bb43ec42e7a32e1e3c3c891770f6a0cdc17346938d26365a2bbc625090615dc57548ab8c4634d40fa868920c9222e24187268f5b29ac79c47038bb2263c7f646a9893222ac97a45f7940211f4508459186c610843b98b47011513563488a928637222c5d343138d3641ac8c742f7802e2ed20fdc081023b17dc6e283010d52047495f84c10bb2069c4a981fb1b463d9c1ad882e83f71aac08e85f7257e069c4a984c10d5217641898301105e24340fd829305ee0d6c26a43138bee3714180890d03f60a4c35482f703f240d495f8b4f06360a9470e8dbf02a6093c18987ad0e062a0c2c88df48627371418d8e1d05c20ccc15283128bef1aa495f84c10bee263c2ec81a70b26368a2fbc301121a07ec14986a905ee078495f8b4f0636130436886ab05a226dc0ad89ad0c4217dc4c78905166126b6180890d03f60a4c35482f724ca047436889ac936f0c0448681fb05261aa417b9265023a1b4448085f7135b0d6c37a46a9852640d45a789b70d521ba4684815318011aa636892bf0aea26b44db811d0602069c4a9931f105e18cc35482930d1a2d3c486835b09aa408c8d1449f81b2127a4d6c4c1135a2c2e1d489de935b2d3c0a98b37243e05ac5a781530aea0a4c81a8b0b09822cdc2ba890d03c20a4c95f86d1120a26b24dbc90d03f20a4c81a8b4f0bf2054c4db4b3182d626b24dbcc69016926b6663861f17862cc44d689b716662cfa598ccc70c3e2f0c5728b33167e2d4459d8b3122d22d0259fc27120512cce5998df124662bea59bc5750d520a4c9658f6d01bd164e6058b32823b0474965851d01bd04765a78137169e054c3758293206a04742c9801500461abc355933296672b646f88b50963b006403380a10daa45bc86f8058952f424c02c46138c324a822c1c52b26ed0c563f587910b062d8a155c5bd04e206cc59f925883c7184c0f18315232d085e1388199042e0aac59949a993522a5c1388b1c861b04f41864ac185aa1a9416f4a838486072484b400f82f207240078243036d2a06371932e94a729ec9548ac0949f293c9788b7303322c72528cb3723de2e424e5c08104011ffe5298a508e0b301c1dd450b8c2a1c1208bc3050a42102c5418d31022e1a1c28541a98ade183481081a90ffa1ffc3de87632286191c5bf46c98c561b223c5c19b150116de19480588b33165c9428f38886716dc2b68598883b10744e588be837f38bc0df878a883b115c20e87d6886310c421949b384e209dc4d94b8f820a354c31f4b6183de08ea5afc0b30501) (ReplayFast.packedGroup 6 0x1c8438a8d15011647f47c3841b07860dac1cd8f8a806700240198f8b0ed204940008e79118e158c7c44033824a04c41058033001200041de80dd161e106c7c385ef2099002600080cf076603940838f85001206d4092805f083610d476d803302da03768fe80b71619017e07281230013041c7c280e5019e0ecc0048f8700be031c8a08e7902923e2c1f48f8f0376037401f8045035e3b6a0ddc1071f0a450473c802f1f0e033c1d98001024a04ec76d91fd016e1084586414982923b6c004805f037605240b841bb818e038a0a4c1491f1e002402f9141020e033c73c8f851f0e0d8c1d98001161e02dc21081251dee160479e804520bd052607283d7019d017e07280cf07ae3e1c0838f85019e0ecc7c781491f16017c01f8039008a3b6c73c81af9e7a39dc2c08388829303941ea80ce80bf039406783d91dfe3e1c0838f85019e0ecc00480011cf200bc0d7805f0e2a1cdc11b814880bf39e4000805f23fa2c1473b91b71db506be0838f8500020494587817182763b6a083c0e5079a033a072c0e51f0a3e24067800902e23bfc08384571f0e0f4403e8f8f166e26b20b8c047018e0382083c1071f1a05640728f85008e3e24067800106d20f441e984711f1e39e419880bf016a08fc7878f1b019204c467a897f03ee009a083c009020e3bfc06380e5035d041e7c4845902e23e2c2a680e51f0a033c1118e790376041a111c0e51f0a0f4c06741078766000408383d11f1d06ee0a780010e6e201411b85331e3613fc8964107817e153438a87f500c2173c27340e5837603947c681711f163e240838eff0a9a033c1d98009000208dc3a090830e8a1c6c27390a51cf20f7c7c783a90b7d041e0aa914102de041c73c40e5a282133477f8f89000239e485287150e6e1ebc28880e4843b46bc73b41719f12033c0b883cf1f0905c60b8820ba28239e20b8c00901be041e0008125027605c2067c001020e3e1406791671cf23a6c7c490a50e2a1cdc2638eff046e06ee78d8131265506d600480de82e3231c76d411b8bc2277c7c740cf8012033c5638f8a819f033c0838f850002392437c90571f12459c73c90a50e2a1cdc2668eff02b208dc0b881311e35033e72486e30dca1b9c37c80cf1f1a3e2c0838daf1b62046c2a68f891376310c01f813b04a5046e0008f8b020e3e141de89f0820f046c083414996523c6a08dc009073d041e4e38009800200247c4811b1f16041c0dd89f1036a0da425a80091f12082c73c811b1f16041c0a48eff037600046d7854d1f1a11c40ac8b9b210a087478d823721061c6c8fe8edb027605ba10ec04700f204c406492531b7506d61058e7900123e2408d81491dfe00047c28dad214a1c5439b81b48417041c8b3420180d239e20a4c10702363e2c0048f89029206ee1e180ce8293046c7c580091f12041c2668f8d0a9a05220dac237225a3c6a0a4c00113e1041e0a4811b001222d41d98f89095600041ef83d11cf23e146d6936f005e429482680990e2e3e1c5338735020d052608d83a90fa6263c7c7411b89d6046a0a1c5b30b72285a08dc0091f1212e47c2811b000227da08dc3b90ed239e2004c0090926046c0a48f8707663e141b184ab00021dfc0a18edb006610841c3873d0e3e47f40b6c3d91cf10526004812388c6123a08dcd2b0013002423290dd1e7d041e1b1838681cb08dc78d400987aa3a6a000c0091f12000474d8db100123e2409181071cf247548d2800102aa031c519813d1b5e156c0a48125023617bc2ae8f8d0ace3c6c0728edb005602dc8a389c71f0a16447c38431267d05262b085670aba338c21e84650919046e89a813124ca046a000c1071cf2048c8ea91a5018e05540048f890002121c0b6814900f204c4193811a829305247bc81071cf2048c8ea815500123e24000848702da19147bb82410aba3e342a580e51db602dc0258f1b0bde028c7c38639271105b60048f89000215747c684890a9605247bc81071cf2048c8ea91a5018e05540728edb016e012c7c19369159e09140b6400180123e240728edb020e39e409191d502aa05247bc80c702de05cc092813106663c6c0da8f83000211947bb848f247622d47c884011e7a286c12341b5820e39e409191d502aa05bc0988f1b027e04940b991a5018e039476d802b016e00247c48321227e40547c390411f1a2dd42c881af938e3e120a4c1071cf2048c8ea815500123e240a48489090e0cd44bd80091f1215747c6854b020e39e409191d5234a031c0aa80e51db602dc0258f8326d22b3c125816d96663df48268f1b01463e1a0a4c1071cf2048c8ea80c702aa039476d80b700123e240b78231024a04c47c18f1b08ca0cd42478f77116a05ec2008f3c824700247c485631d3600241ea8f88820f00245f08f8881cb04ec0048f8921d639e4072816f0ac6047c8ea40e5a1d639e402580091f12343c7c28db1028a054c0ac81571e363e347c18071045e4af47bc841b086a02f41228f8706c611746068772811b13a406f4009801243ac00484771b5e36c473c808d257a04ec01f90d30c4a041c08f91d5035e03941b88da7087611ac35390f902a6388c2ba91fe823f00fc8ee41078012434c01f813b257a39e4046810702aa442482f821d02dd041e00492bd21a6189409d8e79011a3e1401784771b5e36c477f91d5035e0f6c7c68f8f029e))) (q (q (ReplayFast.packedGroup 6 0x3b840c884370f063a2402b87fe8b2f160c5c24433a3d2106c1c0858309260e647fb420b8416163c155c6f904df1a8c6d0420b8416220413790b10d0e0aac2d886f90d2e2d4c2b6819d125210cc4118b030f1a1c4c2fe8aff10d22c02155d0b103320a8c3ca875d229a0aac5fb42b588e64d8a137c8810d0e16c41058693086609bc354859884df06cc143869f061e0ad43ce879f0fd61d9c2cb8cdb04de06b42908a19197a33348678cb08b331be434b866f0a4209242cc8cda8cdf325c3378cbc8e1349fc0d2466f8d9a2864658849502d6333426b90cf1b221fbc3f48c290ece1c443378597250615ac9628cda8d531be434b88590ed61f7c54b4693a1622fdc0b590b117de15b449488210ef2276c5ee84d7095e19b4462443383661a7c2b6892910321d2421945a180d614c2105c6a90b422ebc3b5858f04161be435186410b6242c45b28b8d03661a4c5d1847d1f2e124c1f0925f1f2a3e8c5d446a98b422ebc37c86a30c8216c44e990b116ca1a4c5d184e109ae2e0c3438b968d2706b45d4821115f91a1e1e8925e8b4339b4315858f0bc618dc10583090df242c41ab816502d616847ce8fc90392073c7ba916d1d8516862f189d321fa2e8c26b858f0c6e19546a78b5d03663c0c07b91410b411956351869724be1264956813104a6372a2d0c58f0c6e353c5ae81b31d05082e37c86a30c8242c434b85a1038a071c8a58017003a0084012818f01662a9c105849901c119161c292af096118e65608ade8c67387c6704611a2c62eba0a1c14314261704670428f851e03dc55245f393fe135c64045bf979a2f9c2df8bc50be60e04649861b206517f614f866d220517ce0ce8a788b7f2e8c0418bed0df229e4384819d23b62fa22c8cbaf1b8a3a022c0c811135d15de14589ee8ae70c2c2c4456193ba18544f0856113a515966e286b08ac3458c4d7455981a620446384551935e31c44e980d3102114ce27084db19551446456926889cf1b8c57644df94763ce2072c1d501c9037618580dc89471b4c3c7448d8c462d82243c575109d12062e090ec886b19ec21a446d8daa46ea231c14724151166319932088af0dc42358e090fb9103e311840e889b18dc78a44478aea41f2222cee922ad002e311800a8877338c69b44358ce64e1a218c61116fd086630c8218884348a4563441f8aea17ca1ffc3850d250fa63528adf0a46241467183e9147d0ff629386a30d2e48e424c88ed101a06448b243e98a8211946de43db8da21b4c58e8dc087b30fcc3df439b805a43ec54143898ae63be21c3c60f0b9647b21b0c611211d0d5634a86190e610cd630e925c863709c41398a9a863326cc4d243018c2a17140ce885e85ff172453a42e5a6be0b3e331881084ff16f47dc42618f224c1a12dd2c70ca9094e24d851d0a3210dc5ec424b85be35e20dac1b5161109261838588848f2bcc4e9424193ea488211bc9d1215908c62919376845f18543488e3a844b22e424d811b1a25088e292936c843b0474041420b8d1a2c8c8da405f854a3f8c7508fe71de63e9c00083c300bd08065738a631496067c53d41f798162b6c5a98199175102663c380988377164c7b341b58f162fd20d7c25d1e6105c63768677211905b60f6857682d330048a7414988fa2f5209cc30103da0c7417d4123975e3714903411b807e032409c80da820f041c30a8ba8820f18546588df7143103ae90e831a81cb02f46ea802d102d03760478238819f3a8c0e78fba819b1a5499440bf8c2a028e0ce8a3d0cce24da046c0bf014602340458615181102fe60580a38116023414189a9034e0b7c7a78a4f067a1ed43db8791109a1ac433082a1175102664de89cf033226aa04bc5250a4e0a62046cdc501170a0c0d38a990b260b7c7a74061a696137a02fc319246d013673f8b571d81010e4ec8b2280671194872400980862092002c2f318a5000e27f841880030004001800919c6037a000c04701d600240008f89079a021408d4001800a3b6c02680470012000420d841f1f0e01f42358c5500663e443238f8f07a2215a019d2fd1f1e19447bc825b016a05a48f940018002017c7c583c323fa1c7c39f87170e4602dc004854b0902116c22b8f911f0e01f43438b371ef1001602f8f8b0006000404b80991a1e10e420d8f891f0e115c97f8e79017e0f0c01987e50fc61c641b0921b00b6018479e8005236e08941ff8b0525fa1542026c0030012152c00080c3018e032477f8f1b009a01c40a3808b1db602646878f89011a45fc3a0873f040200ce0018d0f1f12026402f8f8b0012152c05f83c30065023621c8f8708ae00041d983d307a239e47c780bf00661f943f087190f62018411f821d1079022e0638eff01923c6c1b4800101160ecc1e988611cf1022e0638eff01923c6c0a380cd0196030c02f8f8b000236bc6d8917f21061c6c8b38e7923fa0f0c1e38f891f1e119483f405f80120234001c00302e100ce20d843916621202001d1411cf200ac0198f85008e0494004800102623c6c02f8eff018e46942f7808b1f120da405180dd0836107c1cd8f8700fa105c00186a901c1028e7c48e79078629aa045c0b70096152c000855d20763e347c380a30a0608fc43a84651aa9017e000814700be15747c682370e72444c90584ff0a0640ec7c3405f818a051c00088091f1239e401580b70002) (ReplayFast.packedGroup 6 0x8341188a212192288a118d245025e01fc8d2828e83d704fc2a586f90d46190434b81eb23d22aa423f849301be126471b8e391562282c2d141eb827e1be43518641216207ac06f809107a236b4558847d041b29dc8648aac83d704fc37c86a30c8242c40f5820387ae02420f5c6951c6e2ac46f4413f83d61be435186410b6242c41018cab0b7e2abc5658f390c361e54850875d027e2aa41c091f4827f1a8c37c86411e721e543ae90a10c361a542d891e9159a3c9c1bd8dad027d080e1018beb1579080e11880de83d72adc37c86a30c8216c48588ab103d60ffc53d41eb9e721e543cb875d0ef22b6c99886690961042e030810b02d62b4a09fce1b157d042e06986f900c242c434b854b027e042c3b5933b15ae080a085c6f90d46190434389af0216135c55e410b821611f455b410b8df22ac485891e9041a042c53e8ad515660a1c1c29080821726bc35190b1021614bc0f58521203630120f5c1eb16f6294a0f5c1eb14ed083637c86a30c821a1c55e413f80c204fc10689af155213842a586f90d4619042c18399153a2aac23c84931161083603089af155213842d0854b01a61be48588697041904fe03089af155213842d0854b01a61be48588697027e08363b5933b10b249b4101d11d046d04fe09f89af09562aa427090b114ee0a1c54e908083d74aa4556413f935e2aa427086f90d4619042d8847906fe12cc3f787610791034e53980618df2018409f86a10c821754069806b0d420eb437c86410baa1a5c3e683af03d62e0c5d189d300ae1384248847f1d7107ae2cd80df11da089a069c13f0df21a8432085d500c2034c03586f90d4219042ea8c7121620eb434b81eb0b36037c24c84cf0f9a08341018057044e011c01f88ed2426479c2498aa5191232342708eb8844f0bdc1d7849901b6006c065895d1ba64d3c22b8f1124ce30ca101c6f913ae0a1c79c90a104062822106c6d312ba0d32101c6950d9a386c85689fd266e15dc50a41eb81be1be435086410d2e126464d86ef0dbe1bcc294851d0b46082c54a828512ee42b2069c061027e1a5c35086f90c82175406980df033a16c48b387cd1e3a167c2d2859b06ca1db4733895d03be036c13581eb11da124c10641eb893214a43e688bb0b3645e48ff41a592ba49e414e40d38d421be432085d50b620694069928a834b001c0ce86f90d4219042ea8697034a12642d187cd050a032c18080db06f60ef41dc88ed2426355a0d2c6f90d4219048588615033a16c481980570706275498387950eba0b3c494413fa16239b415586a30df207940d2849900c20f4491c86df0dde1a5c8d2813f0e15069603080de827f0d4c2ab4091941e037c1d88b9b09324c92030ce6d00c20d1c8588e6d0d461be4184813f0ed61904354870906ae05940b5848501220084101859f044d02463518641075a47a434b80f50caa038400b829d075e124461980470122112c98085a2827f1be4351864123d239b48588697068e0f6c09f859b01a104fe37c86a30c82166c73690b106120d1c38486f923d20f6c0b5816506ae069435186410d2e04fc956868d1b9612a41d7859f0b4a461c31380b5268e2a840f5829c827f1be435186410b3e1be473690b106120d1c384816506ae1a8c320813f044f16949a3420d9cea39bc3258e68827f1be48f48be302d6124c8588e6d068e0f6c0358357034a160c1cc8309031604fc6ac8627044e08a4765826f0aa227ec58c8f7f039e072473741a58df21a8c1848e6d21621a5c368857502d60d1c0b28709180203440d282490c4614843008be32559069634b90b11cda1b442ba80d106120d1c384816518021be48f4806b06ae1a8c320858302d6124c1cc81a7034a257409f813b026203846ac8017041a168c5f1860903163b2c137c533051e316c62c420d8da21a8c858868b166a0a749568545030217e496f40d1a33e03446b0420b8aea167c8268600834b124c2a889fb013239bc7b583bd1edd018610582ab034a018466b90b10df21a8c32086870b6218540ce820d17ae2f441c286450cda0c02106c6f90d4619043438cb30df21a8c32085b1050e067430a830122620e143ca875d0b0e3264331820d035a0334596420d86020e1464585f3118901860d2876b0df21a8c32085b121621a5c0b5806126762fc46698c2b0c1a1dda030c8691856067430a8060834b1be435186410d2e06941378ba5041a1dac4348baf16d614ec57b88590fbe0f9c04a90930a0108360d286f90d461904137868717262e944e98b89041a135c138420d8df21a8c32085b123f6203c4a28270834b1be48f489d3034a31c402b838700d610cc106816b1d7211fc5d1443393a61384138c16b1745083673683090a5a01ac4e98c7100ae1be434b85a110b235640d38af5088639c41388e591d26083498882551d150e1e351864123d231c44e98583170e0e645c8847b09b60dfc75593131161069637c81a5070e05ac8f485830732124c5168b7d08662a8c7fb43878df247a40d285830732274c5bc859700ae136c1c1806b1d5506960b586f923d201ac3b58baf13a61a5c5d181a5145a168442c81a71706015c23f8e71070e291a0d2ce6d0ed62ebc85886f90d2e21a40d286a30c8247a44e9925f09320fb42cf843709c22e0a21bc25d216239b437c869710d2069445483090a5a01ac2d088591ab2)) (q (ReplayFast.packedGroup 6 0xe435584990d3203c40b7804700ce0894406839d004e064439981fe844b1b4c84982248127024c429416f851e338c079816e851f12642638986844b0284873805882af0644775404382ae13b424c88bb008600e435581ff044a1b6c3698641046e02548498d9e846f0f449ad422d8fb608ca112c01f09321a64355804309da055c45d81ff101a01849088d6722ca06443999221044a1b8c1e88640844b0a2c0ab869909321aac908804309da22ec00f81ff101a01846b391650322446c5ad823483ff005406d4157808613b400f80390d560a2c24c86990dde1b9436f85290a561904482880d0b4615fc6758093802e1e82021c4ed003e00e4355923924be1b9436f8641120a166c497401f80720a4c14a801f00860a2c3128093008a4562021c04309d6007c476803905260a5402184ed1b9e13448978d6f050a036414c8c6b1bd242b45d1413f8bc22fe2021c28b093222ec377852b0d82214a00fc297052a010c013801f06d2338a00fc295008604fc0ba88bd0d0a0a2c00f90c31aa6055c2c182de82af007c37f813f02ae0a540218175117a1a1414590c3254a04143058293007235bc31e81ff18e6175c7f18fed18d627b489484e5129107fe14a8297273d055e09f8685003e321c0ba413f8d0a0a2c00f90c3052a0a4c01c813f190e3f6c9ba81ab247904fe14b80db027e4d7402186850516007c8618295117a124c0ab822d12a617844ef82ce82af010c14a828b003e059409f8297004e0d7c19083ab016904fe9ae8dcf052a0a5c02180270d0a0a2c00f90c3052600e415b835700c629144a98c2d027e1bbc06d88bd0bc24d6c6e684d115a24b5c55a413f852a0a4c34280390d560a2c24c8699190e01047ed930a80871a14145801f2186010c93e935d21360a54149803902ae04fc2f0909506960d5c11b41578dde06ac3b8413f89d6426c05680a9052612643bf854925ea0b0c15c83d1046d010e14b91ad052e1a1435584990d3207fc6b3401f85161b8c00f8ce30df60da4021401f8dc60a2c00f8b230bfe0d7493e401f941e04fc34c86e50dc61a1400f8c1306860a4c01c828b027608e45b682c709320da426384bc803f0a5400f813f0dc60a5c1498039051605d4112813b02e602bc079815726ea0b1c9cf8aee844b0a540ba86e305261a1401c86ab0516126434c8224827f0a5c14a835b24fa04fc0134225a2b22f1c95e413f852a007c1ad86e502ea22f409f838f09724d6a09fc6e506b648e416f4039851e188c023803f11da00e445a852924de114c2038490807304fc06c8047008a188c344803f044a0a2c11e86ab007248e427686e50dfe190415c8b35209a082c238904f0c0100e6476803909d60ea41d3848f0bb23d1a01cc13f0526011c0228689007e0364112829911da00e400c828b059641342498623047a1b4434c860105921bd425b910f07750b2624986e505910896311828b047a23b434c851d24920894681877f2472124414c82c98c461b4437e8c6b13be0d442f08fe2851b180c1468606851f04fc14a82970516188c1478771004e1a2416442cf98d63f8a164d39f06e24bca147c13f052a06aa138c52b02e9092e37e8588827f1b44482857d269e188c355828b09321a64125813f04e213a425b828f06a20d040ff907305910a3e2bd857d051e0aae93e802684e309c435586d10496188c14584990d3207fc3b88b1f11da0a3e06c817484e31aac368890504964d741388323051d04fe14584990d324ba458f80d9027d0a3e2bd857d269e188c368828b09321a645d081ff0ee22c7c15580470072121c2ee87051552478c73b4271a6ba092c35586d1120a15f42bd8271269e188c14584990d320a3c07982ab03fe459c2ee8771163e011c06c92131b5a1c144a982cb98ce2e046078fa5146d0aae31186d10516126434c81ff0ee222f409f83a720250a3e355828b0555092e36889050afa4d3c31186ab051603c406b80150496121c15586ab0875092e9a784ed0d3212643688905096e092c078857d0c461aac145828f05570b4488c9072851f1b4419f82ca84e3188c368828b09321a6469c8d7b03ea032408d879b1dd504fe31192e90da2283c3cd8f2b01b5006e6718174802b1294078829700360084355801504e20ea41d383d307a204fc44a8fad051e037c1c892bd234202d44a9832105a214242c9898f1ee63bf450f428f802a0f4409f8fad0752092e078829700421aac1258d82827f005407886ab07a60e9c25283a9230a032406f8699097605d4011813f15f203c435584a5051d04fe09f80a0851f0a5c340909f086a0a3c1688fdb26290a3e3408163067e17d40c042718b9a00568d084a50046005400d80210d5601947cf91f910c61a64294938106561abc23882710daa1b743708f111866382462980410a7109c600a80650d3203c43558529065609c425282970b5a0b441a382df07d205d2138c4a5052e25bc05085ac84df072c7b54237866201f403d80792122247c7ef42318bda0202113c50f11764572106c63704d107ae0c5914b046904fe1a390871865042e78291c481a713846d4406180c2034c085813f21621be435181eb0c81080e831879483d71a8c34b8a0f01be0bdc24c88b524260e5c8b3912b0122166c113413f8df21a8c32089af216204fc0f584e1155247a455880df04060f7c1e88dad209a) (q (ReplayFast.packedGroup 6 0x7429584e909720304311815d0d32459c1a8810882bf005414584990d321a9c8bd829d030e3f720aec095137622da084c62309d2019c098852b003a124c5fc84c30bbe357c10540f3897213a4145801d0a5604c424c91670182019c00a869904960b741748b951f963a5c63d83b91f9a110423284c509864d84986895a818304c400e80150932030427484b90182459c20a82c50da61b4409284c70986424c29b83170f8a256c23184410e9e141408488be81831b4c33c86d10daa424c02c8161065236d4267816b2271019e00e801509321a64276806100ce1b5436d868506524bbc22b805880cf497c295801509321a8c276836901ae018409880d9003a1a6403386f724fa0aac00f879b03221ccc120400ba0ee15f4005409398c608d2033c28b218600749bb405f85b63f8a00ec3a900be0e541bd801500ce0304049808319c2007406d80cb019205746bd8c311c3d007607980d700be0e541c688b502ba009400e916482bb019c00a80c10126020c0a1c1a10c6e0b6c38140f38a56030445a909b117a0574502828b0c46340c80980f28127017c1ca838d116a0a2c0a186230126035c00e841f117a07cc654860708de413c079d2bd01d5024e0608143164e017c0338dcf06f613ac45a801502be147444d834d044e032c80a8d7b07e64d0407980931995057e0608143164e017c1ca838d09d622d400a828b0932057c0fa841124461a2433d831f05fa341c956415f80ce22d414c816e81e7057c7698a250c2e03ca0b7cba7148232ec7d28c268287019c0a18cdc82bb017c45a813117b1050e00a815f1bba371445a907a81d7479411e40c180ce0054060815d02860604075415d8182019c00a82dd00be05bc0c0849d02ba33820c0c28b0c46017c1ca838d116a035c20f801d117a07cc65480430c0e11bc82785ef0236207a0b7c2e9034218dc67083d10b663fb20aec05f072a036c06485ef002a1274663837b1c3d050e02f839501b60324065801500ce22d40758d7b15860a645d38c4b0e1e309a075c2e919b90306033801505161a6406080eb093a0ba4295824a81d70304033805f06f633843198bb10cce017c1bd820305410306033805f1b9e0e541c684eb116a00540608ba726f2312c5fa82872716309c6e890ad061e1b349258cba8183030407980eb02be2f9c66482870b72412a075c15f05ba03aa079cc9111ba2f3a075c6171bfe138c0a190bc8183274c5d180eb1a8e2e1a033c05f09d6005403080638d460f4416a85e680bf4dbc6718175116a0ea467184eb00c217648a08ffe804b0094021c6230afa010a00ec623003a01ec055909b088e0a32021c1f30519007e013927924e1005624c8039003e010c00a805f116a019c1c680c10da6105c02c83a90da61aac8668063230a0b3423881630f9a42ec2a44063809203c403182248183005434c8039003e017c03386ab09322532033c77f26de1b7c48283a9125d017e34c84990d5600e400f801500be010c0338c730bba00ec1594067948a33aa02fc015008a126434c805f0d56122c00a405f8da6005401c83ad075e424c619803b0142210c2804015803e00e435584990d32019c02f801481271efc64a405f803a01dc9c880c10d190056033801501264dbc1c6849901b2035c07980430d561a64013805f1c5e42e416f86dd1dda028202fc499002a024c06c936f071a035c013806701e613ac021801f00721aac34c815d230a4bdc1e883a7079a0f4c0b7819105be34a473b822d239209644c7805e82bb03cc021801f0d5613343e54093802a13ac24c8093097a22ec0ff4093802a22d400f80390d560a2c24c86990dde1b7c28e8905012605741d483750afd03ce01c8067003e097c4829391002a22d435584990d3224bc29588bd032224340798a0506f2311449285451bad03ce24c86990d56097c01c8067003e24149c88015125e22f40c8890d031e14ac7fa84eb116a233407982d125ea0c8c64f83a702d60602079c6990072097c3558015003e12640338905272224bc45e8191031e03cc1d39013016a0c84106425f802a13ac45a80390d560a2c24c86dd0db61b4c36f8771097a22ec92881ff00b2035c1918321122e4ab40b7d1410449019e1d480158d3212643558039003e005436e890500ce189495e816e80cf3194033416f89321aac01c801f0086005430586dd0c4a241472986ef0d3231949108421097a131c6b1828f21de0b440b7857903220ec4158823282df373c92d816f0556035c12f428fa4b603646e7825f853231ac6f48cd082df4e7469340158086007c01c86ab0516126434c816f002a005c00c803f1dd6456406092270afe16b487782d1273a0b7a00ac01f00721aac24c869904be2414147801500cf42e42d6857e802b0a3c00f825f120a05bc03380150d5643bc16882c3003e241401c857f075e126434c85a305161dc401380d70192338c0218e9b059231c41658299247a242c63b8c5d24810b2e24c852924261124261930c8593338c021828b0d320eec25b86f5067e1bf2161c16f0d56007c168825f120a43bc147828b0d3215e460a84b706921bd2147c01f04be1aac34c8c6484bf019c0218882802b0a2c3b8801f093212e497a83690a5e11c45cd839d002a1b4c7888c330f8208d412f913902c64e0a00ac4990d3224145e983ed002905be1458771003e) (ReplayFast.packedGroup 6 0x1bc03980b1021a3b3c0fa8419228e0dac47b815c80db2bc4036807500de01cc4ad82151dbe2cbc1bd8f0d03da0434445899d129626443068d950ade170c1d140e782b6038e0a180e3066e0414033806d022a2cbc038807300de3b3c0f6810f00da0454597812b228e4a6c073410f8a422bc4202806701ce056466140e78a420c2c08a8d250a2a1004345823d11963542071c0e30286049c08781130c4a01d403780730816039c10a923b1dbd049e597840b022701d40398991183a2672071c143130a044c4ab8b2f00e201bc071847d081a123c76a4113930a049c311811300ce050c03692a703de0c2c200823a82bf24c44bc89691a2e200c3cc875711e5050e04a814302b701c403a898512f2255c6c280670faa34fc4b44143826614844c28143012a056c23e895682b70c2c34b807100ea01cc7998f1f045208841548dcb1e463cdc3248f290d723cd20a1d1d1202904fe20f9132804b023c04a8337021a04440fa891b02d2009420f8a8a824f255c071c99d00ea01bc6b287d50e9645dc30b807100e617c41758930800b04fc18581ad01c601d403780730daa1b4c44880051a5e049c69d40059122311c36986d5012a3104002820500b202cc0bf413f80de01cc09f8891230245ac697413f81a6038c182830c825b086430c9026824f455425140e3825626d2069c0d301c60466278806081c7263407189991b2a050c41840e381c62354037807311de26340a1878512f9038e09f80d30df601bc0398307164e188c4b281430f52049c49681f5025a37ec0b88d2d0232038a096c89700e201d403789751a2e200c3ad812c828704fc44b807100de1d64096413f82d6034a093c75711dd034e0698127133e04fc0a1806109da25a20abc4f300c1050e03084d11ad904fe03084d10df21a5c03788e709da13cc4ac8941025604fc48e84c11206050c3d6894f12be22320a1c07500de055a09fc7a50ead049e069898312da018426884ed1ada32aa069c99f01a6130403084d10df21a5c038806f027e04ac23693a10a3e050c279815b024e1d5485087ed096612bc33682a111c20dfc471415b80ea01bc442888702af11e41bf84b30a0e109a0a1c07100de2e8c4838429111d04fe06984c100c21be434b84ed00de239447f812b0f5a4e8444440d39262018437c869700e201bc09593a1027e2e8c43f84f313a623840698db9025904fe038806f00e61d5c3d387a90ec61d64096888f1b0a258430c88870fbe21ea08fd01721c20c443e441098d5a0232054c0a9040e07da054cdc50c3a3022048c61915e9002e02180f3049a0244849809100fa13a4079825d008609344768ce3002a0a2c24c86990da202a43538575269e002c0d240a9812200746d3409181e618942748043003a00540848077015215042a180b5023e35cc5dc867b0121047e00a801d008603cc12681090152150c90f84e9051623b412e8077176613bc6088ce3087e0ba45ca82dd22ce3f3c74b83c31f9902a667184e90086007424c811f186a02a2084c015028603cc31288ed09d20a2c24c85230d32113c2aa8a31027e031c08482e882871b542db413f8a4603cc312844f008609344768ce309d2005424c8a312526031c0ad86db02123934079825d0c4a007400a84990d3206bc00f8329172a1134353907702ad0426312841f1c9a181c0f981ae81e700749ac80430035030601281aa81533abc267404382be005402180f30d320074098806701820a2c295849901b2459c4c381090b12188c06b841f027e02a4353814313ea3b847a8415f8212007424c80d90086261c31180d7083e4df20a1c0150516126434c86a7269e002c14e413f85ba1bf42f78143027e2ef44e084e51d3e015c5aa413f86520b7474b8fcf027e15444e983c711ba276a0a1c32905ba188c5ca81431d2e3f3c2a889d313d215841e382e726fa082c7e8410981e6010c00e916700ce005408482dd05d2287c0a1c329172a04fe8d2851682131264021898706d2005402180f3015212644c380c101ae007434c81090f362f1c1204109803a04248888e54821300548d2816509320a2c09880d901ae005402180f30152009c4c38109121624841298095202603aa084c49901b2035c00a804301e602a40138987003a04fc8238c79021104fe24c80d901ae005402180f30152009c4c3801d20e2415c084c72710ad02a624c80a9213605ac72688710d4e4ab2079c4990086261c06b828b02620364295801501e63a540849281003e058418f816b1be634e2084c49906d2261a079c01306d2007a021c043097213a406b8067051604c406c852b003a1a6408480f30c4a0572084c6230b12107c89981f519821bf403e850d25bd03ce02180d700ce04c406c80f30212268400f410980ce007427480f318d6124c1d686370bbe0684639900c81e700541744043897200748b380c100ce005434c8043065236d498d8108808712e4274801d22ce019c00a80f300861894249810998220b6c09f4043818214ac25c84e90516007406c916701ae019c00a869902ba124c021810902be0d448b84109a0da0d62021c01510e2007427480c10a5612e40ae80430932035c03380150d3213149b0879b12a6050a021c0c10a5612e4274828b003a036406b8067002a1a643118589083e10ac0ae8c110212057c26284c326c2236c02180268213))))) (q (q (q (ReplayFast.packedGroup 6 0x81c04d8d42804319d45d08021132d054634b8d190bb20ea405dc69702a2178468c80bb1c8d001600283d5000a054634b86990ac613f2002c00502a21a5c96741519a32391c1d480bb84a606fc02381aa800b05442b180bb00924b4468c8da3006237d47239045037e001415a86371bb6178c0724151809200c437686e903a208f48e8815b1d3602ec31b80490d2e0ecc2ec8005806234646fa8da31c3a392c72780bd03aa00b4122815108c200120e8c0490d2e17640fb8da281771a6486a8467009200c405d808b25a234646fa8da3017a075482c855d091e0ecc20d805d0e2e1c8c48a8d4307aa1f6a045c08b1a1600d467b40bb8d2e02ec1f085d6817701240188d191bea368c05e81d5005a4164153855d0766217402e841b087e1c5c6a187231229012602480ba82b719cc3748a9f0c01032601881d303a2340205ac165016902ee06492910175032605d83b3032e00c434b869907ae0f5494b8d191bea391c01791191b7e458438a87370802031c0648d5d1b0203dc3948247143d053e02081a68177087c966825300621bb43748465044234646fa804b037e02f405d81a7148a081c1d8858f0986131c7258d5d029e08ec2d58dbf039e056c22e8e3125820aa411c415b8486056c4208142847719cc33891190b5d088634b89de83571a641e688248093012401886ed0d321ba40d38a4503560e8421f80ea843f065c34b821f259e382a10fcce70062378434b8dc90c9a31220dfc3c7077a38a205dce27077e391a045c02f005a3662018c08b0ce219dc05d803123220d2c045403180621694045835700621a5c5858e0a828b1a5c58540bb811602ec0418bf715b615c442587911e722ea205dc6970d322ec45728cdd033a02ec4e68d9281771a5c16d408b80620ea434b85e113be0b7c70540318d2e176434b898f00620d5c70540318d2e263c94a91f30062022c33986710cee1ba400680bb037e352c8e48d2881771a5c31b81a11c9d00c6018928d03d6212c05d8cef028a0c540188bac828b1a6465940bb80624a3434c81eb109632b4677810716c500c634b898f006219cc11d86e9197e4194114814508d638bc6df8da701760f5417140bb8552393c12880bb17ee06cc56d40bb9c7a0ecc37586e9054a38546a180bb23e2368c10f8d19016a0f741e992bb08a6413210fc17903962f2c67841458ce61ba411d936508e61802018c67304761ba465f85b50062393c04fc4730c7d00c62da8cef0d3619cc34c823b0dd232fc832822904d61bac018918f1096206c83a861519aa40245cb8c8508ee0dec9a6845304422cf2018c6e90ce618a430085b50d3200c420d83851c520dac8ca40318b6a00c442581ea806316d437486730c52180434d8cbf20ca09ac12d82070442087c6a18da3006238bc6df804f04a211ac30a8cd5013e051405a425b903607dc451423b9b8a18dc727823b1d8e368c12d828d0c562ebc0ce9318851b18ac66d425b9b8a18dc727825b04bf4d4c669425b9b8a3b1c6d181e10d3218dc7278d4f0dd61ba417480a91096206c4158add11d2162c68d837b193a0fcc70a84508477371431b8e4f19de09ac6ed823b19be4d4c2f286991a9e371417480a910962144388831504b508ee3158cdb1b8a33bc11d42298dd619cc33b86ed0d2e1a64374807b00fa02ac0568331203a34e43038cef1bb638c431d90491c9e17ac4ca899b12c62ebc495897313161a6c144822884b338f468c825904a5080634b81a70d320b6c6828d930002164c10080990396020c55c90ab14dd096642283b91c51069629381a484a72aa42ac8b82849b0d4c6ac41a58daa0692125c6390d890906047886f05260c9c6bd8cc102220aba11dc21905d108b62868575198108a624a83fa817302e41098278844f0a0c7a7422580f601f456242198c2a080a106c1071291082e51a872e840b4cf455441bb834e06ea101c68f235202a20f9c80d124507ae0548bfa83cf079c493406d80da02a20f1c68f24d10696182911a8227067c08941878d1636ca069d0ad0cda35aa026c0d30099024630a8090830302a4425868f02e31cbc36680e6815306040548ce306f600546e285650cc219740b88b532286208c3c6801505422bf20b8c1810152338c1bd85650cc2196c32e8dc502e22ea430c8c6082e3186485640a9830200540b88181002a371435a84e3138602a450c41819b8a1ad40c084dd135e041c87a916313a506065cb8cb10aca196c4088abc82e720445cb4171999a02a45a5416f8d32058683b90a680ab2a3454480a914990016002805482bf0014380415b800a18b20a1c00521b104b618d8b2104ee2982095c8ed03fd049e6f581c2822f45140f541138c3a4d2a087c6ff09da018416a40e7997a2e7456488110cc6199c90740e3879a10bc9ac40d381a6073c0ed8f9a81a72aec7e34075876643da039c07316263eea039c6470c923eca038d38503c501be5c58a29010e2bea002c005132222bc7a688f280db212c3478e3a80cf037c34c91fe800b001406989391a3e1d643dd8ed1115d001644c899f01a60014033893900da2624037807311b223cc34a812c80db01b40338081022e24e44c288d900ea01bc03982190f0a1dd46b2895680db019c46c893100e201cc4798b43115d019e03680e300e201d4033815e80db038c0a180e702e601b42968af100e2) (ReplayFast.packedGroup 6 0x7d410e82ce83c70b64054884b1b8a40b441a404985b20354054884b00922b8c41a416d821a044404a830b0c4a229c075816c830b122429284091c49035616c80a9109a01b4356823d046a035430a81e301ce0a2c37e828e81ab185411e82d901aa35f40c2423585b208f410e80a9046a212a11ec2d901522ebc36590b2845f14a491740d58152212c03680d5045e039a11aca2f16e105c6184852d055501b608480830152212c40d8dc500da302c740406d8c2a05c4036861114b901b630a810901063714054884b103608d42c6837b0b0e15ac36c88510e2201b40738f19213218a423b848080db0424041861500d908d608480830c2a05c4054884b0d1e26c408e905315d1085e28980e682e3085c314810901063714054884b269a187440d868f0db2302c2c885870ad63c640b842178212020c05488510e223714309884b269a29ca0a1d12101cd029e1528083093a1ab417582a505d2178c041869d0b921ab404686b1040e212c424885510361e8c3c987ab014e0bfc0a181971146047c5bb4143854a0ba404182ff0d3a172435888550f56212c3d1862324f62dda053c0a70b8228aa053c69d0d62212c5478b7104c230a2052cb4d174a085c56a404f86fe094a00bc3070dba0c2400b823d21d60c1c36e8309002e08d48e9823d011e4224103840301420fd4027824322f21b4c3688333068e43cc02c82c502fe4a8c8ba870708aa050a00bc6dd060e0c2436886d5014e456400b80a4814f43ac0534307a2da028436986d1068e2a5a09fc11103ea04fc302800d01b90c0e34a885a8603045429081f5066e4b7c433850c85d70c2c04642e7812a0a2c31280eb047a129c8d08aea85c70e5c8b242cf8606485451c42cb8c4a14940da42c99fb23f4c2818f2485871a5432b41f39cc2140c753409b8d96026a002c00503e5034600280d0812700140494249800a0922160c00508ad0ad60028572856300142d142ab800a20ba154c0051ac10a9e002909c853b0014434428f800a46f20a5c005029509e6002935684eb001499d4265800a4db212dc00526e509660028340848f00144844245800a16b211dc0051bb108e600282c0845300149084223800a4812110c00510b1087e0028af8841700144804209800a2572100c00524690746002895e837f00146ad41b9800a447a0dac00511f9064600281908363001460941ab800a156a0d1c0050de9066e002868c80e331243bb81b480ab01545388ad915c2297c2b791970f2a09d4144819f00e24ac20cad39710690616054884b0d1e082a0b0c017003215fa0afcb270015056e28f80e682a31a745e0414f800a0582095c14f025604220a7c14f005300a45fb414f80862ea45fb8a19215632c20a2c0b3128d04ae09580831b8a23745fb412b810629bc35685e104a6174c35682db13a601ac77341078b8a012413b88c081cb090499a40c98c2a42d2061c4e104a502ee23d825281730e0c129409b8c1a034a045c523025648e202ec0050445012e083818080930674475403183360fe2014cdc511ba0a9424e8ba8800b45040024021876a094a002c021000a00c434b80490b1e022c04d804b1a02371c6d58b9f203e445c38a8029076644942f08df4805300c434c8cf100ba363401491a101c1012e04580310dda1ba402581a70082005c8d0869901c1026e0248021000a02e404d869703b6073c8c98dbe817300c401080490d2e36ac06491931be9022e04581852255026e6888cfb0192026a045c0490062012c04581451be9022e018804b1b1a00846d581791a0200145cf8697011601242c785e1076633c438a91170372167c95c404b809200140258d110ca2026e3258d190b3e3472025c049004200140258db70ca2192c6df859f1b85012e02486970042022c025802d0b1e001495a8765222e1c8c38a9161076644942f08e3d01724c0c79d8e28809700146ce86510c96012c6d1408b8116026c67b81cf1b0d026e0ea9200811700c46808d8d039636aa025c59f1b490126010800500621a5c2ec898f1a3237d471e8dbf173e090c0e7864b1c9e09641d98049227a38c40258da3073633c4152871d252a1c341998279040e0802025c1a723b2081c6a19237239e2d12024c697131e176471e8699139a01240188df50dda1a5c3748da3046a068c2c9839b011a0a940414021800a00c437686970dd206c401085d9131e38bc68c8df51c7a01240258da3046a07542c98a5b14b2192c189404b80621bb43748183029d012610381a7006237d46d182091bb500860248021000a16942d58e3d0c96393a024c021006216946fa4021806200840028ded0c8e16ac6fc4021800a192432885ab1c81001600283a900410016110800480434a34002c0bb07aa1194010815101760ecc002804900620f5c1e68df51b46022c0ea80bd00ba1c5438b91170e464ad46df88c91bb603942f182650096393c2f58e30809700c41eb8df5230e4bb420d89151a85008605d83b300920f34045815107ae368c0188df503aa02f402e871d0e1a1c5c39192970b1e012c00286730cee08a41d280b9007e026c0108e311b7e0d8c121839b02f2057c15280c3252a009c199850d032a09e40ad820721c502e66d180311bea1bb434b86e9047a350c04685930db2106c48a409b806237d405e81d5004236fc121839b054a4a5419982790172)) (q (ReplayFast.packedGroup 6 0x263c70743878d9623441c44317862a0c5c66142cb88fa062a12dc25b0daa0c2c2968625022a157c0d580e720f222da124c42319da47043eb40a38df6028c29285d9131e0e1c1658249034218dc72840a3802209840f1828f014602ba1c3c011051e0a348ed80ae870715bc060812f90f202ba043d0b7010e04ba1c0c31f06ad054605780c1035e0b5c81b40878256021c0a8437f918627ca1bec0571cd50de676283c11cc9084e7778fb304263d8a10bc311042d0d8e025832086bf16c44c791cb0d4a0d7c53e85c517e10d7e2de85b314f5038e291835f0aba159c66c8feb096a07fc07181311fbe085c2818f2c86bf3f8c0348ea1067e4b821acc6ab00710d5e1838216835312540d4405b8766016a129c3cb04a50d4e1dc825286a30f14129434d877a094a02bc05704a50d2e2e5825286930edc1294345877e094a1a1c4db04a50d0623f8252867f0f0c129433789a6094a199c5d104a505fe27f817e865713fc20b432389fe4312073c51501cd0c8628c80e6863f102c073431b8a7a039a18bc54501cd0c562a380e6822b045407343138a42039a188c51d01cd0c1e25080e686031b4c073416d80f205b2116c86d045907fe02381fe828b18840a2424182ae2c6a0cac2b7032901de03b824085ff185495b416990da05a2155c30505550bce80a8548845f08bc97c407b80f60ff2175c6a30bd10ba6348850a85c718547a242118b7a08420afd2e3121d052e35384990c4215d40af814a85c3170c129416182c2066a0eecb1103322a22085c10b03b90b66506810885af0e04129400f801e0002167c28d10510b1643580ae85570a6c27a4299902a30fa101c815040500460088cdc80e300440384055802201520ddc011037501be008806e852f004450f428f80223382146c0110b2509ee00887e684f300446574269802231aa131c0110f010986008937884bf00449bd4247802230c2121c0110c3d068600881a0847b00445ca42358022235a112c0110a9d0876008925484330044478420d80222682105c0111905080e0088c3a83df004451341eb80222dba0f1c01115c9077e0088b4883bb00445f641b58022315a0d7c0111945062e0088cd0830b00445ff4181802232da0a8c011182d04ae0088b148247004457d411f802228a2084c011175e04242a7881119b904260088ae081cb00444aa40c180222d62057c011176102a6179915280db0a3412f404b8936039a01cc6d50526066a01ac525055500a613b8bc08023012c01a85cf03d6212c3c88029002230a48cb8ba8805302a401c8283034e00a4036895306ba09e201cc04b005200e405786ad0bb202a401a81a705b648aa057c18b038a098c92640a980da07d43118029024a012c01a86ad131e1764317830103d621443b780a9241202bc45380dd018102be0cb81f5040e178c135827b045607740ef88ab068a20747d340a98d5a012c00885d900da188c01c8029060a045c01a82d719ae224c5fb403980da00a401c830525ce04740fa8241242a029e1408ca4807304740844029802200a403680a70072037a053c0350b9e012c0f5884b0f2200445d481f70545025e2ba8225015e07e43a640918a4a091a041c6230aea07bc65f863504d1012e0258011075204aa025c0910106012c04882850152212c3c8809703020a845124097812e012c036886d0c46024414b8295050a1a2c054884b0f221b4428d81b501ca0a6415a853f081e029a072c0111751029e185829f032e139a048c06d0096025c2ba822501220394053825281cb18841c981851645029e025829301ca029c0088cb0814f371426c80a6812301b40258293052a0a14054884b0f2215d4830840b03020a8404840e5812e14940368575044a012c14b82950d1613a40d7409780960a14054884b0f2200d404b8015002246ca053c0112682083204bc01116a6498c5d4404b80da15d410586d122f6012a041c6ad0db20232036c2e90152212c008927319b5012600a808c806b2b6c008c01100da010c0f140118b8200d46bf8011093a01b417486230c5e020c024809702a2029c18080e70d662792053cd7f009200440418097177e029c54840978c2a35fc008849d00da0ba4311862f0616178c024820717aa1a74358884b1092215440d87a30f261eac04b8c19023e244493d409797aa1a7418091c701cd00d66bf803480233714008906901ca025c0918011015221543d5884b1b8a012430a8c1904320a4c5b1806d0ea640b2072c011009203946478049225e080a072c0a91096206c6e293310cba198c072409780223714834804912a601246e280a91096206c04b81971d02328204bc12300223714024821d1832087403686230da2197c6108097036908660088dc5009230f427b89ea82471b3c10c40e58152212c1c2917d02450046008803580923212008c04903c608d407282930022039c4e4820a8023078c11a80e505260b84054884b10561fec40d8dc500da081c11e8967196a15bc47483f706c200d41be81e100220bf424b9260847b078c11a80e50152212c40d8dc51d0232d2072c29300da4b9430a80a910961fec40d8dc50c4608746bd80e5060203ec09f819701ce0fcc4008586846b1854054884b0d1e400c39741e380920a620cac2bb0d8e2db206ac38f05c5012606a82d90152212c02481e3032e06740ca806d0c4a) (q (ReplayFast.packedGroup 6 0x7e00f8499002a0014276806124720dec02381a7009207fc06b808b0102025449f861503ee20a204bc0052472126427686ab012e0e2c0cd86db07a24bba04bc0052472274c5d181ff09da1aac24c9167018614c40cd829511524d6a04ac0d7008e005419c85fb071a160a040d20d055e0202045c005247200541bd81ff012a4d7c30a808b022a02a417085b307524e5c04b40a9a06e16144398a4c812b126400a800509da018491c837b008e007c0d3804905061aac0ff80d726be26bc045830102860c844a8836b012a08040c88339116a10e421785bb0c6e176c76c8c030186295a045c6cd24720dec00a861501160b842d983a9012f260452d408b8d221442024c28300f201f4198832100aa185402440558d9a237c4d1889e803f001491c84ed0d562b7c11b8015000a13b437b81a70116035c91c86ab15be00f42d8804706f6018424c88b511f20a0c00f88f5114a01268f088791139007e1c788b5164606e41608538800b0014024401383be40dc5d14005803e00540b5809726de004c00f809726de1264002801501b21aac03280550142053c053c28d13be17847b34055852e0d6c14681a702e2277c2f0805500ae39ca04bc005003e005412f801506f601dc06c80d700220da41238339021215bc1bd82cf0021025619c929a803f005400281ff19c60044123801f130202ba03bc011066224cc11a93450431007e09181ef02563e94885821d048605141c0831f1b760c541794005800a000c0ff8ce2800b000c24c8359000a007c497811d02e9007e00a825f052600449a7810913be0e0a002c00303fe1dfa001c0030009004e13489df003d000e03b800303f6004c012c98f0bb20b6c0dd401380ee000c0128af10026020404b8459016900960018077004a07ec008818b030a078c0d785c5042211f414783a9003d01de001816b0119009600180c0803f1784249828d034e3dc2009c6d500260a9c3178080800b0234001c0d502d6007c0868111004a02a40018109000a0c9403b80a6800b188c0098ddf10160372001c01f01aa05ac01280a9022a043407d80110006377c453800b01d5000e2f1801f004a0bc406a816b0152045408686d500260c9435580e50a4e05ac3128095114e001496a8b5f0005039606a816b0016004400f811501f603aa012c0d502d6002c0128d351d9207840f6801101aa05ac00f811501ca03d4084810d01f6004c34889b90ade1a4469183f3035e083c3934025803e045401280f5892a0602012c0d5003e045407d816b002200943fe80f50212188c09f83f31a2e060207ac6910c1e49a2012c0af003e0bd4142811501f6004434890a1004a042414f89b9032e1ccc0d74025a14203540578285003e05ac8cc86230026009499a401f81aa1b54008830502ba007c17d82f903c207d40f880af050a0a6c084856f01ea05a46a2882c81eb189404a81ab20ba2bac91889c6803f035407a801f0abe017200fc0d501ea057c008816b05da04242b780e502ba007c15580af03c205a43a586cd0605057e0b1816b00260c14047804502be36cc2388326803f03540b580f505da03940ae8013003e02bc1d68109051e06841c381ae81eb03540b5800b01e9057e14982ef1bbe08ca07ac15d01aa05ac00986d500220c1407a8625012a06ac8a3905d042a0dec02389c707e649e41558d7b03c2042468d882d0f7a1fb44748de504f103d6187815d0d9a03540b580110d22098407a829901aa09840ae86cd02d600443488385040503d606a816b04c20c3c0ae801101ea0a4c17e8d7b03c204242b78169105a20cc41887bd0fda1eac3ba88e91bca082c61f83f7084a194419d40f581aa05ac0b3815f02ba004c1828db3065e0b7433f868905360bbc13391cd01ea05fc1649185073105a61b081ae82cf059c06a415f81aa059c0ae868b1af603540b5801302be05a417e81f102d6232424f9079074e098c16f82c882d30ddc195415f8d160bf40f68625012a0db4107804720b9057606a852702ba0c1c073415d81aa05ac00983050a4e057c0b3831b02ba0c9c0c3832082bf149c18282fb05f207b43458d550636039a0aec0d502d60574176918682bb096c06ac0d5035e062c008869102ba057c18981690dfa0ad4112830700860c8413d83d882d3057c189815d027304e40b2c307062e039a0afc0d503161b340af8109035e0fdc00886cd035e1a443df804304f5057e0ae801101aa06bc30d82cb060a188c0fa8d7b05f60a14187822d058a02bc0da8197236240e20aec2cb021a05a408a80fb01aa0044084804301d706bc0c0827b03510356106815f04ea1bf406a81110a5a189416586d5069e06c411888a7211205b417a815d0d4e08ea06ac52d012a059413a8625060a04e41ae834f0fb22e6407582f9090626ec14d80d5138d0b2e18286d50722045418982cb035e189413a86fd069e06c402182f925b24222165c39106260454147801108360b2c1c9810903420e2441d83f306c609ea1c8c39102120e4e008815f035e186c311828f0ada062c10686d50596263c12c88391036450c451827b032e321c90486fc84b307d415586230ca61cb4314826b01bb037443e415f83ea188c36a80950a5a09d445386fd04b2057a1c8c28f031600441828391035e189436487ef00860604867829687230fdc1c4c5e300220a3c2b682cb0342) (ReplayFast.packedGroup 6 0x134437c8015183625c404d880f185e25140b88c18802b012c00d8049000a1b3c77a85b1000601bc34a806109a2022c002806f05121b3c34a806109a21be402390d1232e001c00a90a120210126002806f0512000c03084d10df232c4885804721a20122025c005000605ac037806109a232ac61082892102055c05c8ccc8093001c024401b800a05ac037869500c2134400d89e313b6284436792d714021dac00b926d138603344d7401b800a01bc04085b1000605ac34a806109a2012c00d86cf010e32ac045c11325ae2cf400b8c84810f0014037808700c2134484080650171006e002800302d6308460d81570035021e14482871775012e0b58ccd000a000c03786f926822fdc65892a900961dda040ce5f000901f6002815702d63a6a03dc1190009005e00286f9002e088203cc34b106d006e30a80b9095a006a037c00500c213c40ab8ba3068229cc002806113a6055c02b806f000613445d48b97017218541298d8b0f8d01be002815700dd01de001929e80e3015c1998ebc80df0b841998a6e80d302dc3fc4067800a0164126406582ae001202cc00502ae0164031c00301bd01660028ef50cf20f8c02c8b1d002e01ac0d380390a6e11941f98c33234e14e202cc0690a6e0fcc1a3805880bf3dc473783451ed500e6159841506921412012c02500be018c03283450072398a032cff10a063cba031c351069207ca02fc05f06a20d24756405f9d760d147fc402586f211d41a9802480970c04024c60b0029011e4b880f8808700140d281d109250106746834d1f5d0076025821680370cdc05c82e11389005618483130345004e027833721e1004602081831e11002e18f8320800b02bc0f182e50021000e00a801d13be019402187cd0006007400a806500860a2c00286fb00be450452a4005802a012400e83410315000e00a80030086002c0ba4003800a005416e801b0022012400e8003141a0424368801319c623b407180db0bae167406582a880270d0403140038036001400a82dd00ce097c00180770092004400e8827008e0d0400980e3047a0ca42eb8fcf075a0cfc8b283671d2d019e00a80490022007467183410025006e1bd8049003a0d4c00a8ce304d2006c001800505ba1264909823d06523f441f78e968093019c024801d002a2ce4005808c80cf019c037862500c901be0378049003a01c46718cf880cb0054008800504be03040328663025d01c60248067085e10fc00a806f003a001403880a301220bdc16d814b1e96029a038c01d009233e4037c06700920054008801d0086000c037807100f20dec0b5842f092202cc234819305b101e60388529003a338c09d89ba80e3007421e8ce31d3501be00a80430119019e033801501e600740a8801080cf012400e8015092639541d680a280cb097c03880ae80c72e8c08581de80bf007486b40498092005400e85e080ab0b5c7fd4049802a001402f40259e6a402c2819004803b007400a80050752009201ecf57067e39a200ac015009200f49ac4049800a48e4372810e807b13b400286a3002a018424c852904ba22ec01e82d5021e019405087d30dc608a42ed903d0b360ac42d2806724f2010c1948283143626bc5aa8fcf1ec2030c536403d800a1bdc08740399d66140c75d401f868202ec644401589da018400282410dca018c3bf4005800a148c00a84ed00c209c200ac005002a1b7c355849902de001429480150486373c00883110d9a007c07d873100721d64094401f800a14a400a852b013a007a01cc52b002a00e200fc0050a520054121852b0022007c01cc11f007207ba00fc015051a007a01cc19f06221b34624401f800a14a400a82430a560c4436686f3003e3124091401f8486373c00886cd003e00e414982f9169e423418781e10436080a01cc1eb010e428c8dc401f848603fc76688a100dd001600f8993003e001491c81ff01ae011c2768061002a126401c85b1016a3eb41f6818906de0abc2bf8081050626a431b806d031e3d7c7c0807b039a29ba01cc01f002a00f457a800509da01845b9804914de09b491c92ff03fe035c02384990506100c02a80388093007c00284ed00c200f45b9801515ea48e453791c30f721c440ff8499008e035c0408095175e2da404b912707da029201ec01f000a48e40ff80d7008e13b4030801509320124040803d050626a403d81a71eb900f6002923903fe126400a804701ae0124040801f09da018403c81a7007a0d9403dc9a9149e40c40ee407989320054002923903fe011c06b80490102025400f8c250d2a13b4030803907da176c45a8b2b135231249698a4e8093001491c81ff01ae011c2768061002a012434080558d120fb4157807b00aa0c343558adf002a26d42ed88b50c4d0156344830502624232024c015000a069c91c92ff008e126401c81f706c900e635580a8803f001491c81ff008e0dec27680610d56005424c801f0ad619ac2b78039016a0154125906f00f202545d782a10f2a1d74024407986f602ac05688f507a24c5c97e903703d2234a02ac499000a48e42768047003e15ac05a80610d5600e42b781ff01162ebc04a807900fa015419040b58d5616c419886410db602a60cd83691645022e00f866b05421e543ae86ab0932007c2b580390ade001491c837b09da018400a927d012a012693689b10b19)))) (q (q (ReplayFast.packedGroup 6 0x451c093401ba23238bc1198209213e20fc0a080de800f006c0038067000a004c35291cb16b5001e0338005005a001c7bd801b1f8a074c00782a50d4a472c02c802b057a3c1c4218131004e3c8c38a8147018a1cdc077402b9ef63ef412782a5024a04ec6868ee5004e00ac38a8717222e1c8c89181b701123d5c0bb87f6804f3434772802b0ff1001e002801b005a001c007806900a2019c35282b7057e0aec8e580271f7a1aec27c80df258604ec0988cff024a068c6868ee51e46445403a8fa102f600ba03ac6bf03290146009800f05aa006c0038051001e0adc03b8075000a014400d808c80ef001412b809080d3001400d802d000e0144007806904ae01dc048c239038641e494f84f907e101de00d8067001e001c0288005056e023403ad079048901a67e289af03b200be88c8f5680370014016800f0d7a1754017806700364464717818d057e0aec0348f571f423ef401380991d9208cc4f1811b116501a612b80770385009e7e180f71e0d006e0028013001e019c2ea86b70d7a001c7bd8f9720b60a0c0348229003603dc001828b1e02451c94f87db20a2031c15c8027091a0582034c4cb12f619f200dc0050026003c4e989af0d6e16c400382291e8206744f380131ef60a0c029801b25d64d9a017c02d001600bc0e5801313a6000c4e6807516b63d5a017c00b0396003c016800710ee16c42e38005002616c435c80690cb24dfc017938c80d316c480c8659000a1ae43a88b53005f22d411080de805b00bc034802d054a019a034c005000600bc03384f3039e26bc03a929f01be27340098125001e0a940e780bd1ede03dc09e87db0262354c77d8ed723c60ae4015806901fa0be438b8f490e46456c0fe4075800a037c37b84fb0a4e27342b48f6f01ee133477d405b83ca0012016c1cf017a00b403a8a82805f000c01789cd0016076c0ea83d11ee100be4e6929f0016001405e800f03b607547b88f411ed61af42ea8ba1005e3dbc0e28f69054a0afc77d80f7029a03b402d408d89e60fc2045c01304ee293a00dc0130035021e00982d4810b004c082408193462e4203fc01319e501f603e8f9903b2450473e407d839a072c8a08ebc80f73eb40024071800a003c75e86bd1d71019e00982d5001f003c0388f6313a626bc0ce806680e3000c4e6406f802634f408b4067801e2862032c221073101861d88003228d003e00791411d3a015c00540458686030c655400f802600148a08e9d008a0a947008e0300c20554001808523d603c40828d5316b616c42ea8ce51f663bbc94f84010386003c7b14061800a450474e8f0b01ee13cc7f04059802605d2022c01500b201147774059802604ec0ba4045808a46947854045802605d40928b5b1aa63814098927d1e52000c94f81c100020164022800500064a7c351910d045101660a380c51f6601fc7b1821301d2201c392872122761d7c08180ef119e24ec0804055802604b4113403d8026069c0fb812d050600f4023404b8026069c0fb812d0506363a023c013034e07dc09682831eb1002e56d800b156e011c539404989e20012005cadb14e6002c4d74047808e186c1ff400b80062af4005852502b62b4c36680c88017004c0058175000a1bdc0248625037e40bc547400b8c2a002c00286f7053a442c547400b95a6000c55e90b50d9a4e5c5718307022a002a024c0131536069c5308c0b025a0a0c6c78334808f000c55e403b995602e46558ba30686420200fc00319562e8c66680b905c24c9c964401b950e0a0200bc005002602140ba4013800a006c00f800302ae00ec501801314a2005c06f403b800a011c0ab801f000601bc0ce8a07002700140238333003e000c03d8cab0682004c03086bd00ae00ec7b883eb1ce500ee0028047003e000c03d8cab0682006c00980610d7a069c01d801719f201c200dc005008e007c001807b1956004c03086bd00de006c4fc8c7f033a17140ab8341092601c401d8f70803700140ab8005008e006c2e2801f000601ec655847d00c2004c35e84930732015200dc005003e000c03d8cab08fa011c00980610d7a280c0ab84930035011e0028157000a007c001807b15721854037910b150a1be4023827501bd007e00f80050cce199403790af00c1007e002801305a6012430c8615003e2c1c002860b00c2004c35e806f09a2137c595815b00cd007e00286150c2e1834305806100261af402c806f09a2457c02584df02b627f4002801300c21af402c860b22be1344037860d0c2e185402584df02b601ec00286151562055c00f404b800a004c169806f00c21344025815b1b2243043f9878d05420a8c142819717e62edc6ba8d348097001400982d3179d0126002806109a2034c0374047800a004c03086bd0006124c1cc8205153a0b847fd401f8926007c002801300c21af400dd16700e1005604280048027018c00280650df205ac00a827500fa000c030801319564a6463688471fa9004e002801502d6000c030806500361b3437c8edd0b6209d403784d10682154c40788130f121ecc3f5871106aa004c642896b167a185c12c8cb508620b5c6584013a19e004c500401b82d6006c2428313022a04e200dc309062604540b2831d03f20bea00ac0050096000c037869500c2134400a89e3140e1b3c96b8a010ed6026c50e4015800a012c001806f00c2) (ReplayFast.packedGroup 6 0x4400f801500b200a4182807f01da008c13e81350dc21bc40d38085012e130c00e84c705a219f45b3822301ce23ec53f83e500490076000801500521b8400e80108053000400a801f01da021401380290346441c81f8371186500a601480010046069c00f80ed04fa450401240298002004436e8015003b12fc00e40259b9a002a011c0030002005400f808500b2009c03f8023116e48fc1104023802a008c1e783988047000400a801f01ba021c03f8059061602b404280ed004e025c053806b004612fc26384c3075a00741688b2316ce023c31e881f056a4c2418981370049006e36684d5165600a400d8de8805339146554023800200e4883923e803f012400ac001002a021a00bc9cd019100561d48015012e029405080dd00b23a6c17380032282007c02280170b52169c0268012802f000c04b80a501423a6c00a80dd00b20b9c00f80450732450404280ed0dca1b6c00b84c917c60d5c10f802502a604cc1918ca50c7a300a00fc399135e0dfc4f683331ff5005e0008097014a028400a80dd010a1b9c37286db0dc60d640cd8093003a0ae4916930925ea056467a82f2802b025c05280a122820ea474d803c80270e6454e91de8023021c000400d84e609dc5244005a25e0ad45954001802a00142638000800b0044002807f0026003416385a5000200cc06e80731a65004e03f8013001a395c00040138b56004600084bf098e029c006843506b2004c008806080271b6c06a4011801a02cc07880ca801f203c327400d8002029c00a80131746003453c8287135e007c565400d80d6005406e8011001e00540098017001a0b9c4f680571d1a02ec03e401f800600ea006c1a7001a29b41be40138002029c1a0800f002300cc000400d834e02640748f4e800b029c000c00b000a0234000800d175a0b9466b400d802a000c058800d09ae2e5c05f8cb0801b286405f89d280030014000800f07ae02f2000c005000202340068fe91c0e019c00584770c8e190c7f380ab002a1b8c008801301620f7c1e8847d164a065c1158a8118922e32009cbad1022335a002c015003e3a6c01440018016000404b80a900d200bc37186e50142007c001800504ee0d040168095001e02e419b803700de3f5a002c001015201a404b802f0142000c00f800b1f6a378c19b80f6800300142d88001175a00ac0058cd704ee18546f193508003000400a80ec8003000404890cb01d607dc7a74001801600040d98023007e0274009827e8047008c1ef85da8047027c0058bdb160a00040d980cf015e3a3401183d707a2003c7d7845b00be0154103804080bf002c00081b3013602ac00a86e30dca02c42a68fb702b23394266844500be0522058cba3017e3332020c47108d63edc7d8854d083a09242818ee302363c82011c0230082119482140af8016004c066864b001e0f5c74d4055834e07dc02a40919c5e071c865809d1e1200ba046c069015101f65578277012101be5ed931d1ec900463738e2f008e01bc716801080bf0b341638293018d00a61a0800e8047003c19f8e8c80370d0400f40198006001e0039343001e021c003801b00a200648b38505097e00744e6805f00fa002a00ec2b70489006e005800f000e459c28280e5003202bc06180a52686166c10485a5139a16c400d808d06fe00a47378e7d03923a4405a80f28033030c007800701ca00642ed80a48033003c00380af00a2130c00c8085076100666d39167004600641ba836906e6021c070806106b200740588323004902be024800701b602bc00540db8006028406f91470a4e2e6c2b440af8006028404b80a50b62163c00791670a0a27349a180af0b3e169437780f90ad200a42648ebf1cfa021c06f82b104a203d415281310572398c0de80da815f02844e68097014a16c48b385050b4a02340148e7d1cde0724748806701be0c2c05740f99d523e4c04681cf24323efa07bc173196103d60bb8179225639ba079c9af22ce273407092ab011a08bc1bf40db9cba0d347894029869a3adc014404f809e0252046cea904de3e4a027c0b9009e0232061c00b000e000c00780a3004e459c1998ebd200e0d349a18ffa8037015c0228eb8800f002c001801b000e45044e68e6f00fa01a400789cd1cde451c06f850500fa028c73e81c91d22019c11080dd01b2413c75f80670616141406080af082601b40618dfd128500a60078f7100a23dba00dd141000e000c00d825701b5004e009802881e3004c85f40ef8026416a076c0131aa503ae009812c81d3004c18c40e580262b02071c013061903760098b5a81b7004c14040d980262d7a002c7d30009035e0098b8e81ab0bac00240cd962e0012065c9a70009032600992ea818f004c19640c58026293a006c0130019030e0099246818306b400240bda3d6001205bd1cb000902d600987d0815f26d400240ad802649f2055c291000902a63618004814f13cc00240a58c820012051c6b90009028637b8004813b1a94002409b8d46001204bc6a1000902560098c3e8123004c61b408d802630e2045c01313d502260098a6480ef004c5b9407580262dda034c5d50009019e009828280a31af4002403f8bce0012017c595000900b60098c4c8057004c62840278d76001200dc005001e446473785051d22075c75e86b70baa022c00d80050baa38bc119803f253e)) (q (ReplayFast.packedGroup 5 0x5e03480068013001c00485da800f001c001801b002e0062003c00713a6286402585808037001c0458007135e4d9c4e9807b143217dc083401980f60162003c0191752000c003854b0012006c00c8bad172e135c5bd8b8d002e0162003c0030012001c00d801901362e8c5d68b97014202dc1a1805d16f62e32003c0190136001c05b801d0042029c00f402180062e8c26b8a692006020200fc09b000e02dc00d800301be002406e808501ae005c2478c02803b000c00c809b016e2e8c04a808909ae0074053801f139a4bec06e8fc6803f4504760401d8112171403b401b800600645d48b97000e006c001801909aa18545d184d715fa01d4139833d0f6a44dc92b400780f6000c00c8ba306823a6c003401b813602da007d0b512e2003a00cc01900f6000c005827705ca0cf43da8cb112e2135c666401980160b94016401581a61994333908a8003028c000401380a20002004c0030002002400d801500d201ac028858f0732167c2d2859b003e0074009802300320094033905101de03644658255040e08fc041918700423a947438e8503ce0a9415680d11cb5008619f8ffd1f523fc40be8c4f0bd6117c01040259d1e0cfc7df40239f260cfc73d4019803a0054034806b003600241cc859f00323aa43258eb08033004c00a806900360cfc00c40138002007400a805100d201ac00d8009073216942cf8eab1f2a008c00981cf1f81008e000801500d200241cc859f003a0144800801b0b4a3e541288ff708b6163c135806720a203bc06c88cb1c22081c041817d230e3fcc62785eb00431df43a38630803b000400a805100d201ac00485a50b3e0074010802306a63a4c73f8ec300ce414407780d91196095410380831d16461c0be8eb51c661dec6274023804200540348009153a01ac00d85b100e2015c1bf4021802a01a400d80210031007e298850500421052004c00100360054034806b00a2000c00f86830d0a14c42828021058210540048500803f018c00080150146088400d806900d6014401e401b8006005400d8e12803b2a7413b804e8037119400e801b01bd007600e8001002a182c936806908ca1244051801f0086037a00fc001002a028c0718034803b000400a8e1900d211dc03580510b6203ac00f81a7003a3d641a68e68803f000407580151c3211dc2d881a7003a000400a806900d6100c232930f20b2028c7ad8f530e7610f41cf8f5503460d5c2818f1702a604d4901401d80a6031200dc001002a01a403580a3044203241808121148a382200ac001002a009c00d805b0065006e0008015003e0074013802300b60164189852d0a56134400d401d8002) (q (ReplayFast.packedGroup 3 0x6450c401d8006049406f401b80322d4c075800b003200340cc802d1aee0a8a000c001000d006600680bf00150036006800a8027176c003400d9752001c00d800d00d2012c0fb82e91759003600e80b900ea006c0068007002616c402381f715fa0b8c19f8018803b000c00d861500ce069c03a800d0d22291c6c7925680370074003801b00d201d45d690091046206c3d5883905fe18a43158baf233a0c3c6cd842d16e10076001800700022e5c1c28b8d003a1b34367815b04ca2dc200ec9a300e9006e001801b01722e5a00dc9d300062e5c00380010026015c1a1806300d616840328eaa80330d2c03c91490061) (ReplayFast.packedGroup 2 0x480170002335c00582e50019000600c802d0006003400c801f000232c466684d7002a25c436b87b5001d0006008801d001a002c00d801914860004152858f0a4e03046ee800700260d7c31b806d004200141614021800208841f38534803f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33357 : (runProg 6 (evenMask 217) (s33357,get4 s33357 0) p33357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s33357 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7814,(R u1 Z5 1)⟩,⟨Z1073,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1073,Z1073⟩,⟨Z1895,Z5509,Z1895,Z1895⟩,⟨Z2766,(R Z6549 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z259,(R Z4060 u90 90),Z259,Z259⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5100 u84 84),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2052,Z5712,Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z6816,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,Z4332,Z615,Z615⟩,⟨(R u126 Z1530 126),Z5211,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2308,Z5986,Z2308,Z2308⟩,⟨Z3319,Z7222,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z827 1),Z4660,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,(R Z5361 u90 90),Z1724,Z1724⟩,⟨Z2576,Z6286,Z2576,Z2576⟩,⟨Z3530,Z7587,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z4906 u84 84),Z1105,Z1105⟩,⟨Z1931,(R (R Z5571 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2806 126),Z6600,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5130 u84 84),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5749 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6846 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z650,Z4396,Z650,Z650⟩,⟨Z1584,(R (R Z5246 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u126 Z2384 126),Z6036,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,(R Z7343 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z885,(R (R Z4732 u63 63) u127 127),Z885,Z885⟩,⟨(R Z1763 u114 114),(R Z5399 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,Z6392,Z2646,Z2646⟩,⟨Z3589,Z7638,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5045 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z5628,Z1965,Z1965⟩,⟨(R Z2877 u127 127),Z6686,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4212,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R (R Z5166 u84 84) u114 114),Z1376,Z1376⟩,⟨(R u107 Z2219 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3119,Z6879,Z3119,Z3119⟩⟩,⟨⟨(R u74 Z695 74),Z4483,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1634,Z5290,Z1634,Z1634⟩,⟨(R u107 Z2432 107),Z6092,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3430,Z7496,Z3430,Z3430⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4782 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1835,(R (R Z5442 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u56 Z2677 56),Z6444,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3633,Z7708,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z166,Z3876,Z166,Z166⟩,⟨(R u71 Z1171 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6771,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u74 Z490 74) u76 76) u90 90),(R Z4267 u90 90),(R (R (R u74 Z490 74) u76 76) u90 90),(R (R (R u74 Z490 74) u76 76) u90 90)⟩,⟨Z1447,(R Z5188 u84 84),Z1447,Z1447⟩,⟨Z2260,(R (R Z5868 u63 63) u127 127),Z2260,Z2260⟩,⟨(R u126 Z3199 126),Z6980,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4575,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z5320 u90 90),Z1659,Z1659⟩,⟨(R u80 Z2495 80),Z6232,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3495,(R Z7522 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z1023,(R Z4824 u76 76),Z1023,Z1023⟩,⟨Z1856,Z5484,Z1856,Z1856⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6494 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3689,(R Z7759 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,Z7845,(R u1 Z11 1)⟩,⟨Z1077,(R (R Z4877 u76 76) u114 114),Z1077,Z1077⟩,⟨Z1903,Z5519,Z1903,Z1903⟩,⟨Z2771,(R Z6560 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z268,Z4083,Z268,Z268⟩,⟨(R u57 Z1242 57),(R (R Z5109 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R Z5732 u114 114),Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z6824,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z623,Z4344,Z623,Z623⟩,⟨(R u126 Z1542 126),Z5220,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2318 u46 46),Z5996,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3323,(R Z7248 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z847 65),(R Z4679 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,(R Z5368 u90 90),Z1735,Z1735⟩,⟨Z2584,Z6352,Z2584,Z2584⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨Z1112,(R Z4950 u90 90),Z1112,Z1112⟩,⟨(R Z1948 u46 46),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2825,Z6622,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4175 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1353,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1353,Z1353⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6858,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z4407,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u127 127),Z5260,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2391 126),Z6048,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R Z7357 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4755 u76 76) u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2655 99),Z6404,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3595,Z7662,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,(R Z5639 u114 114),Z1971,Z1971⟩,⟨(R u56 Z2885 56),Z6700,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4224,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1389,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1389,Z1389⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5838 u114 114),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3124,Z6911,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z719 7),Z4499,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z5296,Z1639,Z1639⟩,⟨(R Z2451 u127 127),Z6180,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3445,Z7507,Z3445,Z3445⟩⟩,⟨⟨Z971,(R (R Z4789 u76 76) u90 90),Z971,Z971⟩,⟨(R Z1839 u35 35),(R (R Z5453 u63 63) u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2681,Z6452,Z2681,Z2681⟩,⟨Z3656,Z7729,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3881,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1177,(R (R Z5078 u84 84) u90 90),Z1177,Z1177⟩,⟨(R u71 Z2013 71),(R (R Z5686 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R Z4284 u90 90),Z514,Z514⟩,⟨(R Z1470 u30 30),(R Z5194 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2269 107),Z5918,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3204 126),(R Z6992 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4587 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5334 u90 90) u114 114),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2501,Z6247,Z2501,Z2501⟩,⟨Z3503,Z7534,Z3503,Z3503⟩⟩,⟨⟨Z1049,(R Z4836 u76 76),Z1049,Z1049⟩,⟨Z1861,Z5489,Z1861,Z1861⟩,⟨Z2732,Z6504,Z2732,Z2732⟩,⟨Z3707,(R Z7765 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R (R (R Z4888 u63 63) u76 76) u127 127),Z1086,Z1086⟩,⟨Z1919,(R (R Z5531 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u62 Z2780 62),(R Z6568 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,(R Z4099 u114 114),Z291,Z291⟩,⟨(R u57 Z1254 57),(R Z5116 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5738 u114 114),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6834,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z631,Z4364,Z631,Z631⟩,⟨Z1554,(R Z5229 u114 114),Z1554,Z1554⟩,⟨Z2336,Z6010,Z2336,Z2336⟩,⟨Z3335,Z7278,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,(R (R Z5376 u90 90) u114 114),Z1749,Z1749⟩,⟨Z2620,Z6360,Z2620,Z2620⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,Z4977,Z1118,Z1118⟩,⟨Z1952,(R (R Z5586 u63 63) u127 127),Z1952,Z1952⟩,⟨(R Z2851 u63 63),Z6666,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4192 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1360,(R (R Z5142 u84 84) u114 114),Z1360,Z1360⟩,⟨(R (R Z2161 u10 10) u46 46),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6862,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R Z4419 u63 63) u127 127),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R Z1605 u127 127),Z5266,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2403,Z6060,Z2403,Z2403⟩,⟨Z3385,Z7375,Z3385,Z3385⟩⟩,⟨⟨Z917,(R (R Z4768 u76 76) u90 90),Z917,Z917⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2666,(R Z6412 u28 28),Z2666,Z2666⟩,⟨Z3611,(R Z7691 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5061 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,(R (R Z5646 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u56 Z2897 56),Z6712,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5176 u84 84),Z1393,Z1393⟩,⟨Z2242,(R (R Z5852 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4524,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1643,(R Z5301 u114 114),Z1643,Z1643⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6195 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3451,Z7513,Z3451,Z3451⟩⟩,⟨⟨Z977,(R (R Z4795 u76 76) u90 90),Z977,Z977⟩,⟨(R u99 Z1847 99),Z5459,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2685 56),Z6464,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3668,(R Z7739 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3988 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1195 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2949 121),Z6802,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4308 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1485,(R Z5200 u90 90),Z1485,Z1485⟩,⟨(R u107 Z2274 107),Z5956,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3208 126),(R Z6997 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z4635,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2515 57),(R Z6256 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3515,Z7559,Z3515,Z3515⟩⟩,⟨⟨Z1054,(R Z4842 u76 76),Z1054,Z1054⟩,⟨Z1870,(R Z5494 u114 114),Z1870,Z1870⟩,⟨Z2744,Z6520,Z2744,Z2744⟩,⟨Z3713,Z7803,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1923,(R (R Z5541 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6588,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4119 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1279 121),(R Z5125 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5743,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z644,Z4380,Z644,Z644⟩,⟨(R Z1579 u63 63),Z5237,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2346,Z6022,Z2346,Z2346⟩,⟨Z3353,(R Z7310 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z875,Z4715,Z875,Z875⟩,⟨(R Z1759 u114 114),(R Z5393 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2637 u35 35),Z6370,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3570,Z7625,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3827,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1126,(R (R Z5001 u63 63) u127 127),Z1126,Z1126⟩,⟨Z1957,(R Z5602 u114 114),Z1957,Z1957⟩,⟨(R (R Z2873 u120 120) u127 127),Z6676,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4200,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5151 u84 84) u114 114),Z1370,Z1370⟩,⟨(R u74 Z2177 74),Z5819,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3115,Z6874,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4467 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5273,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6079,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3424,Z7489,Z3424,Z3424⟩⟩,⟨⟨Z940,(R Z4776 u76 76),Z940,Z940⟩,⟨Z1831,Z5427,Z1831,Z1831⟩,⟨(R u56 Z2671 56),Z6432,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3617,(R Z7695 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨(R u71 Z1163 71),(R (R Z5067 u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z5653,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6727,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4251 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5181 u84 84) u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2256,(R Z5858 u114 114),Z2256,Z2256⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6957,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4559,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1650,(R (R Z5312 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u80 Z2487 80),Z6216,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3456,Z7518,Z3456,Z3456⟩⟩,⟨⟨Z986,(R Z4809 u76 76),Z986,Z986⟩,⟨(R u99 Z1851 99),Z5469,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6484,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3674,(R Z7745 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4036 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z5095 u84 84),Z1203,Z1203⟩,⟨Z2041,(R (R Z5704 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),Z4316,(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨Z1496,(R Z5204 u90 90),Z1496,Z1496⟩,⟨Z2282,Z5976,Z2282,Z2282⟩,⟨(R u126 Z3303 126),Z7203,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4647 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5352 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z1064,(R Z4849 u76 76),Z1064,Z1064⟩,⟨Z1885,Z5499,Z1885,Z1885⟩,⟨Z2755,Z6530,Z2755,Z2755⟩,⟨Z3733,Z7809,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7815,(R u1 Z6 1)⟩,⟨Z1074,(R (R Z4862 u76 76) u114 114),Z1074,Z1074⟩,⟨Z1897,(R Z5515 u114 114),Z1897,Z1897⟩,⟨Z2767,(R Z6551 u28 28),Z2767,Z2767⟩⟩,⟨⟨Z261,Z4064,Z261,Z261⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2057,Z5715,Z2057,Z2057⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z618,Z4339,Z618,Z618⟩,⟨(R u126 Z1535 126),Z5212,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,Z5988,Z2310,Z2310⟩,⟨Z3320,Z7226,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z840 65),Z4667,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1726,Z1726⟩,⟨Z2579,Z6288,Z2579,Z2579⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R Z4913 u84 84),Z1106,Z1106⟩,⟨Z1937,(R Z5572 u114 114),Z1937,Z1937⟩,⟨(R u126 Z2807 126),Z6608,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4147 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5132 u84 84) u114 114),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5752 u63 63) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z651,(R Z4399 u114 114),Z651,Z651⟩,⟨Z1585,Z5248,Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6039,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩,⟨⟨Z887,(R (R (R Z4750 u63 63) u76 76) u127 127),Z887,Z887⟩,⟨(R Z1764 u114 114),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u99 Z2647 99),Z6394,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,Z5630,Z1966,Z1966⟩,⟨(R u56 Z2881 56),Z6688,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z387,Z4215,Z387,Z387⟩,⟨Z1379,(R Z5167 u84 84),Z1379,Z1379⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5833,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3120,Z6880,Z3120,Z3120⟩⟩,⟨⟨(R u74 Z696 74),(R Z4491 u114 114),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u80 Z1635 80),(R (R Z5291 u63 63) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2434 107),Z6094,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3433,Z7497,Z3433,Z3433⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1836,Z5446,Z1836,Z1836⟩,⟨(R u56 Z2678 56),Z6446,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3635,Z7723,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z3877,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),(R (R Z5671 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6774,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),(R Z4271 u90 90),(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,⟨Z1459,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1459,Z1459⟩,⟨Z2261,(R (R Z5871 u63 63) u127 127),Z2261,Z2261⟩,⟨(R u126 Z3201 126),(R Z6982 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4576,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5321 u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2498 80),Z6240,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3498,(R Z7526 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z1032,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1032,Z1032⟩,⟨Z1857,Z5486,Z1857,Z1857⟩,⟨Z2719,(R Z6495 u28 28),Z2719,Z2719⟩,⟨Z3690,(R Z7761 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3755,Z7846,(R u1 Z15 1)⟩,⟨Z1079,(R Z4879 u76 76),Z1079,Z1079⟩,⟨Z1905,(R (R Z5520 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2772,(R Z6562 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z269,Z4084,Z269,Z269⟩,⟨(R u57 Z1245 57),(R Z5111 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2078 u72 72),Z5733,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 Z2963 121),Z6825,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,(R Z4348 u114 114),Z625,Z625⟩,⟨(R u126 Z1546 126),(R (R Z5221 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2319 u46 46),Z5998,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3325,(R Z7252 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),(R Z4680 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R Z5371 u90 90),Z1739,Z1739⟩,⟨Z2585,Z6356,Z2585,Z2585⟩,⟨Z3546,(R Z7593 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z4951 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨(R Z1949 u46 46),Z5577,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2826 56),Z6656,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4176 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,(R Z5138 u84 84),Z1355,Z1355⟩,⟨Z2136,(R (R Z5773 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6859,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4408,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1602 u127 127),(R Z5262 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2393 126),Z6052,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,(R Z7358 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4762 u76 76) u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5410 u90 90),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u99 Z2658 99),Z6406,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3596,Z7663,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5058 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,(R Z5641 u114 114),Z1972,Z1972⟩,⟨(R u56 Z2888 56),Z6702,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4227,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1390,(R (R Z5172 u84 84) u114 114),Z1390,Z1390⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5841 u114 114),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6912,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4511 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),(R (R Z5297 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3446,Z7508,Z3446,Z3446⟩⟩,⟨⟨Z973,(R (R Z4791 u76 76) u90 90),Z973,Z973⟩,⟨Z1844,Z5456,Z1844,Z1844⟩,⟨Z2682,(R Z6455 u28 28),Z2682,Z2682⟩,⟨Z3661,(R Z7733 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z3914,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1182,(R (R Z5080 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5691,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2946 57),(R Z6796 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4288 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),(R Z5195 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2270 107),Z5930,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3205 126),(R Z6993 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4588 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1692 65),(R Z5335 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩,⟨⟨Z1050,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1050,Z1050⟩,⟨Z1862,Z5490,Z1862,Z1862⟩,⟨Z2735,Z6512,Z2735,Z2735⟩,⟨Z3708,(R Z7766 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R (R Z4889 u76 76) u114 114),Z1088,Z1088⟩,⟨Z1920,Z5534,Z1920,Z1920⟩,⟨(R u62 Z2781 62),Z6572,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,(R Z4100 u114 114),Z292,Z292⟩,⟨(R u121 Z1274 121),(R Z5117 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5739 u114 114),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6835,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4367 u63 63) u127 127),Z632,Z632⟩,⟨(R Z1575 u63 63),Z5231,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2342,Z6012,Z2342,Z2342⟩,⟨Z3337,Z7283,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,(R Z5377 u90 90),Z1751,Z1751⟩,⟨Z2626,(R Z6362 u28 28),Z2626,Z2626⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1123,(R Z4985 u114 114),Z1123,Z1123⟩,⟨Z1953,Z5596,Z1953,Z1953⟩,⟨Z2863,Z6668,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),Z4196,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z5143 u84 84),Z1361,Z1361⟩,⟨(R (R Z2162 u10 10) u46 46),(R (R Z5782 u63 63) u127 127),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6869,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4420 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1606,(R (R Z5267 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2423 u43 43),(R Z6064 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3386,Z7383,Z3386,Z3386⟩⟩,⟨⟨Z926,(R Z4771 u76 76),Z926,Z926⟩,⟨Z1818,Z5418,Z1818,Z1818⟩,⟨(R u56 Z2667 56),Z6416,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3613,(R Z7692 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨(R u7 Z1149 7),(R Z5063 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,Z5648,Z1976,Z1976⟩,⟨(R (R u56 Z2899 56) u64 64),Z6723,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4240,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1427,Z1427⟩,⟨Z2253,(R Z5853 u114 114),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6926,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4532 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1644 80),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6196 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3452,Z7514,Z3452,Z3452⟩⟩,⟨⟨Z980,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z980,Z980⟩,⟨(R u99 Z1848 99),Z5460,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2686,Z6472,Z2686,Z2686⟩,⟨Z3670,(R Z7742 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5700,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2951 121),Z6804,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1487,(R Z5201 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2276 107),Z5964,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3209 126),(R Z6999 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z4636,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5346 u90 90) u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2518 57),Z6260,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7562,Z3517,Z3517⟩⟩,⟨⟨Z1056,(R (R Z4843 u76 76) u114 114),Z1056,Z1056⟩,⟨Z1871,(R Z5495 u114 114),Z1871,Z1871⟩,⟨Z2746,Z6524,Z2746,Z2746⟩,⟨Z3715,Z7804,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R Z4899 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1924,(R (R Z5550 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2789 62),Z6592,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4123 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1280 121),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5745,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z646,Z4383,Z646,Z646⟩,⟨Z1580,Z5239,Z1580,Z1580⟩,⟨(R u126 Z2377 126),Z6024,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z877,Z4716,Z877,Z877⟩,⟨Z1760,(R Z5395 u90 90),Z1760,Z1760⟩,⟨(R u99 Z2642 99),Z6380,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3572,Z7628,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5011 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1959,Z5606,Z1959,Z1959⟩,⟨(R Z2874 u120 120),Z6680,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4203,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5155 u84 84),Z1372,Z1372⟩,⟨(R u74 Z2180 74),(R Z5826 u114 114),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3116,Z6875,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R (R Z4468 u63 63) u127 127),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5275,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u107 Z2428 107),Z6080,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3425,Z7490,Z3425,Z3425⟩⟩,⟨⟨Z942,(R Z4777 u76 76),Z942,Z942⟩,⟨Z1832,(R (R Z5430 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u56 Z2672 56),Z6436,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3618,(R Z7696 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z5068 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z5656,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6756,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),(R Z4256 u90 90),(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2257,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2257,Z2257⟩,⟨(R u126 Z3195 126),(R Z6961 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4564,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1651 80),(R Z5313 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2488,Z6224,Z2488,Z2488⟩,⟨Z3458,Z7519,Z3458,Z3458⟩⟩,⟨⟨Z989,(R (R (R Z4812 u63 63) u76 76) u127 127),Z989,Z989⟩,⟨(R u99 Z1852 99),Z5471,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6486,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3675,(R Z7746 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R (R Z5096 u84 84) u114 114),Z1210,Z1210⟩,⟨(R u56 Z2042 56),(R (R Z5707 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4319,Z599,Z599⟩,⟨Z1497,(R Z5206 u90 90),Z1497,Z1497⟩,⟨Z2285,Z5978,Z2285,Z2285⟩,⟨(R u126 Z3306 126),Z7210,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4648 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5353 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6276,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z7583,Z3524,Z3524⟩⟩,⟨⟨Z1067,(R Z4852 u76 76),Z1067,Z1067⟩,⟨Z1888,(R (R Z5502 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2758,Z6532,Z2758,Z2758⟩,⟨Z3735,Z7810,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7835,(R u1 Z7 1)⟩,⟨Z1075,(R Z4863 u76 76),Z1075,Z1075⟩,⟨Z1899,Z5516,Z1899,Z1899⟩,⟨Z2769,(R Z6552 u28 28),Z2769,Z2769⟩⟩,⟨⟨Z264,Z4075,Z264,Z264⟩,⟨Z1235,(R Z5105 u84 84),Z1235,Z1235⟩,⟨Z2058,(R (R Z5716 u63 63) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2960 121),(R Z6819 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z620,Z4340,Z620,Z620⟩,⟨(R u126 Z1536 126),Z5214,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2313,(R Z5990 u28 28),Z2313,Z2313⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4671 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5363 u90 90),Z1729,Z1729⟩,⟨Z2581,Z6292,Z2581,Z2581⟩,⟨Z3533,(R Z7589 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R Z5573 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z2818 126),Z6611,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4168 u84 84) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,(R Z5133 u84 84),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5767 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),Z6848,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R Z4400 u114 114),Z652,Z652⟩,⟨Z1590,Z5254,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6040,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R Z7354 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4751 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5403 u90 90) u114 114),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2649 99),Z6398,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3593,(R Z7648 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3835,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1137 7),(R (R Z5053 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,(R (R Z5631 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u56 Z2882 56),Z6692,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4216,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5168 u84 84),Z1384,Z1384⟩,⟨(R u107 (R u99 Z2223 99) 107),(R (R Z5834 u63 63) u127 127),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3121,Z6881,Z3121,Z3121⟩⟩,⟨⟨Z705,(R Z4492 u114 114),Z705,Z705⟩,⟨Z1637,(R Z5292 u114 114),Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z6100,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3441,Z7499,Z3441,Z3441⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4787 u76 76) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1837,Z5447,Z1837,Z1837⟩,⟨(R u56 Z2679 56),Z6448,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3641,Z7725,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3878,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u71 Z1174 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5683,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2943 57),Z6777,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u90 90),(R Z4275 u90 90),(R (R (R u74 Z492 74) u76 76) u90 90),(R (R (R u74 Z492 74) u76 76) u90 90)⟩,⟨Z1461,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1461,Z1461⟩,⟨Z2262,Z5886,Z2262,Z2262⟩,⟨(R u126 Z3202 126),Z6987,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z787 80),Z4583,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1677 1),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2499 80),Z6244,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3500,(R Z7527 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z1044,(R Z4827 u76 76),Z1044,Z1044⟩,⟨Z1859,(R (R Z5487 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2723,(R Z6496 u28 28),Z2723,Z2723⟩,⟨Z3691,(R Z7762 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7848,(R u1 Z16 1)⟩,⟨Z1082,(R (R (R Z4882 u63 63) u76 76) u127 127),Z1082,Z1082⟩,⟨Z1911,Z5524,Z1911,Z1911⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6563 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z270,Z4091,Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5113 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5736,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u121 Z2964 121),(R Z6829 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z628,Z4352,Z628,Z628⟩,⟨(R Z1547 u90 90),Z5224,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2320 u46 46),Z6000,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),(R Z4687 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1740,Z1740⟩,⟨Z2586,Z6358,Z2586,Z2586⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,(R (R Z4965 u63 63) u127 127),Z1115,Z1115⟩,⟨(R Z1950 u46 46),Z5582,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2828 56),Z6660,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4184 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5140 u84 84),Z1358,Z1358⟩,⟨(R Z2157 u46 46),(R Z5774 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3071,Z6860,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4415,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z5263,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),Z6054,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R Z7360 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4766 u76 76) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2659 99),Z6408,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3609,(R Z7688 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5059 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1973,Z1973⟩,⟨(R u56 Z2891 56),Z6708,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4228,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1391,(R Z5173 u84 84),Z1391,Z1391⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6918,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4512 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R Z5298 u114 114),Z1641,Z1641⟩,⟨Z2459,Z6188,Z2459,Z2459⟩,⟨Z3447,Z7510,Z3447,Z3447⟩⟩,⟨⟨Z974,(R (R Z4792 u76 76) u90 90),Z974,Z974⟩,⟨(R u99 Z1845 99),Z5457,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2683 56),(R Z6456 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3663,(R Z7736 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,(R Z3976 u76 76),Z194,Z194⟩,⟨Z1193,(R (R Z5081 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u71 Z2018 71),(R (R Z5692 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6797,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4292 u90 90) u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1476,(R Z5196 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2271 107),Z5942,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3206 126),(R Z6995 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),Z4623,(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5336 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,Z7553,Z3509,Z3509⟩⟩,⟨⟨Z1051,(R Z4838 u76 76),Z1051,Z1051⟩,⟨Z1863,Z5492,Z1863,Z1863⟩,⟨Z2740,Z6514,Z2740,Z2740⟩,⟨Z3710,(R Z7768 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4890 u76 76) u114 114),Z1095,Z1095⟩,⟨Z1921,(R Z5536 u114 114),Z1921,Z1921⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6580,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z293,Z4107,Z293,Z293⟩,⟨(R u121 Z1276 121),(R Z5119 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z5741 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6837,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z635,Z4371,Z635,Z635⟩,⟨(R Z1577 u63 63),Z5233,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨Z3351,Z7308,Z3351,Z3351⟩⟩,⟨⟨Z859,Z4696,Z859,Z859⟩,⟨Z1753,(R Z5380 u90 90),Z1753,Z1753⟩,⟨Z2631,(R Z6364 u28 28),Z2631,Z2631⟩,⟨Z3568,Z7608,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,(R (R Z4990 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1954,(R (R Z5597 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2864,Z6672,Z2864,Z2864⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z4197,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R Z1363 u28 28),(R Z5146 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u74 Z2171 74),(R (R Z5785 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6870,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z681 80),(R Z4447 u114 114),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5270,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2425 u63 63),Z6068,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3388,Z7390,Z3388,Z3388⟩⟩,⟨⟨Z932,(R Z4772 u76 76),Z932,Z932⟩,⟨Z1829,Z5423,Z1829,Z1829⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3615,(R Z7693 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u71 Z1158 71),(R Z5065 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R (R Z5649 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R u56 Z2900 56) u64 64),Z6725,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4247,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5178 u84 84) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2254,(R Z5855 u114 114),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6927,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4539,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1646 80),Z5308,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2482,Z6200,Z2482,Z2482⟩,⟨Z3454,Z7516,Z3454,Z3454⟩⟩,⟨⟨Z982,(R Z4803 u76 76),Z982,Z982⟩,⟨(R u99 Z1849 99),(R (R Z5463 u63 63) u127 127),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2700,Z6476,Z2700,Z2700⟩,⟨Z3671,(R Z7743 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4020 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,(R Z5088 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2023 71),(R (R Z5701 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6805,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1490,(R (R Z5202 u90 90) u114 114),Z1490,Z1490⟩,⟨Z2279,Z5968,Z2279,Z2279⟩,⟨(R u126 Z3210 126),Z7176,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z4643,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5348 u90 90),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2544 121),Z6264,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,Z7563,Z3519,Z3519⟩⟩,⟨⟨Z1058,(R Z4845 u76 76),Z1058,Z1058⟩,⟨Z1876,(R Z5497 u114 114),Z1876,Z1876⟩,⟨Z2751,Z6526,Z2751,Z2751⟩,⟨Z3725,Z7806,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z4900 u63 63) u76 76) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1925,Z5562,Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z6594,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4124 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1282 u90 90),(R Z5127 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z6843 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,Z4391,Z647,Z647⟩,⟨Z1581,(R Z5241 u114 114),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6026,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,(R Z7333 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z879,(R (R Z4719 u63 63) u127 127),Z879,Z879⟩,⟨(R Z1761 u114 114),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2643,Z6382,Z2643,Z2643⟩,⟨Z3574,Z7629,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5020 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1962,(R (R Z5607 u63 63) u127 127),Z1962,Z1962⟩,⟨(R (R Z2875 u120 120) u127 127),Z6682,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4208,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1373,Z1373⟩,⟨Z2183,(R (R (R Z5827 u63 63) u114 114) u127 127),Z2183,Z2183⟩,⟨Z3117,Z6876,Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u74 Z690 74) 80),Z4472,(R u80 (R u74 Z690 74) 80),(R u80 (R u74 Z690 74) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5276 u63 63) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6083,Z2429,Z2429⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z943,(R (R Z4778 u76 76) u114 114),Z943,Z943⟩,⟨Z1833,Z5431,Z1833,Z1833⟩,⟨(R u56 Z2673 56),Z6440,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3619,Z7700,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨(R u71 Z1167 71),(R Z5069 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5661,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6759,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4260 u90 90),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5183 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2258,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2258,Z2258⟩,⟨(R u126 Z3197 126),(R Z6972 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4567 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1652 80),(R Z5317 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2489 80),Z6226,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3489,Z7520,Z3489,Z3489⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z4820 u76 76) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u99 Z1853 99),(R (R Z5472 u63 63) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6488,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3677,(R Z7754 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5097 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u56 Z2044 56),Z5710,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,Z4328,Z606,Z606⟩,⟨Z1498,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1498,Z1498⟩,⟨(R Z2294 u76 76),Z5980,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7213,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4651 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,(R Z5356 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z6280,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3525,Z7584,Z3525,Z3525⟩⟩,⟨⟨Z1070,(R (R Z4853 u76 76) u114 114),Z1070,Z1070⟩,⟨Z1893,(R (R Z5505 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2761,(R Z6536 u28 28),Z2761,Z2761⟩,⟨Z3737,Z7811,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3753,Z7844,(R u1 Z10 1)⟩,⟨Z1076,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨Z1900,Z5517,Z1900,Z1900⟩,⟨Z2770,(R Z6555 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z267,Z4079,Z267,Z267⟩,⟨(R u57 Z1239 57),(R Z5107 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R (R Z5731 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z6821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4343,Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z5216 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2316 u46 46),(R Z5992 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3322,Z7243,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z845 65),(R Z4676 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R (R Z5367 u90 90) u114 114),Z1734,Z1734⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3789,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1109,Z4935,Z1109,Z1109⟩,⟨(R Z1946 u46 46),(R Z5575 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6614,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4172 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1352,(R Z5136 u84 84),Z1352,Z1352⟩,⟨(R u121 Z2126 121),(R Z5768 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6857,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R Z674 u10 10) u16 16) u46 46),Z4404,(R (R (R Z674 u10 10) u16 16) u46 46),(R (R (R Z674 u10 10) u16 16) u46 46)⟩,⟨Z1591,(R (R Z5257 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u126 Z2390 126),Z6047,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R Z7356 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5406 u90 90) u114 114),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2651 99),Z6400,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3594,(R Z7650 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3854,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1139 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z5634,Z1969,Z1969⟩,⟨(R u56 Z2884 56),Z6694,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4223,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1388,(R Z5170 u84 84),Z1388,Z1388⟩,⟨(R u107 (R u99 Z2224 99) 107),(R (R Z5837 u63 63) u127 127),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3123,Z6909,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z716 7),Z4496,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1638 80),Z5294,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2440 107),Z6172,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,Z7503,Z3443,Z3443⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4788 u76 76) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1838,Z5450,Z1838,Z1838⟩,⟨Z2680,Z6450,Z2680,Z2680⟩,⟨Z3653,Z7728,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3879,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),Z5685,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),Z6793,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z493,(R Z4283 u90 90),Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5193 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2267 u43 43),(R Z5915 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3203 126),Z6990,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4585 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1678 1),(R Z5332 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2500 80),Z6245,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3501,(R Z7529 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z1046,(R (R Z4832 u76 76) u114 114),Z1046,Z1046⟩,⟨Z1860,(R Z5488 u114 114),Z1860,Z1860⟩,⟨Z2731,Z6500,Z2731,Z2731⟩,⟨Z3696,(R Z7764 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z7851,(R u1 Z17 1)⟩,⟨Z1083,(R Z4884 u76 76),Z1083,Z1083⟩,⟨Z1914,Z5530,Z1914,Z1914⟩,⟨(R u62 Z2777 62),(R Z6564 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,Z4095,Z290,Z290⟩,⟨(R u57 Z1253 57),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5737 u63 63) u127 127),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6831,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z629,Z4356,Z629,Z629⟩,⟨Z1553,Z5227,Z1553,Z1553⟩,⟨Z2334,Z6008,Z2334,Z2334⟩,⟨Z3333,Z7267,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z853 65),(R Z4688 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5375 u90 90),Z1743,Z1743⟩,⟨Z2613,Z6359,Z2613,Z2613⟩,⟨Z3563,(R Z7595 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z4971,Z1116,Z1116⟩,⟨Z1951,(R (R Z5583 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u56 Z2829 56),Z6664,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1359,(R Z5141 u84 84),Z1359,Z1359⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z5777 u114 114),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R Z3092 u64 64),Z6861,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z4416,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1604 u127 127),Z5264,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨Z3384,Z7372,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2661,(R Z6410 u28 28),Z2661,Z2661⟩,⟨Z3610,(R Z7689 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5060 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨(R u56 Z2894 56),Z6710,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4231 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5174 u84 84),Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R (R Z5849 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6920,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4523,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),(R Z5299 u114 114),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6192,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3449,(R Z7512 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z976,(R (R (R Z4793 u76 76) u90 90) u114 114),Z976,Z976⟩,⟨(R u99 Z1846 99),(R Z5458 u114 114),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u56 Z2684 56),Z6460,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3665,(R Z7737 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3984 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1194,Z1194⟩,⟨(R u71 Z2019 71),(R Z5696 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),Z6801,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4307 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1484,(R Z5198 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2273 107),Z5947,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3207 126),(R Z6996 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R Z4627 u114 114),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5338 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z6255 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,Z7557,Z3512,Z3512⟩⟩,⟨⟨Z1053,(R Z4839 u76 76),Z1053,Z1053⟩,⟨Z1864,(R (R Z5493 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2741,Z6516,Z2741,Z2741⟩,⟨Z3712,Z7796,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R (R Z4892 u76 76) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1922,Z5540,Z1922,Z1922⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6584,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4115,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1277 121),(R (R Z5121 u84 84) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z641,Z4376,Z641,Z641⟩,⟨(R Z1578 u63 63),(R (R Z5234 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2345,Z6020,Z2345,Z2345⟩,⟨Z3352,Z7309,Z3352,Z3352⟩⟩,⟨⟨Z864,Z4704,Z864,Z864⟩,⟨Z1756,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1756,Z1756⟩,⟨Z2635,Z6368,Z2635,Z2635⟩,⟨Z3569,Z7623,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,Z5000,Z1125,Z1125⟩,⟨Z1956,Z5601,Z1956,Z1956⟩,⟨(R (R Z2872 u120 120) u127 127),Z6675,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4199,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1369,Z1369⟩,⟨(R u74 Z2175 74),(R (R Z5788 u63 63) u127 127),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3106,Z6872,Z3106,Z3106⟩⟩,⟨⟨(R u80 Z682 80),Z4455,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5271 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6071,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3422,Z7391,Z3422,Z3422⟩⟩,⟨⟨Z938,(R Z4774 u76 76),Z938,Z938⟩,⟨Z1830,(R Z5425 u114 114),Z1830,Z1830⟩,⟨Z2670,Z6430,Z2670,Z2670⟩,⟨Z3616,(R Z7694 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R u71 Z1161 71),(R Z5066 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6726,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u74 Z473 74),Z4248,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5179 u84 84) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2255,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2255,Z2255⟩,⟨(R u62 Z3181 62),Z6954,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4551 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5309 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2484 80),Z6212,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3455,Z7517,Z3455,Z3455⟩⟩,⟨⟨Z983,(R (R Z4807 u76 76) u114 114),Z983,Z983⟩,⟨(R u99 Z1850 99),Z5468,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6480,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3672,(R Z7744 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4028 u76 76) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1200 56),(R Z5091 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z555,Z4313,Z555,Z555⟩,⟨Z1495,(R Z5203 u90 90),Z1495,Z1495⟩,⟨Z2280,Z5974,Z2280,Z2280⟩,⟨(R u126 Z3302 126),(R Z7178 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z811,(R (R Z4645 u63 63) u127 127),Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6271,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z1060,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1060,Z1060⟩,⟨Z1879,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1879,Z1879⟩,⟨Z2752,Z6528,Z2752,Z2752⟩,⟨Z3732,Z7808,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1103,Z1103⟩,⟨Z1928,(R (R Z5565 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2792 62),Z6596,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,(R (R Z4128 u84 84) u90 90),Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5128 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2119 121),Z5748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z6844 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,Z4392,Z649,Z649⟩,⟨Z1582,Z5245,Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6028,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z7338,Z3359,Z3359⟩⟩,⟨⟨Z882,(R (R Z4731 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1762 u114 114),(R (R Z5397 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u99 Z2645 99),Z6384,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3577,(R Z7633 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3830,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨Z1963,(R (R Z5616 u63 63) u127 127),Z1963,Z1963⟩,⟨(R (R Z2876 u120 120) u127 127),Z6683,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4211,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z5165 u84 84),Z1375,Z1375⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5830,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3118,Z6877,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),Z4475,(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨Z1633,Z5288,Z1633,Z1633⟩,⟨Z2431,Z6084,Z2431,Z2431⟩,⟨Z3428,Z7492,Z3428,Z3428⟩⟩,⟨⟨Z954,(R Z4780 u76 76),Z954,Z954⟩,⟨Z1834,Z5432,Z1834,Z1834⟩,⟨Z2675,Z6442,Z2675,Z2675⟩,⟨Z3620,Z7707,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨(R u71 Z1169 71),(R Z5071 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6769 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u90 90),(R Z4264 u90 90),(R (R (R u74 Z489 74) u76 76) u90 90),(R (R (R u74 Z489 74) u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5185 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R (R Z5865 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4568 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5319 u90 90),Z1654,Z1654⟩,⟨(R u80 Z2490 80),Z6228,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3491,Z7521,Z3491,Z3491⟩⟩,⟨⟨(R Z996 u28 28),(R Z4822 u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u99 Z1854 99),Z5483,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6492,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3679,(R Z7757 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z247,(R Z4059 u90 90),Z247,Z247⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5098 u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2047 56),(R Z5711 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2957 121),Z6814,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4331,Z609,Z609⟩,⟨Z1499,Z5208,Z1499,Z1499⟩,⟨Z2295,Z5984,Z2295,Z2295⟩,⟨Z3318,(R Z7217 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z825 1),Z4659,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,(R Z5359 u90 90),Z1723,Z1723⟩,⟨(R Z2556 u114 114),Z6284,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3527,Z7586,Z3527,Z3527⟩⟩,⟨⟨Z1072,(R Z4854 u76 76),Z1072,Z1072⟩,⟨Z1894,(R (R Z5508 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2764,(R Z6548 u28 28),Z2764,Z2764⟩,⟨Z3738,Z7813,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33357 ok33357)
