import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s43032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 774702701744554008) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 981894675969933376) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 7453376393276635529224) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 79791760605869319544422404) (lf 83571943604235) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234467) (lf 9150638986443679940632) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 9150593986731289870426) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 891800697082265620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026940553) (lf 1053936877918584839) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 954857684640104492) (lf 3691421747) (lf 3691421747)) (node (lf 14161600663) (lf 1103503964429336596) (lf 14161600663) (lf 14161600663)) (node (lf 2007261) (lf 122058140024926) (lf 2007261) (lf 2007261))) (node (node (lf 1261056275853246472) (lf 1035937874518523976) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015575691422) (lf 136347495432244) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195727) (lf 828743704423596040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 108863999901766) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 8412490000317058220056) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 1026943867054456896) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 981868290710913048) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292772) (lf 125351036878888) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 1103463281693196296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13651122103079349665842) (lf 891813891221798932) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403111059) (lf 125351036878859) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 954857684640202796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 16442982488) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 114359947558992) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635262088) (lf 1026937272601968724) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235342531) (lf 1035947767908483124) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 6125012661583527231496) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 8191246185913173721150) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 8412535036313332006936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246211) (lf 8412697192288196706376) (lf 15772246211) (lf 15772246211)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 109960491499560) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 125351036977192) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 134699302060040) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 738678310154043418) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 981884783653765174) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 8486457131592242069548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 134701315325990) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326221) (lf 891802893152731172) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 1053962166686400523) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1008906378532094006) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 8781388844198808289288) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 999907975236354118) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 9150485864056349065240) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960239353996) (lf 8486484175180238897236) (lf 120960239353996) (lf 120960239353996)) (node (lf 7315742821) (lf 792710507210866700) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 94561490010123) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 134699570495500) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023607) (lf 90170691616804) (lf 2023607) (lf 2023607))) (node (node (lf 87421443301523) (lf 125353386082368) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819259547) (lf 9150638997438796218412) (lf 12819259547) (lf 12819259547)) (node (lf 761947) (lf 134703328591940) (lf 761947) (lf 761947)) (node (lf 3490073) (lf 1071957877524906022) (lf 3490073) (lf 3490073))) (node (node (lf 123705863954585) (lf 1117015862219309152) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106405347334) (lf 9150539923744552026166) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280644) (lf 792708308187611144) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 981868287690604568) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 1053952271081603136) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 891787499989942280) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 110511187435657) (lf 126452897726475) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 954857684640038952) (lf 15772016811) (lf 15772016811)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 17248690353) (lf 999887088139354132) (lf 17248690353) (lf 17248690353))) (node (node (lf 7674638256168252833928) (lf 4295393291) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 16577519767) (lf 134702523662358) (lf 16577519767) (lf 16577519767)) (node (lf 7449862207) (lf 999903581619077182) (lf 7449862207) (lf 7449862207))) (node (node (lf 88520954929289) (lf 1053952273296474184) (lf 88520954929289) (lf 88520954929289)) (node (lf 21475369008) (lf 1026930672914726964) (lf 21475369008) (lf 21475369008)) (node (lf 14967070879) (lf 8191020976244990836744) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 111063023157322) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 900803493190074392) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 1035953265466703936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500754985) (lf 7010429357724455305228) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652990688889487364) (lf 1053925885017407512) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 900819985864507432) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 747672312786239496) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 891794095985967124) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 126453166161972) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1053936877918748716) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 1103475378200330276) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 130852622024808) (lf 3449251) (lf 3449251))) (node (node (lf 120407194820755) (lf 1053958868151468043) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613893) (lf 1035951066443415604) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 747685508200841224) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 8191246189211708604484) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 954846689523925016) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027415749) (lf 8412724213885960978504) (lf 14027415749) (lf 14027415749)) (node (lf 13355938164705535279146) (lf 765699906978791436) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187979) (lf 119852807553035) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 954873077803057192) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 134700912967692) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023543) (lf 909815095994433562) (lf 2023543) (lf 2023543))) (node (node (lf 116558434312338) (lf 1035927979182309430) (lf 116558434312338) (lf 116558434312338)) (node (lf 12416630936) (lf 8412697176895033917484) (lf 12416630936) (lf 12416630936)) (node (lf 122610245066955) (lf 134701986414640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1117012563684425818) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 122052770775128) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 8486457120597125791768) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465227) (lf 8486511196778003169364) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 101164465848332) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 900814492802809900) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1035951066443415592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 134700913033236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 792724804620124198) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671562903) (lf 126453166161984) (lf 10671562903) (lf 10671562903)) (node (lf 104466222563482) (lf 981884780365135924) (lf 104466222563482) (lf 104466222563482)) (node (lf 15101305051) (lf 1103512763877933126) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 1071947978162110502) (lf 3277083) (lf 3277083))) (node (node (lf 123156108132504) (lf 1053967664244621323) (lf 123156108132504) (lf 123156108132504)) (node (lf 127007486189767) (lf 8634058111277509328950) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304034852) (lf 936849886690279432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 1053925882802274328) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1026937269984591936) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 999873890375893000) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803497552822404) (lf 83566373568519) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131685) (lf 1053936877918584872) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 9150612004428334268512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753461969072) (lf 7231862348601457147924) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1812127763) (lf 116553870114827) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 7822239236948668891180) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254024700054) (lf 134702523695130) (lf 135254024700054) (lf 135254024700054)) (node (lf 210014103650366) (lf 107762877661252) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715631349909) (lf 981901273039798279) (lf 101715631349909) (lf 101715631349909)) (node (lf 5570601027) (lf 981901273039798324) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 6272568599774962565128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 122058139484248) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 1026904284635496472) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1117021358502264896) (lf 1663051) (lf 1663051)) (node (lf 57731139051561) (lf 7674512144379207122956) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11610988677) (lf 9060122664) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 1026920777309929512) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 1103486371437723656) (lf 14027399313) (lf 14027399313)) (node (lf 1859795) (lf 101165808402454) (lf 1859795) (lf 1859795))) (node (node (lf 3556941843) (lf 136348502523956) (lf 3556941843) (lf 3556941843)) (node (lf 105015642841255) (lf 8265042159511796252716) (lf 105015642841255) (lf 105015642841255)) (node (lf 103972048137830297449857048) (lf 1103496268921569316) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211529) (lf 8781397866791225835556) (lf 3211529) (lf 3211529))) (node (node (lf 1812111373) (lf 1117009263874179083) (lf 1812111373) (lf 1812111373)) (node (lf 11953868501719538221060) (lf 1053967664244621364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9445746397716005126304) (lf 87970057748488) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359031) (lf 936856481612562500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1053925882802470936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 8486529204579442917448) (lf 13624713357) (lf 13624713357)) (node (lf 131407411962027) (lf 87970326183948) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 125353654517800) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1053952271081603112) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 134702523580428) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 7453250302382673575962) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 1237015) (lf 1237015)) (node (lf 136351858475160) (lf 8412724198492798189612) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867210) (lf 134704134553680) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1035951068658057312) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 8486403093894271664182) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 8781397851398063046664) (lf 15772442787) (lf 15772442787)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8412697165899917639704) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8634103163766457532500) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 7453178241490100633620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 981879282806915079) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 1053967664244621352) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 1103478675661520916) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437688) (lf 91270203375654) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6715326495144419672198) (lf 954873081225707592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548461) (lf 1116992771199516724) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 16442523736) (lf 1843421) (lf 1843421)) (node (lf 3440925) (lf 882798992432857130) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 1053968765702455398) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 8634085132875273601078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099004218327990436) (lf 1071957875511640072) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 7379472332187444281368) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 1008926169741606976) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071983720075411622) (lf 5534689831825006821388) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221195) (lf 900803497418096664) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 109955995041832) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 9150621013826612281444) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974899) (lf 8191093040436098662420) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 123154362794036) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461588500) (lf 8486322023603420708908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 134701181567012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 108862389289030) (lf 3162371) (lf 3162371))) (node (node (lf 720660063086346376) (lf 1008922874092453972) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 1053958868151468084) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7674521149379438624776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 130854232637544) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3359083) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 7379517368183718068248) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198019) (lf 8486457146985404858440) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757233557544) (lf 8781316788803793485836) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 253969) (lf 4295294987) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 109955995140136) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206729) (lf 1103492968507588616) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 828753600967917590) (lf 2007157) (lf 2007157))) (node (node (lf 3556941829) (lf 900819990092513334) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322663) (lf 9150485875051465343020) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 792723701350400036) (lf 3326217) (lf 3326217))) (node (node (lf 1279072873453092876) (lf 1026940568519524363) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13490495683) (lf 1117021358502264884) (lf 13490495683) (lf 13490495683)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 1071964470836527172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771213) (lf 9150620998433449492552) (lf 14832771213) (lf 14832771213)) (node (lf 130857656139946) (lf 828753600296828940) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302663) (lf 128652189450280) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1103492968776024076) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 101166076919844) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 116557561364544) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685041835) (lf 8486529189186280128556) (lf 12685041835) (lf 12685041835)) (node (lf 999919527894007962) (lf 134702925938750) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 936849888703545382) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1053965465221333003) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 59930430971973) (lf 7453250292487068925960) (lf 59930430971973) (lf 59930430971973)) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616842) (lf 9150593950447406153752) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 792721505279934484) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1117021358502264872) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1103490770289606676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914994790492) (lf 96767761514544) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 48929945346057) (lf 1026930672914726919) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592287) (lf 123151745286196) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 828739306377019400) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 96764003287088) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 1117019159478976523) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 9150611981338590085174) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 7305793433487435923464) (lf 61029942616103) (lf 61029942616103)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 83566373699608) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1008916274136809536) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 7674737322161552801800) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 79791760605869320014209030) (lf 109960223064075) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 819749693805658152) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 8486529214475047567450) (lf 16040730831) (lf 16040730831)) (node (lf 17248936145) (lf 909815095591780372) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879587985) (lf 1053936877918584843) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 981879282806980652) (lf 3557187619) (lf 3557187619)) (node (lf 16577716423) (lf 134700107366420) (lf 16577716423) (lf 16577716423)) (node (lf 2007229) (lf 12349341800) (lf 2007229) (lf 2007229))) (node (node (lf 88520954929301) (lf 1035937872303685643) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 954873077803057204) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 7305577260705321746440) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 9150359763266782461976) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455598217) (lf 1035951066443415616) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 1400971) (lf 1400971)) (node (lf 11068532857727317475340) (lf 126450682724392) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206735) (lf 1103464381204840456) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 101165002588180) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 125353654517812) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 981879282807078956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 134705073881182) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 10738270296) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1053962166686400564) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 6272586614173472079880) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 8781650082664010203198) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 8633895965198249279512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15772377291) (lf 8486484168583169130568) (lf 15772377291) (lf 15772377291)) (node (lf 58830516477995) (lf 7453178237092054122508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 116557292929064) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 126450682822696) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103512759717183496) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 765699907918315546) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 1008906381149601846) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 8634031084182186917932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350227) (lf 1103512761730449446) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162383) (lf 999889283538681892) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1053962168901124186) (lf 6375596059) (lf 6375596059)) (node (lf 14295834821) (lf 1026920777310011446) (lf 14295834821) (lf 14295834821)) (node (lf 15772459235) (lf 6272640657369000624136) (lf 15772459235) (lf 15772459235)) (node (lf 3506497) (lf 108858631192646) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 8043735262827291246616) (lf 26940786647049) (lf 26940786647049)) (node (lf 120959836651660) (lf 8634058127770183745620) (lf 120959836651660) (lf 120959836651660)) (node (lf 7315742765) (lf 891813890684928012) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 819749693805658123) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1026940568519524392) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076821) (lf 1103512759985618956) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 999889287967916068) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 125351036977163) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819194011) (lf 100059853537332) (lf 12819194011) (lf 12819194011)) (node (lf 6510321749) (lf 1103496271203270726) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 855775195645329446) (lf 3162395) (lf 3162395))) (node (node (lf 123705863905425) (lf 1035953265466703883) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106338197510) (lf 8265123229802647207990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 855785093397463048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1008889885857480728) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1117002666804314176) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 8781541966586139164680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 684626317392527492) (lf 128651921014795) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15771984035) (lf 1008900880973791272) (lf 15771984035) (lf 15771984035)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (node (lf 17181819088) (lf 87970863185940) (lf 17181819088) (lf 17181819088))) (node (node (lf 1204243) (lf 109955995041799) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1053936877918650412) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104774) (lf 1103489670912180246) (lf 135254830104774) (lf 135254830104774)) (node (lf 210014640652382) (lf 104464342908990) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 101715631349911) (lf 1117002666804314119) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 1035937872303685684) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 666607518621007880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 111063023288394) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 954846689523826712) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514207752328) (lf 1053967664244621376) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731273269289) (lf 7231790286609372577804) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95117487743109) (lf 1116976279532273688) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 1103475376321282056) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 891794097059708948) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 128651921014836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1116987273641459756) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210304249880) (lf 134702523777060) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))) (node (node (lf 14698143899) (lf 1053958870366240852) (lf 14698143899) (lf 14698143899)) (node (lf 55530236715075) (lf 1053965465221333044) (lf 55530236715075) (lf 55530236715075)) (node (lf 1153045214564942032) (lf 101165808287752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473717) (lf 891820485338775620) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 981868287690801176) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832771275) (lf 8486511190180933402696) (lf 14832771275) (lf 14832771275)) (node (lf 13355929156955920744490) (lf 101165808320524) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187975) (lf 119856096297000) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1008916274136809512) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 1103472078054785036) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 87971265708058) (lf 991351) (lf 991351))) (node (node (lf 954846693886673028) (lf 1053942375476805639) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644513974) (lf 8486484153190006341676) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 134702926594110) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1026943869403299936) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 8043681236124437119030) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 130849266532440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 8634031073187070640152) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5436465223) (lf 8634085149367948017748) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 891789699013197836) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 954857684640038919) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1053965465221333032) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 1103472078591655956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988130267224) (lf 101166211137574) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12282175639) (lf 128649974513675) (lf 12282175639) (lf 12282175639)) (node (lf 104466222497946) (lf 1008906378532012084) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853205) (lf 134703731245130) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 792726999885283370) (lf 3293467) (lf 3293467))) (node (node (lf 123156108132496) (lf 1053967666459263076) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503794375) (lf 9150566945342316298294) (lf 15503794375) (lf 15503794375)) (node (lf 125909316706469) (lf 101164197281800) (lf 125909316706469) (lf 125909316706469)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 1116976278524985368) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729259970569) (lf 1035944469373550656) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805189808295) (lf 74773770731528) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900803498022609030) (lf 83571943833624) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8634112177562782056544) (lf 1712209) (lf 1712209)) (node (lf 17181573296) (lf 7305649324896429572116) (lf 17181573296) (lf 17181573296))) (node (node (lf 3422740499) (lf 116557561364532) (lf 3422740499) (lf 3422740499)) (node (lf 1387172460461703204) (lf 8043600165833586163756) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254830006422) (lf 1103489671180615706) (lf 135254830006422) (lf 135254830006422)) (node (lf 2105593) (lf 999906880153960516) (lf 2105593) (lf 2105593))) (node (node (lf 101715094446217) (lf 981901273039798283) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517712) (lf 828744803935240200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 12348883032) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1035911484024455192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 8043735289215570313288) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 666609716570521612) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774698310208405636) (lf 3489988619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511117) (lf 1035927976698888232) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843409) (lf 1103489669972656136) (lf 1843409) (lf 1843409)) (node (lf 1859763) (lf 891800697216483350) (lf 1859763) (lf 1859763))) (node (node (lf 3556974613) (lf 136348770959412) (lf 3556974613) (lf 3556974613)) (node (lf 105015642841239) (lf 8412616112101741101100) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 134701180977188) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))) (node (node (lf 156132396138508) (lf 1117009265149542484) (lf 156132396138508) (lf 156132396138508)) (node (lf 11953940559313576148996) (lf 1117018059967332404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564843680) (lf 999887087334047752) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424567) (lf 999906875724726340) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 1116976278525181976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832722061) (lf 8634103157169387765832) (lf 14832722061) (lf 14832722061)) (node (lf 131407411765419) (lf 999887087602483212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 126452897726504) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 1117002666804314152) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1103486371706159116) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 8191120065332397817882) (lf 974903) (lf 974903))) (node (node (lf 30238247673875) (lf 109960223064128) (lf 30238247673875) (lf 30238247673875)) (node (lf 16644513944) (lf 8486511174787770613804) (lf 16644513944) (lf 16644513944)) (node (lf 999920078253867162) (lf 16443179096) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1035951066443415563) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 8633977046484216512566) (lf 15369543813) (lf 15369543813)) (node (lf 8634112179769926238370) (lf 6494019600652427411464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 9150566928849641881624) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 9150611997831264501844) (lf 6375989323) (lf 6375989323)) (node (lf 16040943847) (lf 738678309751390228) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 981879282806915083) (lf 5436219409) (lf 5436219409)) (node (lf 35737416572945) (lf 1117018059967332392) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653364932) (lf 134702523645972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200461496) (lf 891806195445710890) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1253401) (lf 954873077803057163) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 109955995140148) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 134706147213416) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 101166881636400) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 1053968763756265483) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 134155788124324) (lf 7231979435594699227144) (lf 134155788124324) (lf 134155788124324)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 7822194189957278826520) (lf 29139809902597) (lf 29139809902597)) (node (lf 57730333745161) (lf 1026940568519524416) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108012517094375590) (lf 5682263784414951669772) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 352267) (lf 900803493189845003) (lf 352267) (lf 352267)) (node (lf 59926672416781) (lf 116553870114856) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502259728) (lf 9150639028225121796196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 828753600833699860) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 123151745187851) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8633895976193365557292) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 16443179168) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 999907979665588294) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635278484) (lf 1026937269984591879) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401323098192) (lf 675614716802023432) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522861) (lf 7305793463174249873470) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 7822239225953552613400) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 8634031099575349706824) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 109955994943495) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 116553870213160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085524113) (lf 1103496267042521096) (lf 123709085524113) (lf 123709085524113)) (node (lf 991349) (lf 101165136805910) (lf 991349) (lf 991349))) (node (node (lf 5704425477) (lf 900819985864507403) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 8043735273822407524396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 134702523793446) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178765) (lf 999900283352629284) (lf 3178765) (lf 3178765))) (node (node (lf 156136825323532) (lf 1026940571136852058) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907571876035) (lf 900819985864589366) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 828752500516749320) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 936857580050448454) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 8412616101106624823320) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672909) (lf 9150639012831959007304) (lf 14832672909) (lf 14832672909)) (node (lf 130857655943338) (lf 828755799320117260) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433735) (lf 136348770959400) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1035944469373550632) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1103496267310956556) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 855774099891798052) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632912558071889926) (lf 119852807749643) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685041819) (lf 8634103141776224976940) (lf 12685041819) (lf 12685041819)) (node (lf 1810525) (lf 1103490773510832196) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 101166210547750) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1053965467436007520) (lf 14966579351) (lf 14966579351)) (node (lf 12027628456416746422278) (lf 8412670160794827784246) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930430971941) (lf 8191120055436793167880) (lf 59930430971941) (lf 59930430971941)) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 8486529178191163850776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 8412724223781565628506) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 101165808386068) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1026915282369413164) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 819749693805723692) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653250196) (lf 1103492969312894996) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105589) (lf 107764488863812) (lf 2105589) (lf 2105589))) (node (node (lf 48929945329673) (lf 1026930675263766600) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417495893667069982) (lf 125351036977204) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338079) (lf 7305541231908302716936) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407))) (node (node (lf 6644097059) (lf 1117019160754192486) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 7674728314962298044424) (lf 57731273252903) (lf 57731273252903)) (lf 3227993))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 900803493189976088) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1026930672914726976) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 891787498916200456) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84122371432581) (lf 123154362793995) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 94562295316520) (lf 15772000427) (lf 15772000427)) (node (lf 13893198023) (lf 8634103167064992415834) (lf 13893198023) (lf 13893198023)) (node (lf 17248936113) (lf 936836693356052500) (lf 17248936113) (lf 17248936113))) (node (node (lf 14027071633) (lf 1053936880133685292) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 1008900880973856812) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 1103512760522489876) (lf 14966907031) (lf 14966907031)) (node (lf 1810621) (lf 130854233047150) (lf 1810621) (lf 1810621))) (node (node (lf 84122774184073) (lf 1035937874786959432) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369022) (lf 981894675969933364) (lf 21475369022) (lf 21475369022)) (node (lf 15101321375) (lf 7674512142180183867400) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 108864000032838) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 819738698689445912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362699792580) (lf 1053965465221333056) (lf 114362699792580) (lf 114362699792580)) (node (lf 57731273498665) (lf 6493920523659648335884) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786243596) (lf 128649974415400) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712335) (lf 134700912934920) (lf 1712335) (lf 1712335)) (node (lf 2007267) (lf 101165002719252) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 126452897726516) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1008900880973955116) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 16442982504) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 122056528953438) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1035944471856726100) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 1117012562409111604) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 7305604282303086018568) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 9150404799263056248856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 8634058121173113978952) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164705535475786) (lf 7674539165976971395084) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647215) (lf 116553870016523) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 128649974513704) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1103463281961631756) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 101165808435226) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 1026920777309929483) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 134701583630378) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 1071946878650351652) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1117012562409111559) (lf 4228112407) (lf 4228112407)) (node (lf 15369576645) (lf 1053942375476887606) (lf 15369576645) (lf 15369576645)) (node (lf 15369789635) (lf 6494001586253917896712) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 111057654448202) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 120960239304844) (lf 9150566961834990714964) (lf 120960239304844) (lf 120960239304844)) (node (lf 7315693613) (lf 936849886958714892) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 94562295316491) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1117012562409111592) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1103464382010146836) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 90170691747876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 125353654517824) (lf 10268893331) (lf 10268893331)) (node (lf 12013887643) (lf 900819985864507444) (lf 12013887643) (lf 12013887643)) (node (lf 794717) (lf 134703462678598) (lf 794717) (lf 794717)) (node (lf 3195163) (lf 891803992664358950) (lf 3195163) (lf 3195163))) (node (node (lf 88521290481808) (lf 1035953267949748324) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512067) (lf 8412697182392592056374) (lf 13490512067) (lf 13490512067)) (node (lf 107598678058756990325784612) (lf 891813890416492552) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1026904284635398168) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 981901273039798336) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 936823495189987336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7379382255801213173892) (lf 83571943735320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 1026915279751708712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 8486529217773582450784) (lf 16040714439) (lf 16040714439)) (node (lf 17181819056) (lf 1071944682177413140) (lf 17181819056) (lf 17181819056))) (node (node (lf 1543675923) (lf 109960223064116) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 1116987273641361452) (lf 1466531) (lf 1466531)) (node (lf 122059885166742) (lf 134700241453078) (lf 122059885166742) (lf 122059885166742)) (node (lf 210014640652350) (lf 891820489096872004) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 101715094462601) (lf 1117002667811340360) (lf 101715094462601) (lf 101715094462601)) (node (lf 4765294659) (lf 1053952271081603124) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 114361558040656) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3539301) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 981868287690702872) (lf 125355869642914) (lf 125355869642914)) (node (lf 114362699792520) (lf 1117018059967332416) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500738633) (lf 7305577262904345001996) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731940485) (lf 1116976279800709144) (lf 9731940485) (lf 9731940485)) (node (lf 103915460059277) (lf 981884780365135912) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206729) (lf 1103478674856214536) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 8191264177221939052564) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 128649974415371) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 7822320301741961707564) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601361141784) (lf 1103489671851704356) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 1117009263874179079) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 1117015860944044084) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714698912) (lf 882793497022201864) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 909834883848290372) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 1008889885857677336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027415693) (lf 8634085142770878251080) (lf 14027415693) (lf 14027415693)) (node (lf 13355938164155175485482) (lf 891800696545394700) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302673) (lf 123154362794024) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1026930672914726952) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1103473177566429196) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 999887088542007322) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 1053942375476805643) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475160) (lf 8634058105779951190060) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 134703329247300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7305703377987562766374) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1026943867054456843) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 8265042165009354391606) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929608) (lf 9150539907251877609496) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 7449960527) (lf 720658413683654676) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 1117015860944044072) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 1103473178103300116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754200477940) (lf 891803996422455334) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159251) (lf 136348502523968) (lf 12282159251) (lf 12282159251)) (node (lf 103366039781530) (lf 1026920777309929524) (lf 103366039781530) (lf 103366039781530)) (node (lf 1810651) (lf 134704133767248) (lf 1810651) (lf 1810651)) (node (lf 3375389) (lf 101166478983210) (lf 3375389) (lf 3375389))) (node (node (lf 1008894837821472912) (lf 1117018060974129252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503777987) (lf 8412724203990356328502) (lf 15503777987) (lf 15503777987)) (node (lf 134155788370116) (lf 999900281473581064) (lf 134155788370116) (lf 134155788370116)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 774702702281457688) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333810761) (lf 1053958868151468096) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720846534) (lf 1071931485487562760) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1138699) (lf 83572212269080) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 100059182432296) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 9150621011627589025888) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 7674584206371291693076) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 119852807651339) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703188) (lf 8264961094718503436332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1108007568218308758) (lf 1103496268250480666) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018081) (lf 107762877792324) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349897) (lf 981901276328181844) (lf 101715631349897) (lf 101715631349897)) (node (lf 13356277955) (lf 1026937269984591924) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348696) (lf 7305586267904576503816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375405) (lf 130854232637528) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 1053925882802372632) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500754599946) (lf 8265096218100487585864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282128667113555558440) (lf 8191020978444014092300) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 139275) (lf 9328558120) (lf 139275) (lf 139275)) (node (lf 846773498580123812) (lf 1053942375476805672) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206673) (lf 891787500862357512) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 87970997272598) (lf 1728691) (lf 1728691))) (node (node (lf 5704458261) (lf 100059853537291) (lf 5704458261) (lf 5704458261)) (node (lf 100617327796375) (lf 8486403088396713525292) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189267) (lf 1103503965503078436) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260681) (lf 765702103586127908) (lf 3260681) (lf 3260681))) (node (node (lf 156136825372692) (lf 1008926169741606923) (lf 156136825372692) (lf 156136825372692)) (node (lf 97926681115941660810297348) (lf 1053968763756265524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214430625952) (lf 87970057879560) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244351) (lf 107759119564868) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7822320290746845429784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 9150611991234194735176) (lf 14832771269) (lf 14832771269)) (node (lf 129207851638955) (lf 6272631652368769122316) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 126450682626059) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 981901273039798312) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1103489670241091596) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 101165405372442) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 109955995140107) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819341483) (lf 8634085127377715462188) (lf 12819341483) (lf 12819341483)) (node (lf 999920078253801626) (lf 16443179112) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1035951068926492768) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 828755799051681800) (lf 1876069) (lf 1876069)) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 3359103) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994466657705893576714) (lf 8412724187497681911832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 8634112170965712289876) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 747685509006147604) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 1053968763756265512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364884) (lf 1103486372243030036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958557) (lf 891809493980594224) (lf 958557) (lf 958557))) (node (node (lf 13745439023113) (lf 981894679258415176) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 116553870213172) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 101166881767472) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 1053968765970890854) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 8486529194683838267446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 7305766411889671651336) (lf 1892455) (lf 1892455)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 8043555118842196099096) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614661) (lf 1053962166686400576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 720657313635139596) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 614411) (lf 954846692946640920) (lf 614411) (lf 614411)) (node (lf 59926403915789) (lf 119852807651368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513254010252492816) (lf 9150639029324633423974) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811059) (lf 7453250299084138692628) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 123154631229492) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 134703329050692) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 108862389420102) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 1026937272333533268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 1008926169741606964) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 8191029983444245594120) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 882809986475393086) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 8043600154838469885976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772278987) (lf 9150539933640156676168) (lf 15772278987) (lf 15772278987)) (node (lf 61030211084363) (lf 828747003226963980) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647185) (lf 109960223064104) (lf 647185) (lf 647185)) (node (lf 846773498580074636) (lf 119852807749672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399313) (lf 134699301928968) (lf 14027399313) (lf 14027399313)) (node (lf 958565) (lf 101165136936982) (lf 958565) (lf 958565))) (node (node (lf 5704687637) (lf 954863182198259719) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 8265096202707324796972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1103490771497566246) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195149) (lf 101166076461092) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1035947767908483083) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 954863182198341686) (lf 14295802051) (lf 14295802051)) (node (lf 6778806339) (lf 7305649318299359805448) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 8191291226307494019142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8486403077401597247512) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960239354052) (lf 8265123246295321624660) (lf 120960239354052) (lf 120960239354052)) (node (lf 129207784521898) (lf 8191120057635816423436) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695879) (lf 94561490010119) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1053958868151468072) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 134699570364428) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 882795697656070180) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856673923078) (lf 123154362794048) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12684976283) (lf 9150611975841031946284) (lf 12684976283) (lf 12684976283)) (node (lf 6510321755) (lf 1103496271069052996) (lf 6510321755) (lf 6510321755)) (node (lf 3408153) (lf 999900283486847014) (lf 3408153) (lf 3408153))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8486457137089800208438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 828759097586614280) (lf 57731139018789) (lf 57731139018789)) (lf 3162443))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 9150611964845915668504) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 8486511200076538052698) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 855771900063236116) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 1035922479140667403) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 94562295382060) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005383) (lf 1103496267847827476) (lf 14967005383) (lf 14967005383)) (node (lf 2105565) (lf 108864000491590) (lf 2105565) (lf 2105565))) (node (node (lf 1261056275853262868) (lf 1026930672914726923) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819292335) (lf 126450682822708) (lf 12819292335) (lf 12819292335)) (node (lf 12913153249393756454942) (lf 720657313366704136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 104465953521726) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 1117021358502264843) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 9150639002936354357302) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 882780299661443080) (lf 56631493189671) (lf 56631493189671)) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 954846689523728408) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 1035937872303685696) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 110511187370117) (lf 125353386082315) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452195) (lf 900814488306286632) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 16040730801) (lf 87970863054868) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 1499315) (lf 1026915279751774252) (lf 1499315) (lf 1499315)) (node (lf 16577716375) (lf 134700913049622) (lf 16577716375) (lf 16577716375)) (node (lf 140753864720572) (lf 891817190561988670) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 101715094462613) (lf 1053952273028038728) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028272) (lf 1008916274136809524) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 666607517547266056) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 1071965575314260038) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 83567179104280) (lf 125905692565667) (lf 125905692565667)) (node (lf 936859236700815496) (lf 1117015860944044096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755017) (lf 828743704692031500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 1035911484024225803) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 136347495333928) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1103472077786349576) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 8191237155624174780436) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 126450682724363) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1026915279751872556) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 1103473179177041956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 1071978767843180638) (lf 3326211) (lf 3326211))) (node (node (lf 10671579283) (lf 1053958870097805396) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 1026943867054456884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 738678308946083848) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 891820484265033796) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360931) (lf 900803493190172696) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 9150566955237920948296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164705535475754) (lf 738678309214519308) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 81605370723245044590002182) (lf 116557561364520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 136347495432232) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 1103464381473275916) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 891800697484918810) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 1026920779927552054) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 8265123224305089069100) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 134701986283568) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 1071946878650482724) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1117012562409111563) (lf 6375596055) (lf 6375596055)) (node (lf 13490495621) (lf 1116992771199598646) (lf 13490495621) (lf 13490495621)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 114356189331536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 8412670144302153367576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 8412724220483030745172) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933164) (lf 101164465717260) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1187857) (lf 900814488306286599) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1026943867054456872) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 1103466581033435156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583272) (lf 1071946882005975076) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100615985504407) (lf 126452897726528) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466222563498) (lf 954863182198259764) (lf 104466222563498) (lf 104466222563498)) (node (lf 761941) (lf 134703462809670) (lf 761941) (lf 761941)) (node (lf 3244315) (lf 91266445148198) (lf 3244315) (lf 3244315))) (node (node (lf 1008894837821472912) (lf 1053967666190827620) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893181639) (lf 8486484158687564480566) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076771388835266596) (lf 909828288926007304) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1035911484024356888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 1008922871206674496) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941351) (lf 936823496263729160) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900799099506311300) (lf 83572212170776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8634103170363527299168) (lf 16040845519) (lf 16040845519)) (node (lf 15973613744) (lf 828752501322055700) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812111379) (lf 116557292929076) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 7379517379178834346028) (lf 1466515) (lf 1466515)) (node (lf 135254830104726) (lf 134700241584150) (lf 135254830104726) (lf 135254830104726)) (node (lf 210014640521278) (lf 936856485370658884) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88520954912905) (lf 1117002668079775816) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 1117002666804314164) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 720658412878348296) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195179) (lf 114361558171728) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1008889885857579032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362699776136) (lf 1117019159478976576) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500738601) (lf 7453151215494289850380) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11611021453) (lf 94567328481320) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511141) (lf 1008906378532012072) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 134702523547656) (lf 1712329) (lf 1712329)) (node (lf 2023603) (lf 81370840498196) (lf 2023603) (lf 2023603))) (node (node (lf 1677893651) (lf 128652189450292) (lf 1677893651) (lf 1677893651)) (node (lf 135802102669479) (lf 8043681230626878980140) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987383320) (lf 1103490771363348516) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 747687705076613156) (lf 3178761) (lf 3178761))) (node (node (lf 981871590588432522) (lf 1117009264881107028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021381) (lf 1035953265466703924) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564941984) (lf 891800696276959240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522869) (lf 936856480538820676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1026904284635594776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722117) (lf 9150593976835685220424) (lf 14832722117) (lf 14832722117)) (node (lf 131407411962059) (lf 909815095054909452) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 125351036780555) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1035937872303685672) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1103475376589717516) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558434312324) (lf 1116992772206690358) (lf 116558434312324) (lf 116558434312324)) (node (lf 136351858475160) (lf 9150566939844758159404) (lf 136351858475160) (lf 136351858475160)) (node (lf 120410684874907) (lf 134703463465030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 792724800862027814) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 1026943869671735392) (lf 12819112095) (lf 12819112095)) (node (lf 15369674949) (lf 8412616117599299239990) (lf 15369674949) (lf 15369674949)) (node (lf 15772442819) (lf 747672311913824264) (lf 15772442819) (lf 15772442819)) (lf 3260741))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331913224) (lf 8265123213309972791320) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449747535) (lf 8486529211176512684116) (lf 7449747535) (lf 7449747535)) (node (lf 7449960495) (lf 828744804740546580) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 1035953265466703912) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 1103475377126588436) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 91270203244582) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282224791) (lf 136348770959424) (lf 12282224791) (lf 12282224791)) (node (lf 104465551409306) (lf 1053942375476805684) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305045) (lf 134704133898320) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 101166479114282) (lf 3391773) (lf 3391773))) (node (node (lf 123156108083344) (lf 1117018061242564708) (lf 123156108083344) (lf 123156108083344)) (node (lf 15503843527) (lf 8486511180285328752694) (lf 15503843527) (lf 15503843527)) (node (lf 134155788370084) (lf 101164197412872) (lf 134155788370084) (lf 134155788370084)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 774702703086764056) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 1117009263874179136) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 1071931485487693832) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 900803493189844999) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 4295393320) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 9150639026026098540640) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 738671708655091732) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 119856096297012) (lf 3422773267) (lf 3422773267)) (node (lf 11363716796102272647188) (lf 8412535047308448284716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 134700509888538) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105569) (lf 936857584882286662) (lf 2105569) (lf 2105569))) (node (node (lf 6789122479188201341064) (lf 1008922873824018516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624713411) (lf 1035944469373550644) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348688) (lf 7453160220494521352200) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391789) (lf 122058139566174) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1116976278525083672) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 8412670170690432434248) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196222757367775272) (lf 666609717644263436) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 139271) (lf 100059182333963) (lf 139271) (lf 139271)) (node (lf 792728653582860428) (lf 1116992771199516712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712273) (lf 1103490769484300296) (lf 1712273) (lf 1712273)) (node (lf 1108019663920054450) (lf 738672809240461334) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801155093) (lf 900819985864507399) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 8633977040986658373676) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189259) (lf 134701181108260) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293449) (lf 828759099465662500) (lf 3293449) (lf 3293449))) (node (node (lf 156136825372684) (lf 1008926172627337306) (lf 156136825372684) (lf 156136825372684)) (node (lf 11953940565910847266820) (lf 1117019159478976564) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 1071964470836396100) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 8043681219631762702360) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027366541) (lf 8634112164368642523208) (lf 14027366541) (lf 14027366541)) (node (lf 130857656139978) (lf 738667311682322444) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695883) (lf 126453166161960) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1103490769752735756) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 792723705108496420) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 116553870213131) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819341467) (lf 9150593961442522431532) (lf 12819341467) (lf 12819341467)) (node (lf 990912328639266970) (lf 134702925807678) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1053965467167572064) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 8043735279319965663286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520101) (lf 7305676339897124077576) (lf 59930162520101) (lf 59930162520101)) (lf 3260743))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 8486511163792654336024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 9150621005030519259220) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 765699907515662356) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 1026915279751708679) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 1117019159478976552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098995421161226388) (lf 1103489670777962516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 893021) (lf 96767761383472) (lf 893021) (lf 893021))) (node (node (lf 48929945346069) (lf 1008916276754251848) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592303) (lf 119852807749684) (lf 4362592303) (lf 4362592303)) (node (lf 6510338139) (lf 720652915320127496) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 891809490222497840) (lf 3178789) (lf 3178789))) (node (node (lf 2886000675) (lf 1117019159478976519) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 8634103147273783115830) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 855758701897170952) (lf 61029942616135) (lf 61029942616135)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 8264916047727113371672) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 1117012562409111616) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 954846693215076376) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 123151745187880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256791076880) (lf 1103458883646619656) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 679987) (lf 8191120062033862934548) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 125353386082356) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 900814488306450476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972287513) (lf 134704134357072) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 999913477223727184) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278472) (lf 1026937269984591883) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161600707) (lf 1026940568519524404) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 720660611901636616) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 891817185730150462) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 8265123239698251857992) (lf 14698504387) (lf 14698504387)) (node (lf 59930564976683) (lf 7231817308207136849932) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647179) (lf 109955994943499) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 123151745286184) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 1103503963624030216) (lf 15101206673) (lf 15101206673)) (node (lf 958549) (lf 82470352125974) (lf 958549) (lf 958549))) (node (node (lf 83418980840614172431630340) (lf 954863185889493046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 8412670155297269645356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 134701315194918) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244301) (lf 855774095059959844) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1035947770391609434) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 981884780365217846) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 738665112659066888) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 936857581124190278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 8633977029991542095896) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362766885004) (lf 8412697198885266473044) (lf 114362766885004) (lf 114362766885004)) (node (lf 1071985919098699946) (lf 765688909446594572) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 94567060111404) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1117009263874179112) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1103503963892465676) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 891802896910827556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 123151745286155) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819259563) (lf 9150620983040286703660) (lf 12819259563) (lf 12819259563)) (node (lf 6241869909) (lf 134703328460868) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 101166210678822) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843104918) (lf 1117015860944044043) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736542807803314182) (lf 8634031089679745056822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162274341) (lf 7305703361494888349704) (lf 59930162274341) (lf 59930162274341)) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 9150620972045170425880) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 8634085152666482901082) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 882793497827508244) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 1035922481624170540) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 900814488306352172) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 134700107235348) (lf 14967005335) (lf 14967005335)) (node (lf 2105533) (lf 12349341784) (lf 2105533) (lf 2105533))) (node (node (lf 1261056275853262856) (lf 1026930675532202056) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819292319) (lf 128649974513716) (lf 12819292319) (lf 12819292319)) (node (lf 15101321435) (lf 6124985639985762959368) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 107764488405060) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1117021359777448042) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 954873077803057216) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 882780300735184904) (lf 61029808136231) (lf 61029808136231)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p43032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d639987a0a187018c01f841300f91e0e03190f510261e0c11e800f000a430a87ac0630e6e1d6487a50eda1da090a8a2c28f05f9433e00a80c7219e1c723c9c8130f25450e16d86808f9b214c3e6514183fe0ae23edc7b90fb5437e86f80c6a27f015c155913d83fe08aa3a2c745018d44ee16d868aa27344ac1c4513783fa437289ac19106a544ce399873ea26304440ab50ad80de42b213ac09b04e9448635d9120a25f0bbc1c447418fd61ee43a0512d81f20ac417e50c7813e03e415890c6a25721643df4a35a25628d409a8b98a25704cc09e8a6aa2530b5c12651278dce449637c885710d621a23c4c8490f111ba635d84c30a42157c374472b8e561fd2856c2d72159448e8298594a2431b2c373480390d6200a88fc7550f214476334868c90b3216c42c474b8e96031a88dc4b90b691fc643587f0a23312cc34851178c423fa288ac0f721c121d643b88752125444e07e81890115444624180e4a21f123c2c5510d88ee42d2392c0f50e49442e0fe822aa163033406990b08f1f031c867878e8f1b218c3c6510981ea022a3bfc8530efd1cce4298732a207019c12e910282b301940ac50e980ca43a2883c39708c94416360831321221b9a3cfc78f0f3e0bd2818c04f2061440e01d807a8e7b219439e50b5a16a0bd27f5c6a10df23fac42551018e5a1c3a87fc6bb0e5a424a87ec77d21f321943c750eda1da1dfa873c06721f1437e3a188630e751dee075829705e91c9604f90de8e371dec3c1871b0e4a1cbc3ec90e68fab1d1c0634721818e1d0c3a3871b0e421cbc3ea90e7a1ce01fa87dc8530fa943e60fb823ea1ef0e4c1f150f580f6000c0ab50f38e7a1e7e432879ea1e30294877c47d01c943ae87580c68eab214c3aa50ed90a61d1a875c749205a055a874c0c70e8e1c843aa815e8f471c943d150e7800e0f72872c0570455438e3358b08a1c3027c858475190c61d4286fc04d0165433603290cca16701ec06390b30e5d4376171806f065209323b4c8430ed142fe85f877aa1b706fc0ab50d985c60d0286bc8630ef54356035808a8ecb21943b247d190c61f42869c0c70e8e1c843ea83daa1a3031c3b290cf90ca1d12866c1112197031c3a387210eaa0562864c09f01ea02ca863c0570165431608c81708eaf1d5c4218780a187055c03d90c18ea242fe431872e8e9f21943a750bd8842142a80fc0a5203d42ee3928782a17321e441dc86b107508d63c180c70e4a1d2a116c22d003a08d285bc1f7047942d6063879d2167218c3a150b180aa02ca857c06f05c642b60fe824c812301ac04850ab8d961c34854cfdb0dc9429e00f803304553ff60298ffca14b1b44386872d90ea1cb4433c8670df13f7e3658fdea14712b434550a18d8e0f0c2b984f2a13f1b1c377509d840e082435b46e989d21fd4374872b8e56217a84dc5650b2942660b58340a12f0ea423250958d9a189c37250938d961c3a848c8570f4f21ac3d3472990b21ca43df8382a11f0bac1c1507d8df2165c83e8868a11b1b44387508b8f860e12844cb5d0dc21bb636187130dd9421e8108034a10b0e143dd872d10ea420e369870ea1031eec3d8c8770f61164e2c9907f8fe241f643588188f531ea41c287290f7d41ee43a88770f4941e618a90238df2408c3d4507789261a2a83ac6bb0dd1213e42786a0a0e71dc43f9c85b0fe5200640088770ed941c60c087618e561d82837c877100141b6400887710a941ae08182fca0d31b0c37647b38e521ecc190506786d20dac186828ca0c3418435b50658ee2418e42d87a8a0c300bc01885d2a0bf0834170828ca0bb0b74146505b8ae60f3c22e44c78986131c82cc3b1002a1f244318718a0af15b4221845ca0ab164c829c85910b6206a2f6c6c50bd941463698375063d413e10081ff06d941361b4836d2097028c0ff82df0519412628284fd0255411e03580ff011541160528485073a111a821c18302320512820d0411c1a0ffc70246f38e2a1bca820d0351c1e100c701503f85ea1dec431879ca07b0dc41b6503b819a03442c550398db21bc281bc0d101c2079a81ac41507fa3822819c0710dba0fc2818c06b01fa063c046502f8fae40b64218756a057028c1b6502983a2162a813c0d701ba00d22f4c6bd0bd2409637c88272047216c43650218402080c35b450d8dba1434038848507e1407e2438446a03b1b64376501b81fa073480cc18903c9405e345869305b6405624780e4a02715c423050118d561ac4287500f8aee165a806c0fd039a06240f3500b81fa01ac0ca808a901b218c4064147830604640a350098ae21192803c0cb03df03640f541e983de03340f4500581be07aa801c06b01fe023a289c5130d5a14322d0c5a90b4e1c1a2cec5a10b3a1c1a800c50f0a1a1b747ffc47f00e210741ca83f09ffb01ac0808423011d3fee0e885a31ff312042c54ff780d611fc21083f09feb01ac080842301193fce37c838310d221ac3de4ff189fe066a7f7c53b1fdb1be44008feb90ee219a7f4c6bb0dce178c7f3c857104b21ac412479985421be43cc884910dd3f962b887069fc718447e64fe18aba14f2253c4a7097603927efc6e71fbb1c347edc8551fb321dc43a4fd7825206ba7eac6b10d5a186c30a82e504993f4e35d86330a461baa7e8c6bb0d9e1ba27e7c4cf09a200d27e6c20505ba0952372c6bb0dc9) (q (ReplayFast.packedGroup 6 0xb6417e521b8b4607b290cc417242f01f439c87eb0941407602d901ca2bf07348af521583b605c2909c0ff23c948462e185eca3cb013c8f2520f8aba1fb2906c2db05f946660369198a4171a2438352098b4607aa903c5730e0d48161c0830706d9480e16c81dd230940560ee9014a403132c85051ff871a0f6a8fec67501c946e60ec806d237147ee1cc83d6a3f30c6c12151f7858617e4338501585ce40528fac5c30cb947ce2b984f4a3e31cbc3a891cea3df0c4c3d387bd070547b60ac902d0e4547ae18d8380a3d31bfc349503f858617e481f823ea3cf08fc3c287db07bd47960c990d4a3c71e448f0c1bf02220d0a8efd149010547768108232a3b742fc85b515d81de105c8ae51d98e4e1e928ebc05121a940ae8158790a3ab05cc0f251d3871a0f728e8c28f016516862d081eaa39f06fc0888158a39b16e47f451cb89721a4a8e4c2e7238f123407251c5895e1a4a8e1c4212321470681285e68f3f0e541eb4277858207d43cf8276a33b1be43e28384a30f15c40f5439987360e6435b516b80f6458686090daa2bb11bc24e514b85ce0e028a4c72f0ea2056287bc7b10f4943b607e90df831e40e602790d4a06b1e04816815ea0571dfc85b501d8232061c0a2487781f602ca439c6e1068921c6370833c86871d540af433b86761abc1a1486f8222057a436c09721bd08d60338234898f019c87644c5898a131a435c09d22951c6e034871a8a1b1434287486981e245aa432c47321ed218e361903890b70284815485380e2461a427c46b22b9212e04b91609093105c81a407f80c601fa03dc06300f50206031808080fb018c03e408380c6020a2f2c6bd0bc9179e35e85e6847b019c11e40a9812e02a213bc09b04ed069604c81a487bf01a41ef43dd80d20f7221bc09d086d0f6e03483da87c701a41f143e180d20f82120c067048109160338244847f019c11f424380ce090a0afc06502bd056e032815a82bb01940ae415780ca055a21ac09d08690c5e3608316862b1b0418a43198d820c62276c6bf09d913ae35f84ea89d31afc27443138d820c4a13dc09b04f51b9e35d86e68dd71aec37544e78d7e139a13cc09b04f1178635e85e08bc71af42f148478d864072045c06d011521160c5919c907f216c427475f90b61d7a413c85b104d20ce435884a8f2f21ac3cb476f90d61dba38fc8530e3d207e42988328ff7214c3fd477990a61de23eec86322911c6643187188f8f218c3ee47c58f8e1f123d7c7c70f5d1e6e3e3879a8f171f1c3c547758f8e1dd240ec81f1039202640f88088feb207c3fa4773903e1dca41cc849107d20c6424883090532124414472790ee1c9a417c87710711ee643b882e89931ee426448438f72211a41bc7b9106d20563dc88148fff1ee43ff47eb8f721faa409c813108920d640988348ffb210c3fe471d90ca1c723e5c8650f951be643986f890a321c437c484b90d21be2420c86f0df11fb643686f88d432144350472790961a82333c8410ccd13263f684c8802b1c9c00a47238e46005238fc71f00291c7638e80148e331c6400a51bf83820b2c1bd50b780ce42da86dc11100ca436a8dec0f5009a4352894c06f2251444e0359112a13f1b6484f505f8146417a82ec0a320b91bce36186f28bdf1b142f74fe380de3f8a126c06f04990956037825484a301bc128424f80de093a129c06f04a50a36051828c89eb1b1c27a43f180e20fc20b8c06d02e10236035808c812701ac04940b3813e02ca2f9c6c50be517c636285f089f71b1c27d44f78d8e13da279c6c709e513e636384f8811f01ac04746f18d861bc2377c6c30ddd3f5e0508fd6835f02840d751bb8dae1bb2801c05120053f360378fcca3730b9c88851b780da013488951b580da07340c58170a18b07340368183218946ce2e78034a20703bc88151b18e2e16aa8d7c1cd03c93a0e03681cd031205c2727ce4f03623a0a8c0c06d039a06248c05109809a01b488451ad851e4452898c1c100ce0c7489851ab8b1646a626985568f6f204c3db51a780a2411a045c04f01154696257845c8ec7218c3b151a38142075c8c251a1884214428cfc21d1fd1467603781cd065a05c28cdc2d705f946660e680e4a32f07f4118519582c604aa408c1690a211d261f58510818f031c3a48843102215f23c7c78f04f53fd60298ff4a3270b84340519180d60144047518f839a46360e8850ea3171d240635109831a44228c4c0512015461e083847f01c9461608391838902039286fd0df015146060b8801b2225022e0c2808aa2ff026c874517d8fa21cba8bdc7c70f8a0e228bcc09f014a1182876d0ed018d42de16490b6a2ef041c8b951758fa61f7e43287dea2e7028c16a80e4a2e3040c0f2474380c6031c3a188630e5e01fc0028234a2df0bec0724447814a111a3f1c7e3094145b603782d701c945ae206849aa2d312cc349516781a2038c17e516590f21c2a8b1c31d0f05458601c80a8a2bf062c0f2514b81de11c48a5515b88d2018c1c9915aa2bb018c8adc40107b9456606391590e851d1e3a380c6a2b3218c3f1849ca2af03e4349515580c610041f0515380b211728a8c2e10c361a023a3c7470e6601fa3a6c74d018d453e06680df05f9453639987e6a29709a4203872180c61c828a4c743018d08d611a823e909b21ac42686a0a28f018c12c803d00f5) (ReplayFast.packedGroup 6 0x268c273535190c21b9a9a7c1b11ca14d3616e8205049d4d2e20982670bba2b329a4c2d726794d1e36087a710660a7418c50a58cc619ac85253458df64d0e105820d0d6d4d0635b820d06d94cfe04d82c10e954cf60fe824ea67711d41c985ff07c54ce62ff83e0a66f111c99ac56d25154cce1348f5ea6630b3c0e487d4a65f05e40ae532d9e221644789532b8da21c32994c103264f073c072532582064c8e0e880e4a3af03f48eb53218c4617a243ac87510a93f2e3138fcb1ece17fc7e1531f9fce1b9a1d0c4d50a060e8435b531d87ca00d2989c06d26254c6e2dd85e6a6334c0c07280a106d94c561a886d9039e4c5298bce3302f2386298ac1ed0e2a0d24377531380e2144a988c10501ee38c2926d24d07c14c3e3208276a61b14e421a530b80b6052a984c61104a945368a6849ca60f2074428530581e211a4865530381460b7c07253018cb2411297fc2e304994bf6272852aa5f71ef41c250cb80ca432a97cc29303ee09d297bc05f00694bd60fa829504e94bce2e586df0d6d4bc605782b8a5df11e42fb83dca5db038c068824f003a023a67dc48519f54bae323837325d309c41b352e7a0c61efa972cfd90e154b662dc85e2a58718bc37252a98ade1c1a952c56f09e5053e36d86f08293053c00d8148a4fb0f142f6526b8ede20624fcc4cd2141274e16f8380911322244fc871313a533ee1ce83f093e71dd40dc49e38e261c1a4e9c889108e27e24dec3010f5e0c4a4d1c7f510a123f62bb855d0b2923562b584cd09e9222647e88572242222446a89e2924f198493a48fd9006026404e92a50dee23f493e856d2552274a47ed2a51112278c33288fd06e21bdc4018927013a4b0c4de89f325ca268c96c870724d633ea96cc76f25b14b96952888913c6199447e83710ede1b1c38392d98e2e49bc4e952c38132027493292a713464b0c4e952a58d7620cc95289d3100649f44938567114e268a952c56524db1aec4194889924e222442b8803254a274c96c876f24d94b6693e85610ace26f496c89a2a5c7133427c52a59112215c4018927254a268c3b785630132025c93581b8a59f15b436585c3088615449678656a5c319a438552a58132027497092a5254e26f42b58982a5c3156c2ae89bd25b313344c1c3cf09f1222696c89830d9622244e9852320e919263318867105e192296fc2e50d014b763708514a5b71b8419f52d99112274c49386cb20ea14644d192d787924b5626584f6a5a7040c2d581d1202d4b4638b911aa59f19a42ba870a86430c041ba8320a59b2104965c8390c954b162b788a7899613d2444c9270ae24a5c44489830a3a268c1e784fa91134a5c2b889271112025425683c508ba13ec4d18521114e10bc21285ed0be601441f383e50b86171c22380350afe05948084795905e1e52493c927258a159c4d148d58c5e2352962d2c5137a1334493855b0d964b2c37384f321420f3c4c1862d13c54b2e0968099012e215c3b781b2a5930f3c2f852c7888648e2962c561124f04b404c8097124e06e2961c6c725331c5c3834927a53226f40968099013a1dc4493876ca55b1b840b5833e924f41bc83185410d3e249a94cd299025a4ab2960c28520794ab635d88510ee64ab295dc5750aa54a66269929913a615a42bf855113e6278c36287170e0e0dc495d49f38cc227ca95fc4b30b614af62e18656a57723f433189f3888627ca95cc37306d14ade2b684430aa14ad63b98850a55f1b840b5850ea5334a644d192af0a4648044c152b3879217b2958c5c700694abe365907510ae1dbc09692ad8132025c0dc52ab8dfe1a2a954c9bd254f15dc29f52a58132027426084cd0a8226f2951c7f510be41d2950c4c3253f201494ec7f309d14a660968099012e4a6494dc8570ede06e294cc519252f1b2c83a5295878a1192949c81910361fc442c84e90d2e41d2947d28f0629249e18a8926a523171c2e28034a51f1a6483a528d899a1542945c4d30aa545be17c916ea5130dc438352878ac21502932c55f24c94a168958384a50721647e85281827a06e293fc839108149f604c809d0ab615a42b789bd24ca268a93dc2850cb149e61428366a4ef07fc1465275813a026c933527390b220f2938d12520e949be2b2926d8132025c0db5269a4d22012935c13d124d49a642c9074a4cf16ec325526589861502931c0670fb243ec85d87d5001608fa930c09d08ea1f7292fc09f01ee039292ec01b0455496e382845ca4b315b42ab5257888e0e5c804525580b608c2929c105241149461c98407249f0f74926d17d00fd460e0e88105230521960328865205e057a925c6c50461492601f80ef04d2104c03f52478b92195a922c03f07f60f748be807c9d0704847415243804606ba920c5870b67134c2a8454b8a963f5a2d6c5b30dfa16b291fc1d3030e05c291ec6b7204200d42e28232a477071418e8156a473134c2b4857f0aa148de0768045015109de1488276a2bf040c8af502b859207dc18e902aa36717448d952358c0e183435b52338ba61ada918c0df03c90e7e1d0839f0d6d48be3ed83da8f1f026c165878ea45b15c422e50bfa17e08fa898c31d22621d5c11e522b88fe0fc2914c4cb09e5489e3768352a23f447c13d502ba05609ea912c2d920d5488e261853aa28f07cc8a390bf0479488607c90e0a43f01b40ec80e4a43b))) (q (ReplayFast.packedGroup 6 0x7dc11a4f1983f616649bb8455080a3c642038f229f530b2497a4f198b4650ac7c84455a6ee01c430e81fb0b324ddc22a80710b463ea478c4fbd8592439a7d4d377083616640fd84550b4601c478e4f8384b2451a22ac71700e23f047c18411082e3ea47de8455285616ba9bbc59903f64ddca0b8717285d50c643a9120a85f15c4a16c5b528570644a15541780e201ac6f28deb07fa37a29bbc5992626168c038806b26ee505c2018daea82f168c0358db4a81701c40358e0907ee37fa9bbc5a300d636c27c0c4cb25493c7e01380170d8e1b141eb4ea98abe4dda6bfcf1f08023c6a2cccea90b32506c4ee8f8113a2189c6bf4ea9a85e07ea6f0c40707f63ed26c5c9431b131b84a054d878ae648a26c1c699062935fe2cc941b13ba505c48c86e12242250c446c8570f4e4dfa30ec61d082e10647e1461d9f76106c7df41fb83f601ac038861d1b0507eea1f941b00d601bc6bf8d890b3207ec44689dd1b1617ec31689d11b0b50dc4e5488d80da01ac446819883f707ec6c288a30a5227726c2c06b111a35f20fdc06b1b0d07e60fd81f90e4d22362d18d8707fa36122ccc06b0b1a3aa444685991b0d36e63eb90fb205a1f5400481588b3316342cc488d8b1a506c06e80d900e201b42918517135e144c2c5859911a91d7e87d83e28c0316ec33085e28b333aa4a16941b0b32148c28b89af282e24c43708565129e165c6dc937e8b3301ac2cc881b10b21d7c0c086011bd606446d84601911a3f4c45545fd8b8217ba0a9c6b10d56144208acde11b9d044e16180610e8a1d2c9fe871d217618042fe8113022a08f4393815310aa1b9445552e5859e458a7c0c6dd282d3aae1fd84051f6a3f1c7e484491d563f12754cea91f0201c4a20943108364b9478c5431a83601c4a1885230a4a22ac0c88f1ca88310142038ea91f023c8c972c19125c93aa6754943f880e101475751758f4e0c62755c39308e2037406c85f50b1614cc8ba83e29d5301c430eceab08363aa230cc61d0d561862a1ec573114d3e060388f81083610147c24f819f02101c7c9542f8046005c0a6542d80e201aca16942f1bca10647c251d1a3a20bd2763cec703623932a1dc6c50e0d50e6038806d1d6605d47404983899615cc4c154378dba501aa1ac6cb0e1550ce2218656a85f50bc20c8417285a50c60388fc2a85f50b4a0d807100d650bc29185170a4a26bc4558daf0ae60644453542fa85a01ac0388e04a85b10041ff83fd00d6384a8bad175086950ae0118017028950a60df90cca4870364921542790ae367e3d383129aef35dc0d88d9ea84b158c2ca524f802600149275423827a25c2867c55d2201054e0aa8153219d508639787d107b547be18091eea48b0e34922541f80e201b4288541da7060c4a87ad0f505e9504e06e80d900e201b4a09858aa8371b6437654198db2505e038806d282b132c288541389a61442a08ce7b02ea3ac281ad0350489503e011801702954b9606c80cb03d9205e9728816a81b0dd48418ef187063ba63e2887e9bc3095c6f04db9a0c6206a6d4c25f1b71369e037806b1b4e3bc46da4da780de01ac7748da904b6369a774c26104d23ba29e6c2a705f9224e9e68892a8170c1c1a245938b26139aa04c25d04b23cdaa03c07100de50162e0861aa6d31c0c9b45403a1aa500600e824ca7ff1cd43eb840107b6001c03e53fd858608d238dc71b047d4fee35886b5041d4fe614693f7860e4fd61b88368a7e70e341fb83daa7e307cc9f7c2d1047d4fb602680f501194fae3e687e0a7d312341f84ef98b92197a778cef904ba3bc29f3d09d04994f9629c81a490df06fc43753e381ee02ca9f0c4d5074a1ada9efc2c904894f760e2815ea7b715b421d9240a7b303d404753d787aa016c2f853d5a50a1baa9e9d25f24ad4f4642088390c894f3e9e78133027a299a9e7ca31026a2e52449c89d027a224a9e6c1350266243a9e5c06f049e00ac07253c990ae20942f053c78a7a4f1640081b6a7871b3437253c189964efe37086b6a77b013c04853bb875a4ee62dd85e0a76f1b8428753758d2e1a649ba53b5839e4c0a9d9c44308c54ec62e085eca75f170c13f8658a75b1b8428553ab8aba15dc29d53a9904620bc32253a787760f3401a53a58cca086417782a4a7470dd41c253a19e923d5c3208f60a73f08e47af539d8b824e6e1f5861aa73300e443653978fda418c18950bfa17e01fa9cac6bb0a4615949385393827a24ca9c8c02b04994e3e9838594a6cb15c49b2538d84420c5a9c5c7f509cd4e2618a87af10c241d29c3c09f0032028c015823105754e162f1938390521eaa9c0c30102660c529bfc30106291d2636e8748a6fb4dec468862111ad4dee314862f13c927ce4f986f8a6f34de410b822111a14de645a821912454d96052809f0966118273bc5bb0bc5392605193651c9206c473b4e49813e028c7245377898613a29b8c0a5014215ac9b8489fa6ee225409e889ea6ef04d40998912a6eb13a418a93738f5e1fda9b8c4cd0aad4dbe00c802b04554db601c807aa6d7134c92c5369a4960aea9b3c841105217829b2c0a301423b0a9b1c8390c8d49462389250a6c3170435b535f85764d7600c802b046149fe93f86468f671ecc43d53518f5e4d429adc5770a794d6605280a123514d5e01c807d2266212a9aac83f10f54a7694e87eca6a7) (q (ReplayFast.packedGroup 6 0x4d0e5bf866116f522c615482ab1162369e0e581ea91630b8405286930df61a049a18da7116151be0e98514a8db0d2c6a9546b8a2e14645c7546989ca3a12a33c5190a3628da9a1c0350dba4d0aa32c91f0cc224aa9e3c561278d1e3e0e0878e9aef18846bb53ff81e24ffaa31c4d3255d4e7e314939ea663019c9984865838e2192898c2cf226140fe12f903ea0bf1acc82f5461820607aa78cc0431e31500e16b9402a7cb070c9f253bb8cc24eea9d9c56d27654f0636393c0a67311e499c532985b24ca2953c55d254d472e38b91caa8bf0b2c13a4fdf8d763f7a807c55d201d3c5e2348f169deb075c77a47ef83ae1fba755c0f91d55228e96288a2a637198498d530985ca4c22a2ec3752105516e0ee914aa47f048491f525383a2494a425c0e910954f6602693d88a97075c2a55275a8b6025c04d89a911da49d44cf545b91da08844cf54598bfe1c6aa2bc5530d6a0db2a2ac48b01c9514e24782e101c95146357836685470884151544f825a0c62a26c1fd049949d6151879524e9512e183833ca8934eb486254478c4a086433292d8a88b0b5c1295443805e006c118505f86d20dbc1b8905ea88307f4128524fa4e641d2120d24f048150e6359861aa817170c2f753ef81de1c6a9efc6b506814f261c683de8e37493c38d534f891e4c1e0ee858aa5f307dc9ef524380b605328e8cf8b1f3219047b74ecba69e3b2a8c3c56f09e9451608381030b59410636f85c10c29115622a9040a2070db4153904c9093115470788491c2518765c4813d186d115622a861ca19b1b842828340a1531d5c0ae505d83fe08ba7e5c0ed08de21b27e4c6b707323f162e680349ef31b2c854870a9e2f0e3c21a4f07840a417277ac4870a9a162a779c5cf0882195a777c01f02893bb636e86149d8f07641c04ebf83fa0952759c28505693aae1548e0b80b202ca6fcc409008a03b4235838d27e61f4c87d87cb0fce0ec428d849a9b370e3423592370e7e366687d83da9aef1b342dc93c90dcd0ab62dc86210dce213442b41fb8bfe4fba03ac06d03f60ab403a8d77080a101c75f4d7780da01ac0968d9b07fa36646bb931300da01ac2d18d8e8ef31cfc3bc82249bc3157c26184e691431c2c7ed9074910b04b49624881a60e166a3f7c54d035d1666351851483f308ac2f841ef918604f44584075855a166403a81fb03de05d415683fb00761014086812d00de01b403580611bc2066444090e7110a4b142bf889d11421afc261855f09ce1fbc837853b0a7a11c41c981bf02b21d4c3ad871d0fb60f8c36881f91ddd37866fc8074910b0ab420384051f9101d603a81ef03f605d4096806d00d6506c4559007033101d61568eb321ce07bc70584051bc2112444286e30d76101c200807100de3d9c7e2847107263aac4e88fcb0d9a1a1c3728f7910c201d43e2895d038a0e12759c2ad03de101420384010dd6217c40e8e4d8aca166a705c5990559228e03680710a26037406c88d50b1507be156859903f607bc156812d114637e46bbd43d2836510c28b851d13b9228e0bb812d00e201b403581990a26228c2bf8e0b08ae490c6bb48a39146506c29188aa9aef01ac6bb4e0b8806502a0f7c06b1b620ab42cc80cb1bf207ba702c3890b3620743e14e038d5a1ad41a24dd3821a05626cac1c702b10ab66ca8dd3055937e62d193129ba701c406c80cb0c3a12cc0f54d95855a07ec0388dd31dea37e40388d951e3937e60388e4d01d201b4759806f1dda04b4a1c803b01b6032c7638e031e0e0714167916304b23b7c17e828f054e37e47794e0381b6032c03883631de645146fcc06f00e23bb40fb82c901d209d43c8873300f6098478e4dd383f601c40368eb3021a01bc776812d055a50e488182c30e5e1e343a8923b1e0e374c7268ec706c64be47794dd383f60ab4038812d287201bc77691030e6e1e8c161825d01de032c00b91d09b2b10642098f1708ae3c3222dc56d08c111660388017004a492c69742ad83f601c40358e0500d601c40368d9501b2032c0bb845909ca37e4a24918700d601c465b82ad0e0e401c2d29312855b01ac038806d1b2a04340378dc901ba036ca2081590ea61d6487c90bb055a36941ab835d1bea375c167831d03ee09ec122866b0c7617d43408e0a855b01ac038806d1b2a005c0378dc9019602640d88d7b08a2115c0598e011c060ab415984691bbe374c07990cc88b301ac038812d288a511c6bd8cb70196005c059944908b201c4036851306e21c1c2d2900688b301c4035845908b6380c2048df8a89301ac0388daea88f01ac038924303623692a22c07100da2354289857f2836510e4cb8523135d5106035807100da36540e281bf1bea0d5c6d2543f8d6213e2a1bc44909f150be038806f0dba186a6e9c2c30592374aa16c31b02b950ae36e85149e330a5c054474d90ba1baa11dc57d102a1d6a089c7c5070501d6161825d01de101c0308f190faa05cc03a90fb02260f8c007823b21d1127e3a687eb093d1cae39586eaa82f01c403686b10d5614529bbc7af0631451e357851483f707ec873c575262542463738f8da1220c5278cc0ef04ba0b0c3ee90cb0e5e000c03d459980e201ac22a90410b320ff47074455880a11522ccc07100d6410470944558802101c7e341fb8b3215c49bb8455080a10040fd85990e2e3c64a168f8c9f83) (ReplayFast.packedGroup 6 0x52f6a5e93c304e2279c36e8b9f23262ebc789c5770cd63c9a787cb9917462eac5d88f0f0aee4e3c77185df1e2551d636094d329aa3c3c360813d13ce2f0c4468c2c9d4f1b0460a8c31184a30ac60e8519027a15dca3a8e990bbe3a9aa5cc3710e2e530c38393b529714b0e1b882bd015e4b0ca5dd3b5039a451c9fa52c384e253140ef837306fe0d2c96186c1290a52eca65cc7918c631ac63894cb15b9535e0799158a5874f0c13894d7297a279c9618b9ea9af2e8c5d58aa517622ee4a65c5770c5e50c2a62c1d929834fd4357850aa977279c6338c5f258715dc780519f97be31c456e8375043a3b6a836c7132976278a73cc1a9088e00c41cb83a507460dc482282710862068c1b28363035e074c0e594c105520a9ca6385f120ca201c575844b0b32482a575c6c10be20bac13884650dfa1c0435b8aeb1cf253544f38c6718be0e243de8803254d39e657586c90d8200c400f814d04e2279c73c8c7b24ca04f4402906326fe1b845f64f098c5e467a575c6c905d600c400f814d15d631e460a8c7115ba18bc745c38922561b9a575c6c90d16464c979834b027a39e46478c9715d618bc7524ac5984a30ac60e8ac50aee04f410e8e989cf33c3c09e9073036a39cc74585dd2989201e018801f029a0e5c1d283a3208a10c440384af299639e45cc4807a786119438086b70d9241b47848806a0db2e645d18bab154a2ec45dc92651e1e41b49615065888e0e941d186c320c9535660a89e7182153060d48447072e0e94140837129820af42f694cea9a7275c3308c20a9a3119437e8692a99f532422354cd984a30ac60a8c1d181204f42bb83ad1d4d532e9e188070b321adc784c9e70dc22e7c5d38b6d0aee0dd478449e38d86278a374c1350dd1532600f8230900f4d0c4038b74a98f12cc92b54c18352111c01881af03a60d941d283a306e2411422684532981200636089e7298e319c4008c5ea98f4a04a62c7710eda2164837926518f6321c7879074a9871c5c2d854c1a97e1beca6086b6900306dc40092a6a9831a3c36e9192a78f200494052cb84e252fc38b871327864f1a403cb7716f649942dd92cb100d4f1ea60947913ce2e7c9e38ba6a9832e645d18bab278f130c2bb93c6a97f166438354bd93ce2e9aa5dc44b0d2552e635493f4a96f016c15e5053a0a61baaa5ad16f057906a62b681a9251552ce43a9074a96316fc335864ca95f07fc2f854ad878a17c284bc6bf10a222043fa8493212e139a258c4b1078e1192a55c7af0629528e4d794a318e552a628c813d09d21fdc3e287af070a4dfc5e254a78a325282446c88d1fa15296180813d1f1a3f42a51d49f006952869428fd0a93f0f4ca4ec2290be1526e25783c5085106a64f981a8a92f216489049f38e2e27caa3fcd0119ea1c24682547b819602bca3d547d907e20f29e1c6bb0d7e2e6a94ac1cb01c927ce2a7856d087610fc0528371035a0a0438389f3282e00d425a80af0b621194081949a835306a4a4b947f13971bfc2b6843b087e02944e593c300ea25dc2579294a7870a040d6856d278600d41e9846493970a040d686ff0ada10ec21f8271014a10c44e5947ca937017c15e548d9066215c89049d78d82279c3f692cd18ce418c34e94989397275c48c948d1395526609e8314a92f06a4487947ea91717ec7bc4e7997622e3473c862d1771243603a890ca7870a040d69417006a041c11482bca4e749cc9e1490fa916243aa4ac5170a323152a49c6bf0a2e14644f38c54a923145c28c8c5aa917153c21d843f014a12bc25b941700da1432a11c6cb1fd1419636c86b69cf32ec45c683ad1e29269e09e8318923f419418c490f8ada119421d843f04e202940d68281123e243c4d3948a923f0a040d6856d08ca0ea40d1843f014a247c1e283d3290600d40658da700ea2434a119490923f15b423286ff087610fc0528e790d7e0a040d6856d08ca0ea40d1843f04e2029421883c7290600d40658da7123e04f4a48d0731d121644742548f89da4dcc18c49a787a600d44b8c07512e1243e0528431078a0f1c01a890f134e2674a46c6c113cd522e37f80a51cf30f5c00b805f1cf2505a839c13d036a41cc276491f923e279c4955489827a49aaa43c2e10d1949ae2cd926b0369521609e8e7aa907046c0a65481859e21b2a3fc1a90a9e15b421d843f014a0dc40d682810e0e27cca3ed41728f700d4a34c4b708ca017c73cc2fb057927ce35194688353068c21d843f014a029c1558451089a02c405781a9282e275c48c899713e6198473c89caa82f09f40d580e483530aac0d494169a4734842c88d22a8f32e545cc94778d7a279aa0bc271014a10c40d68281006a269c48786c113ce267473cd4170be1279e3308e7883530aac2f981a89163505c01a41a985520aac05381a31162279c08d81a903d63c3c09e92810ee2418c3f9929389d2443634f831493cf05344f386929cf316ec96649e786c6029438981a3051e09f40d580e503d63c3c73c89f30cc2279a73cc07100de01ac030896113da04f473992931cfa35f474094251cf239d40e4837704b203bc88649e793ce04f473985df1cfd27ce35f813d13e551d661894738d9649c2a34c06d00e21452892d1250dd522c62a781ad11614cb6170868e9e1f3c3c2c8932d09ca3a22787d4691e1d22c615488b10d1d51c65d986611771)))) (q (q (ReplayFast.packedGroup 6 0x12bc48782a72416023c66a8ccb19c24d2c64f40bf900e221c82281a9017e044c4008447015e441a05fc0b5001a02fc04c809708a6113c7208e451c7e0fd424e8d990fcd20064038887004e41141b8827d0352026404b8271014a10c408989e30b32111c0728031003e0e8c1d28397029a119415586930df622c41b9835f039e07641bf86b729aa1b2440089d9135222344fe48b1888e009c052827d01ca0e8c82288b1298a077a458c4470746009c82280a52975201e443888b110e22c437e88070062530422348079162114c44395132a120d8c1b28027050206a404c80a5035e00d407081d3121e0a9c83283a50746113c229827108622bac403490f81c20a041b894cf057922c644395092906544c1b28027208a0dc413e81a90132025c13880a50862044c4f1844701ca0e8c1d2839703a64b2ca5f86fb0d6e1b2440089d9138226a44fe813d253d222e0669510910f0a041b880a5087e15b499a81ad110e1b14383888b0556114405888b10be1222e4459334910f4cd40d6856d087610fc1408371035209c40528431110e00d4a0b80b128d1222e48789ca910f221ca3b888aaa4715cc224847d09e6133c2668446a893512428955218c66189c57755179d4e41d2a7fc57329fd53d614080a529ea009ca8e8fcf2a2d547e0a09194aa2f53d41409516aa3b15cc00f83d10162546e22384a508c954660708380aa2f009c2b980a5214213cc27a83d1072e00d408c850caa2b17c41558464aa170294a8584f2aa27072c0f59511835e03440188446aa1f0e5c279550d874a17b2a85c397006a046c27a55098036007ca83c1af01c2111aa82c11b0289540e35d86bd176553d626685730aa610ec21f8271014a10c4a7a94b6aa03148c89254f5899a4284a0c857329ea53fe1e784f2a9fb01d44c6495380ea254aa7dc375294153d6a7a94f913ce01d44bd54f980ea261aa7bc12d036953d635d86c1126152de0d6828106e213342b99417006a02bc1e8846509f2041ca5b54f38202023aa78c6c124ce192c63d86952819538e0968314804f009ca7154ef8d861c5438354ed85d60e22a75d13920e953a628586b11dd9499e3309266a9cf0d4c69554e58da60dd438654e381ba111aa70c3a5088d187e36e861ea9bf15c4a6ec71729b712cc2d554d38fea20aaa65c20d03fe17baa43c2d5290d5306244868aa4d31b2c28c92691afd525ea4b887aa97b135c01a54a982d6144aa51c5190a3a31328ecc30123b24dfaa4cc6b10d56142aa49c37710d952061e293b0a8f3074c09081aea8eb0dd45b7540d8a3249c29fcd0752527215c3d387f12525223644684c329514e7e3d4937ea5873fb4645529f9afe130c28c929e9b0720cc3f6885720c6360c3734be9834606d2446c13d19162fa428c888ca54314647e8519f8a2e4a846bf49a3934613aa7f6cfed1afd31166bf8c44a0db0dfc19f487d8dae18520d4c1a910fa129424481130dfa1a2a753d17510ad35fe26193aa958b00d4187884989ae1ada089c4890872129407080d101ba46c4347904503d6044c13e830f1d4e04842894113855211941d482a705d60dc44f1828104fa411413880a5086200d40d783d300ba0f1c02988490d821a2c37d8ac51afe0d7c1c0811313ce31cc6338c5f15b230dc2bb86331e49044e83686e106e6044c30c8615066e4546358851482271b044f385d30d6e13040898c9115ce3234624866b0c663f7a089d493022541b6360940d29a535fe360828104fa09c4052843127ea4fe435786b3049a0d2c30a948513ce31bca518ad9273e2f6a562cac51afe0dcca6583830f7a1e9c3f8906d0d3e5262836c13d09d535fe140827d27f20d2ca42919e90930dc44f18271278635fc836845588aa2122089c4e702261fda836c9e7171136ce78783809aff2e8c5d58b8d0aee35fc6d94f0f89ae05b496e4ea7a7ea3a9c1c04ac5958a3052753ce81023e046496e4e8182da39e626b812a9ceb15dca18487d835209c40528431088e009c018801f07460e941cb814d1cf241b417582a905f60a9c8b794c70be2166437e870108963c3c43e86c11cea0dcc1af837f276a1adc1a586c91d4e51d44f394851d013a9e75383830f763f6438686690d153cee9618c969ceb06f42238031003e05341cb83a3004e0a0413e904504e20294218828f27f2093479d94bb0d8251d44f38e751d013cee140827d27f209340de8447072e0e8c0139045014a0a3c75394bb1cea467a742c5771e7521f61538447074a0e8c013828104fa09c421893c31d0a0d7c9da86b7297a21f2742c44707464114a604e8198ce317c8a88bda9cff4dfc97383889ceb04f473e8e731cfe38747448e851d0239d402580ed08da01a4a40540d93ce306c09e85771d1145462bb940c9e1f111c1d183a5208a3c3c1af86b70dae464c3454f0f850209f49fa93f90d5e09348a8868a90fb10c413894790d7e111c018801f029a0e5c01380a517462dfc5d58f0f098615dc99493ab27f220245b7887d28b9166622383970552029417d83a306e209f4822846524161aa49fa921f0b3141b60d48447072e0e942f682810352111c00f823120d952ee13e94bb01c95366223801f050208c2961c577191541b621881a9208a111c01383a30062007c0a68e7906e241b415e844d08a6029413e80af01ca52e496154d584e24f0c78785990d6e) (q (ReplayFast.packedGroup 6 0x14645f68b5126fe198c81154758e2e04f42b386bf154a19844f386f904e21dd4a9f4aa5827a159c4e593f90a42518c53a413b82762a9458553438e2e529ca3a8b7e954b2ec433285670d7e1be43e28b7f225e2a9246ec62d224904ee218813b11ba4d0caae85670d7e10c4ab3888b2a5e46ec5c055678ace198435f843111161fb433488272ac655bc5b9555d88622dec9a1d56d2685533e35a836ea8af19a4ab55283970e4a0c5b553438ace1afc5838b6d06ea198ca6752838a3a3f4246ec5670d7e1c5c38988dd16c64d0c5bc8b810fda146494148dd8ace1afc218955d0cc2279c44587ed0df2214413888590f8a1dd440e9457034623745b88b0d06ea0e1a46ec8dd2ace0dd45b555678a321c24a1248dd91ba159c1c352a18dba0fac28548dd95f64a84582413b8ace10c409d88dd16f6198435f888b0fda19a441395632ace2dcc3188a96aadf18b49dd48dd88622374ab6c6610ace1afc44586f90cd21f14ab5d4ed0d1955a62b386bf171e2eb428b8880aacf558c35f892d2776559c10c8a98aacf558c57f55658cd219acab18b8b277618c45515563895e1a2aab0c6610cd241dca84955f89661a2aa84c66b175141de2b386bf0a3241dc44048dd8ace1afc58386630df21f148978aa08277159c35f87170e2604ec9a18b812a122de209dc7130e2e1bfc18385670d7e10ec218955f0cc2279c44586f904e21f143ba945706ce068c1b9813b070e2c3209dc6ff060e09c41b3837d06e6419416686610e2e159c09d8387836e0a4c1c3413b86e6159c46f88dd160a4c6433690ff036e06d4073857b027621b2aafc5672abb1afc5d98b07174e1b2c331940ca75319a49d454bb8d9a52eaaadc3a90d8220cc42b9469084a44842078c3aaab319a4aaa55578c5e2a22aaac2eb0d1d554e16b80ff05f95546110954f86020c4a9bbd3770df1553626093acaa9754ec5af5549908220e4a9d54578dfa1bfca2b55478bfa186434790412159551610885fca4cf034493355438982068c2a9553f8dfa54faaa0c221063154ae8908319062a1774a95553f8dfe2fa4a2b41f98066007c0fc553d81c60344883553b8b7e19ac32254cfa33a2deaa5cc7130d15521e955868d05ae51f608382fc937b26f437c547b89120392a0bd4870519499e38980e3220f0bf4a6741f9874a0e5c0fc49cb8a3251ba37ac43b087e02fc2ad94c506e21bd4a2b81ab29ba159c2b28371014a265c4e54887910e1a3a37ac0bf0aca54e405280bf0ab60dc4a62843f050251ec21d86f506e2278c4d78c6d282e12cca5c46f5aa72029405f855b06e2531421f828128f61bd4a6e828104fa09c421d843f298a02942188997172631ac36580e5006a505c883855306fe13043588bd9293e0c0463385bb28fa499aa9cc567017d54dea9486f8aa1b0c04a8655298f5e1f141b8952d07120bfc1759529062554d61ba919ca94f529c5dc545188fa16aa722d3ad1c8a142c1c09450aa6713b427483a90d3e0c5ca98c2110be554be3358b7ca73f0dd49cf552d8eea1f141b8903d06ce068c1b981b7070e029c17582b8aa571a7c275552984220ad2a93c6df0a2a0cdc30c55258cd6222aa53cbab16fe529c5b75515a72a30e2a89c51927f1544609e93752a2d54361088312aa131b2ca0654d98eea53560da81a32515534638b85692511533e23e84890d21531626d81ad0aa552fe05382bca97718843735483a21a13aaa37c13d27f151a63609270a7f34dd49fc53d18d4e1a8c28553c7860e4bca883c5530d6a4fd2720cbb328ee2ee271fc42500a610b24f9c4890d0102fe1b880bf13e6411488380bf06e227cc71f86fd08964f1c01388870d1538fe05f89f3208a0dc48838e3e910f029424482e7110d36ce8228db29c7f4f4472086c5017e27f41b88e3f06da0c1c8a5838105f21a3a6d9c0311b66111a9e9d0c70be54f4605f837113e64f1e822836706d61ad41878e45035d48160d79204a20f038422383a31c8b441c722533586ea2f5a96ec1a30a7d4b2e5c88b9516ea2d9c5c98b9b173215dc330837521fd451e334888aa0cb0c1c1bf83669c8327cc72080e1088e0e8c1b880bf208a4194883c1d503b2451c1b6506586e2038422383a3208a39161b3836b0d5e51ba720c371017e27cc71f836b06da0c34183838101c60be422394c9056938fe1b880bf13e641140d78031061e111c1b38db381c636ca6ccc36715d707540d7497780ea25da4fec37113f927ce05f856d06e2515c0d5854f13e601b403880db15d60d9c96e838095d70dc42b6945700e201b42a7914693fb113490582b893e7029405f843b0ada0dc4a2b81ab035a10fc4e5d16f110e22c415a82b9040211341b382e70d1d24b62dd8661123740942f1490f8602509a458d16f006a223605882b8911716ec33093d0910f45bc97880e4822749bc48d40bf817e12cc08941a98132025c4e0892d13524f1c9324113910e02fc0d480270ae2044ca5c80af24ad221e05f81a9004e15c413e94c30226072c9e941a993e64cd205fc887017e06a4403c44908fa2006a8684468b331704229c6dd0d6d06a60d486fd298206a42278453110e02fc22383a50be20a9ca6841a9817e221c0898447074a0e5ca8a40bf910e02fc0d4847d089a112c1b8859929b20af20d4c887017e11f42238031035e222c00f844d089611241b881a9012e) (ReplayFast.packedGroup 6 0x24b498d83a9081e2c2461e42f18d82198c3f688590df21f1436586e705e2207c293852327462954a318bc8903f319c3168c3485e31b0433187ed10b21b2c3738841107254ec4338fd90df21f141f984af070a0e24897837706f20bac178868f0cd2222ca1a899b18ce18d42bc881f0fa954ce59f8b43168a2cf444585230cd62cb4a998b4084e709cc37b856518d6319c6368b3d044216ec36590751fd2215c430862d10761f1461a8645095e53b633494ed0d1d09ceab5827318e231e4332954484e755ac360866324ea2144420881d1052551463989ad18da08844f3888b0b2a24b498d82730cda22042bd8709081645641788ff2aad72cfc5a18b450cc255163659468aa872c045cc8b9517262e6c9e186650aca222c3358b972a26148c5c1953389a64a82a89c66910a2207437c87c50b364e3c24987092287423c347513b881e2202839d13b0d252dfe38991bb20d21aac2f6844929722dbe8a18692963315b491e413b8ada537409d481b860e1b7c1a0413b8dea159c35f843110362c6409d8b25184a309c3318841107254ec8dd8c2282771bd42b6813b014a531491e881b16de04f458c856708622dfca0d86bf1862302c33185170df2214442087af0fea20e4274953b0d3e30bcaa2831696ff1bd4a0d8b2a96332dbc09e86f50ada206c05294c5027648f42b386bf16322dfca0d9072a913423c3465073992e198c37c87af26fe4d0c5f94b7fa8362d5a58cc13d0dea15b405294c5247a4e7c58c941b16fe145c9a18bd496ff2dfc9a18bfc96332c6428b851b161e518c50c4b198ace15b494581a320e652241d484930be6084458c4b7f8ace1afc33186f910a21dd43fa81b52a8613a25b7c6f50ada206c05294c5027648f42b386bf08622dfc5b78bad1756198c42088392a7653668dd8ba896df2dbca3591bb09a6526e36c93bb99f6142a5b7c56d298a2dbca0d8bb896df159c35f856d087610fc05284310cc621044408839092654ec9dd871316de52e29ddc6c512622edc84bc4d30b8217f436e85ed20420f4c01a4b7fa8362c325b7c6930cd20b6c32286810d3617f486390969037029437a856d298a04ec91e856716de04f440d8b7f2a26309460186630a3a4d8635f86f910a21ebc3fa953296ff544c592481b96de04f405286f50ada531409d923d0ace1b14218881b13961c1c9fc851d29462cc4a6c835b25152dbe05286f50ada531409d923d0ace1afc5bf936116de2eac5c386630a3a44943198a9e96df1bd4052856d298a48f49b0851929f64eec9a18b6ea777198c9dd5361960a1464a7d8afb26870c1c3629360a47b0f1425784650bda1c94359949b00e248f25bfc5670d7e10c457e8b7f16f2198c28c8841224a20e4a9d8b7d29022dcc3198a969037159c09d86bf0ada1bd4218881b027a272c9fc851d2506528c598866329b21be417f94aaa5070f14584c4af11bf1194392842e90371bfc371813b0ada531437a80a51036237c9a1892b060e425458484af2479425618386c52129249626993ac91bf159c09d86bf0ada531437a80a50862198c42088392a76237c257892491bf1afc2b387ed10b21b1437a93bb17524a0c2e085fd0dbe0c1c46f53bb8d961afc9dd536189a64eb4370936119f524961e29481124a17b4359923ca12b17042fe86df11bf41342a786b690371bfc2b3813b0ada531437a80a511be2c1428c94fb15f60c1c40d923d2ad608442fe8b0989a633ec9d6481b89261124257859b15fe17b440d85c110b24254584556b8dea2c1428c856d298a55aca3181e8aad70c1c7709243209a3a1c2a78135255e2852ab3c6e126c148f636283c508ca17b42f986b10d56015c91e5427820648c417e53538d7e4d4a152c46505d6029c152490f921e3f42a06d42720e94eee2b1940c8f2b16ec330931b075211943458693014e19a417586450f2a0a92552c0f90d1d04ee37a813b154a4eeaaaec2210cca54be09e83190ace535635f9022a77704f42b386bf277630ac5949475844219949bb53bb8ada04f45ad93bb0cca159c35f9474a77704f42b38a91043a0c643d6877329a92d6e5ad8af1042e44bc844d2e706312c6609e85670632523c3d683a90ee6119405381ba954b1bd409d813d0ace1afc2188aa521124eec33089e711161fb442082710cd2418c3f988392a5e550409e85672a7e4dfc330953b23762c629ddd089027a159c35f84312776198c3f6884120c620e49bf8bf92a7646ec5fa53bb962e4e7c5935089827a159c35f8431211219844f3888b0fda09c43349063104e54bcaae95412ac62a1458f86312775557635f85670cc21fb43f99063111619a4183813d29b2558c18c8315043a1a7c54383ad09d554feab18b39075a13b428b868b09662d5aa97c6bf0ace198437c8775027a54fa844c13d0ace1afc8448b270cc61fb48318ac1042e0c62844c30708624224a6cc6bf0ace198c37c87750fda418c09e8319062a1a749668271052a0a449408ff303460dcc1b75475a9b21be2552c6f5027604f42b386bf086251d4552952f0cc2222c3f6866920c6209c9bf956f2a82558c587552f8ada536ea6d94a6954b1bd409d813d0ace1afc552952b8cc21fb483188590fe654aa552c4310dea04eca3a856d29b62a92a3ac13d0ace1afc38b9475294e19843f6906326fe55044e58b14a94f04f42b386bf27f2))) (q (ReplayFast.packedGroup 6 0x13a438e87d327e53fb609e939f275a2c6a5adcb5b185536ce2b386bf086236cc5b08c9b0cca4b0ca6f8c969b67159c09e84311fda12cc8838db29fdb438c7f691078d7e51d45a6929f16a9438e6d98fed8e2e48f2789c5670d7e10c45d18bb116161994433906f1afe537c5d54db3990a4a7c6474be983f254f42234b4b8ae22fa4a6146498a322fb21c3c567017e1afc09d9045086219241c381f9088e034407084a50912499ca9e95470e2e07ac5a5866310ce41bc417953b192a35fc6444b4b96be2d5c7898b4e870f19242b380bf070e04eca6f8b4a97d3499c2239343298d2d2e09e85670d7e10c45f48db30cc2222c3f686690cd6418c3f99541208a10c4a9f92672ac6111c1d2887d166a2d4c8cf8b4a9b6710c44238db297d304f42b386bf0dfe1c4c6d9866113ce1fb4433885104e2418c83787731fda088418b82ff17d13fb65a78d7f16ad36ce35f8c9116ba321c3318fec93af088449646498ace02fc1c3813d027610c488389d70cd21224223801f074607e432485710966531c9f194c28c9300c409e85670d7e529c87186630c921fb443382710fe620bc9ca953b0c8a1c0c34d93c709d2146464649d7827641142b38387027a02fc88386bf0862275c0fc844701c6034407084a52a7a551c37e86ff0e2e36cc331886726c220bc28e85192a764a0c6254db383d604f49d4866b27760a34902830f1b660d9a9ddc01d005e053474653a98ace272c5a951078d7e54aa4ebc13d0ace1afc21891070d16112c23e84b329b6111c87180310746198c43389d7105e09c4a9d93950e064f1c4e58c8ca72b0c1c1b69065035d4ac63318b26a47b15c42d55107827a159c35f86ff0e2e529c18390e30cc621443b989d704e22fa65f4836c93af159c35f8867105e04f44eb929f29e1438e5a4929f16a141de37f9106870f159c09d8387017e41da4f9d07313e541de2b386bf208a10c487187ed10ce209c837882f20ee4ac44458669247a1a2c249847d096612bc22383a52aca21f4ab45343803e4f8a91ec7170e262eb46bf8ba4a0ef411421881f9088e129424492672a8e54ec5db43878ace1afc09d9045086248f433080bf13ce222c3f688670cd2209c837956f26864e5c1c38b7716e635fcab1871716f10e1e2b386bf10a21dcc433906f10661ef41c390772ac6557c5c343878dfe1c5c1c39394a72f1abc3598614870f09c42b3836d06ce068c1b98386a72b2c0c6bf8b04a687159c33086bf10ce20bc837888b2a762e846bf8ba90e2e5582902c1af240948f62b386bf0276411421880bf21c6219c837882f256207e422384a5091254f4aa387172a762e846bf8ba89e1f3c3c91e52b1973e35fca6f8ba6a1c741143318273160607e422380d101c21294244953d2a8e1c5c8718b0503d615dc7935205a40a0daa89dc6690d1d445e360939696ff085c56c4b1981fe500a41ac8350fb1265e4288773037525c600e91288f731ee442a48df8daa476237ac5b90d9a445a139c6610cc62c1a09dc56d29ba09cc09d843b16fd04ee2b682730276029437a94c51632237c6078c17182a2c843ca8bfe91bf15b4139813b014a1bd4a628b1911be1b0489d897118f231b433185650df21f148978ade92e31bd42b680a5298a2c6489d897118d630ec29194fb26862f7a4b8c0a50dea15b4a628b1912e210fc33190950422265c37f92b1089217b435886ab0b824eea958c6c10d260bac8bd88610df244842b29097986a18cc56b50958be617bc1e992b0932f10c4365843f212a54ec4cb84490bda1704a8a8c68a12b1b0441e883920c62164420954f224215945ec8c35212a189c634499788621b14052953b272a15944cb909718d14e5636086f90f8a1ebc189869d05fe4b3432282710cd20d9c347908f86e6423a93ac56518d144ee5a28b3d165a148ca7d93431621237e2b682730276029437a94c516322c045cc8b9317362e0c3cac6630d964e52139c56d29ba09ca152c21d151109ce09d856d0dea10c4139871313c60a945ba8c1518222c8460786c10cca08842b28841125a222c41486690f2a4c6cab1849322762ffa152c713054a1b0446f881f23762c245a18c7118ea19944208829288e2b72584c6c11336198c4208829107254ec63782210f2a24b498d84af081e30e24cdcb3f2a4a2d0246fc7130dee15946358c67167a08842dd88df095e30d4584899b0bc52c2637b8713104620b441787c528ae191246fc5bb0f2a4ea4955481f8d82207c5a18c710cca1be43e2912f15b9207e3608713103e198c420882911be08844968795092612bc4408c35133718c456b48df8df21f143898c671102124c1c482eb0d25207e59f8b3d0cc2222c334888109264aaa152cb99172a2e4c35e8565111619ac8dd8b9684e710c437a813b04e6207c152879b8aca303a152c6c10862237c60b856d0862305436086630df221043cd882918220884496862d0c5e2ffc33186c1095e2b64110888b263619a41d482a50d1d237e59f8b43168a54cc33095572249207e21886f502762dd4139c56d2a8609cc37b856518d6319c6368b3d044216ec3658fe9103e12bc4cd931b0752237a4cdc823105a20bc3e294ed0c890bc69c1831884e709cc360953305e231c46358c790cca149c37c8a6b09a61f1495793a317bd0bc636082732a6615b43319275108220a41788c730442) (q (ReplayFast.packedGroup 6 0x22c4616896d1f4522c636080a511621984a9b48b186e227b48b788b105720c340538367036e0dcc3b9908a92c30dc4a81947112622e0437c88b1061a54b2443c0bf0ad613342a994c512c2159421d843f0ad61b1ca688371035613340528967296e45bc45889fd061a221c1b34967a14225da4b0c43b017e15ac36394d1099a154c0d581a329ea3c4c7f686c713fa0dc44b389611841259e35d80a50862222c334866b0d1e0bec8b7916d00e218644b34fd3860e0df41b34961834602944b0916f0572029c22890a109f22b04602812d25363f4a7f6c56b0d8e10eca6884cd0aa606ac7f68371014a13cc850845112ee45bc15c4fed8d761334a9488610df219843658c7520ea149c29190a114b64abc5e74fa3a2de44ec4454f138d7610ec2b58371099a3c4c052946522de0ae422884f29f431b0418b4f1b89121a3a2c7c37529f6163c8424f1390a21dcca7b88d498eb15ac266813b273d318636f8fc8933754d45b6487d80be016c27c431790a21dcc0d4c1b5027704b427a40bf827606a418b80bf10fa266c78d8c78933706a418b813b017e201c6308c750d9a21f40fc8447091203840718c63208a10c460a8be90dfe1c5c635857713362f7c1c0837528623e842fb8fa293370c1c402885920ea149ca548a6a900b15dc402887b254e0ebe84981a3257102fe0d48317173204ec6318c711336158405f8b43044219943609267088e0e8c1d28fed075d266e0d4831718e221f45cc8c7902762d0c332822118c641144cd855b0aba31ac5a5c717096648f24cdc6cb0d821fb48318859104e0c4c373869d0c5a179c61d84af2ab521f60d4831702764a7c631481f8d8226f21d7c9bd17bd0c5e09d83af1e263c6c85c8f13075e06a409d904524ce111c01983a3074a3fb418b86d710fa186c33d824c862f0c5c4f39267088e0e8c1d28fed0d8210c440f866913352c2633189d785de3fca4cdc88b182231bc5ed8b3f06ea429240fc7132ac61b0421889d70966112c4f389e31612266c3318867105e54ec40f8c1293af1b042188b4b13ce266c33189d69e270ebc38986c31e264a2285cc1a9075e04ec5c88561017e2e5435e90450862499c22383a52172451c43e50b9835204ec5c88561172a2e5c35e84312a49275e4eb90b918de2b6c3188c38a1731b04aa449d78d8255243608c6f13ae2d027f6c6c3060e1b6c35b4f279fda0a32749c6af0c3531761108b7e93cf15842b28c5c8e531ca437343af835204ec21890b913ce0ebc6068c0f0aba15dc40380bf18c22c84609866325050ebe09d90b913ce201c1d749e78e2e3a4a1d7c13b0352279c85c843118c20ebc6328c6d18ee15742bb80bf2506198c5a24c61a08a1704aa385ed09120efc22343af835204ec8228431075e1bdc630855d18d254ec41e88592242189c7938c3498c31bdc3658c5d18c24a0ca9d858f249d0ebe36081a90276411421880bf03f22fa422386ff01c60ebc331883310a2219c43c8809105e54ec6348c610aee4eaca2e84c1275a2f721d7cb3d16822cec2bb8c4510f2200c41d93ab296213041d752cb8a4651a2939c66905d61a4285cd4df0352279c09d8431259619842dd9273181a305c60785772506304c85c86692685415682a86eaa173191485c9434a68704ec822931ea4e716ec33086c1208a10c49398c6518da15dc2ae9283259a222c428886718ee09c433488091fb24a9c9d5945d034613045f0952725870c1c1b75273a58610c482292730ac24d0a8f7c37523dd4d8605280e301c210e401a8381061e0d9a9a1c6c1111619a498fc6dd29d14b0e3308c5d0aca4b0a96ec661263e4ee2961c6cb0d821fb442c86e70c5e2b52939c6610d8249cc9618c690d9615dc2ae946921fe149c1ba8a6929522f72939c66118ba3184939866b2506163c44552cb827606a44f3904518be31cc6088c670aee157496586cb0d8251a4880852706ea299ca548bdaa597198c05f8b3ea587198436686210dce215c41d953a9d273c3c5f449e7835204ec4f384b30e2e2e442b894c329823a4c94fc561017d49ce330953b0c4249ca4f3c13b03522e445c9855d208a10c42bb89e7017e07e458084470cc61294244954725062e5a4f3c1a9172604ec5c8857717361b2c2ae93c308622e54330910113ce4b2c428837304e20c1c40492dd06dd4a0ea9d90b9188948f6a6194c11d25467e3328832a20f0eb49dc938b10552a16110821d1509409681293b8a1c704dc2744fed8b8e52ba793c3c508492d6e3d78b5a9e3707e422384a5091252e2789c55b017d3c3e3628e998e2e3a562b892889d27111c9a192569d23209c3df4e4580be0f5a6d9c62915c1311633586d10e152ed610c8fe896b71a6418943af84e239121c3c13727f106a609d83872a7206a40fc8447094a1224a5c90452a8e03840688567014a10c4a9e86fd0e2e07ac1d7813d16b6322c6188c97233e4e7c62d8f0f17f92d6e09e856727f24a0ca5143af97462eac5da85771e363c942fb8f26862f12cc5a541a9870e159c218813b035254e435f90451e2604f46d99267088e00cc018801f07460e5c119814d062e12cc2578b5b299a3fb4332822110ce3a4483783ad188a313218bd267088e0e5c1d1838b027a159c8228b5b062e3fb459443178d7e199411087ed1d2a3a4c7488e9920c61fcc2368069075e0c5c34f83050606) (ReplayFast.packedGroup 6 0xe9605f8573100206a43638967104619841d294f513fa2bac4cd84f908ca04b40538967132f1b044cb43a592ce1b04218888b28ee19a413883a5099e134422380e301a2038425292050dfe0bf434843a58862259ca3b82710d82222c3348661108220e43f68827004e1b1c05283a521720ea422483d1072e4c6c223822101c60384955954b157e4d8285cc57309e50e96218896728ee09c4360888b0cd219843f68827074a0ea498d90a58442087454943a5860e15cc27c8fed0dfe0e9423292210d21208e0d4880112ce02fc5a988229e4f13cc4cdc3cf1e4d259e2b285611901208e05f86c1100206a4822843112c2321c6488c2d16ba15742bb86631066219c43c906f28ba4eacaa68bf8900f01e40c04801835220040178033088e038c070880706e20a0490248098c5a5402403c1a9100200cc2238489094a0384071802f017e201c40486bb208a10c44b0908b04e6266c2dd92ab12cd200605f81a91046201c404908b29ea15cc05280272a3a3f3c4008f2709e520062b980a5004e54747e78371079e13e47f6936110013fb6183939502360db27d2c36d06d20b7c14643a588fa111c1d293c0904702fc40381a910121aec822843112c209cc845899b111651dc334827110463fb42678fa5088e41de07195189fdb02fca9180271fda0f441cb844725564d82411c431017e201c0d48809211641144b08273133651dc13886bb1116009ca918823099e13447d28447272a0df4068907690470c1c334857309e60f44a85882293371aec845886720de2e7c5bd8ba7275655344cd508b8aca15845ce50858d7649c2784c62d15712bae35a84d11f4a2bac81e48098ae61b1c4044b4b8cc62d2255fc02f061a3f241b38abd8dbe0e024b3d20504e24b32411d2ab06d9201e0d480bf0d8e15cc40388098e2e4a245a54807817e201c0d485730b7619842ea86bb0d8e10c44b392cd10a2222c13888090cd2208c1b889fd1e4e1a3c17590850d963c2455f8abd0aee4a9c87f81a306e60daa842c6bb09e63fcc1b98fa4904710c435d8967111619a433087ed104e16ec411952309963fb41d483c30bc242142f34fed8ae6119427c8055154a02ca411c4310d76222c33486610df21f142dd92cd04e215cc1c2838906e60bac7d2882309e6068c224836b1fcf1bfc3484fa58d6a133c268950706dd259e2dd86610ac215943658f0915c1201e0d480bf0d8e15cc4b392890e2e201c5a9d4f516a63c9c6c34fa1882a103c2018fa49e4f0dc41cb8451088e0aec07180e12886481261fc6b306cd2d4e2b986c713fa54741b88027014a0f3c23293d3056a089c7e784f2900f411421886f70ac2159463d83cf100e4ec463e953b107a21648908627084a30fa4b3c0bf1696259c822843112c21b2c5a9866316922d442bb92011666148c720d12320e92d4e5a983c31bd312bc2124b538d76210441c953b106621e45a98645286a16dc7208c2129ca37a2720c6cb0aee4b2c6204de997da2fa618393c096a719a498f86bb18a2323461485232a252d2e2b98b4a92cf02fc2b985610aca2584a6e8c7a92c315cc5f483cf100e07e437f8465088e038c06880e11e4e02cc00d920492333f9c37248b18aca309a0d4c1a9017e221e1e78317899a15ac27942f18b8e089c2f741a9817e221c17884cd0ad6154c18b81a912321594a6e8b57184e088445887bd0aca44bc57649198ad61594a6e8c90835302fc44384cd0ad6154c1788317035215ac26685530346208e3308fa0835302fc44384cd0ad6154c178831716ba198c36081a8862f068c2188b0d29ba25845d994712a061fb44288e41104e1dcc0da81b7025a0a5427c83a926350bc605f856b062e159441182f10ad63fb2411c3170aca02fc2b5891905e3548c8d88887062e208c05f84cd0ad6154c37b84f30752235409682f1044235dc1e886c712ce2d4ca8585cd061a114a458c56b099a22c248cc0bf0ad6548c8d880bf0ad653144438317104613342a990a111aa13cc1e88145025a548c2b2843f16a2312448c92af0a1a2fb491f81850d9e4dfc3d788610dce105420d8de89233159448c89ed842e2b9a48cc9190d2a1a74a0649198dee15ac26684310d9641d442b88610f4e20ec8bd83190c8a0bac0968669286e1a3a178c2f1263522c641287a7263622c418c4823817e15ac37b856513da02fc266856b2142548c27983d1236213342b584f3075216ec2a994c50d8e02942188919170e542c316830d2772208c41786452a123e8e36e8fc891ef086454f4317910e02fc18b84cd214223dc4bb8fa30d7615ac26687ed104e13cc1d493b9263642163168221163d3e8e602856b1f463fb6a6e8c209f471aec291947292ef198495848f792ee13342b585530346198433188f716663e8ca6e8b509f47148c789c6cb20ea215c42f88610ede20743e281b5036e16542cd8385027211b42bd80ed29250c5e44380bf099a15ac18b855293db53745d349778d7606a64288773099a15ac2a981a303510c5e13986bb03460c5a458c3a9025a13e2443c0bf099a15ac2a986c729a2221c45886f712c2159421d843f0d8e53441b881ab0ad6133405289dd192252dc8b785bb05720ad42288211214213e45768c4f025a18c49c2831892c315945d648b1910e10ec21f80bf0ad61b1c26685530356068ca6280a5086253d44fe89610d82))))) (q (q (q (ReplayFast.packedGroup 6 0x4c16388932b191215dc64a50998dc24262958d30517c1300e6018c0b182e145c6134c03a562147428c8c029bbb3d2ca048ddcaa97047408f86b6aa93525c7a582611bb9551e466862913a141ee83d94e4aa8b08e4828478f83ee1e3aa4bc25f04d2371a92bd4972869138636586bd25ba1384a464439a026495c21c901eaa87550c28e85211431550e5968529143555061d69024aa7f130c2af87e4aa7b1b7430b52158a224854285553984420e92a9bc0cf019a0e02a99c35306814c6625584bf263119162dd8644aa5712e4216552985b20e02a93c6df0c2d51c61ba83828d430ea46bb42a584420a9229ac2210d7a1b4c40f955129da0c043d785350d411f96a388866896b1f7c3f244a3896a128c07255258a4e299a05fc0bf0bc5540636e86b71f8b172c7e251a587864692413c6610d7a08843f69063104e5402a91c521141554761de84f8aa331994a8c52718d7a49c2a8dc4c3075f215c42a88031fb20ebc29e4bb58b7619845da54b38d9652ca3a6c74d0bc5546635e85e784421fb4413906306320c4c096869d0bce13e25dac62f176954561c082e705c61862a89c3eb0849543e332866116c1542e079849ca4e30884938474d90521d32a84c62f15552ba6310862f15d1541e13886690c8d540698d84e5063153de3328661168523de11088f6a9eb0bbc56b54f1861e3e92150c2ef05413f8634b8fe08bcf0ea42f34817902e1652a76d45d20f741ecaa74e77843a39da9a0d3411f4953a61a386eea9c7086450154dd8a2e0eb46f04e77aa9e4e0c73b5363908216ec9b154db847218128e3c071238d534e27594d327714b6631192d8a9a3085c56654cd8c622cb2883c517220d531e35e892ca98b143c288848b0b15530e02a814aa96f0b949f354af8bda017c1154fdd9fba41d2a53c52518790e9e26a83e5074d51ce35d9472a937135435b549388624992a3ac43107521172a38d06f0a7951ae9d385eca8d30d1c37854659e0e0ca41b349d386da274c1b4516590664592a2bc83310f21c42a1bc5c1278d507636e939aa8330b94126540d87d610b2a01c30120f146c60ff91b0870f14841c347198e321f241d953d38b8217c29e3c3eb1dd94eee0b58872a7531b14ab352718df21ebc189869924e14d6e261935aa7174e2c313862915914c86990929aa72b146428e852114b14e2e61c863315b54d8636786cd17b94d0e822850aa643146c28f8c4ea60b2fcc28b8bd4a5d70c04367831ea5d3431480052b1a562303a965c2ef07054ae695c8b8f175a145c5cd52b9a57251ac2918b82a5732e1c28e8b92a563148c5ff529f97b214745e6529b94f2298428b8a6c913301d444c5283a49e0d9a892c6bb224949ae1b4836b0146493a933c0a101460daa927c30d061e00d291fc09d260941e63609078a47b546c23151b185aa0a327c6cf8d2241451e362830d0b8e1ada891d10d0a793fa62df866b25d64caa649c4c10d3e324a7e4c6ad20d13bc6778870c9f47085c1894f27860e4ba2789c2e50c35324ea7184f898eb40841154c57842e553a5d8c83316171ef41c44aeb806a0c347e4496182660c62443c29706310e968908fe910ae1a746cf40bf8d325072013c0bf074a009a404cea70dd5009e44381a9017e15cc8a3896115d62e8c5dc8bab1762540c2ae880916165474a7a80271e4d20262ae8665240220245c64aeb817e221c575951d004e15cc63a856518ad31d605f888715d6547401381a90ae631fc2b08c57a9ea3c9a604c3730e512bae4b081a9017e221c8a3904515d6259c5b08c9b0442199440f8bfd09964eb2575c57309962bac62b85270a4613d48508a5f025a3024957939f17a5315e2b286cb2a8a41d442f881d18ea199462b8b4c98eb15946428c578aee1652575d04518fe2d5464785610442199440f93ad17e12afe09688a692c3221c05f8573079e2584a8e84f3004f009c0528aeb05023f3a443c0bf0ad653744438abf017d240636092b491bb15940da4887835202fc266856b0aa64284a7c843b087e5314052888718ea324c1e88451006a0c3489188dd16162ec45dc9503171a19942b2880891bb0ea4a7c856b099a154c0d186c7014a237446a812d1f461b042b2890119362d840da8665256924062918c5318ae2cdc3328d7691bb240441188dd19362d845fe8565133719944cd48dd8aca2372480c56511ba326c5b08c5b193a1994110932091bb1b0446e86cb2a8a41d442b88610ede1f140db838905362404789512383560dc48b794b70571324e18b80be98eb13342b590a129f2309464b8bab191e313431684f30d961b9c42b8825087610fc26686c7014a0ea41e88451006a0c348918c93104631d45f851238b7235dc2f286650422448c5aa48dd98562ca4604866511b945ee2b2926aa2470dc4a5b82ba9e033c143848f00835306a405f9123228f1b1c2b99147088e0e8ca8751478e264a249335123817e06a455fc4cd0ad6154c36387130e0e0d6c85094c5062e0f4455f50ff844208745454b5382664e7a55fc4cd0d8e0294a0c8abf0dae3f2255fc4cd2935200616b868c835302fc0d483a58ade53720d4c80103520e945d28bad0aba02fc5a98801074a2eb40d48b0d0cc602fc5c08ba50aee1574822843112c2540c419886710f241bca2e853b2a9a2dc24fecbeb06ea307a4cdc221103d208e36f85cd0d6d) (q (ReplayFast.packedGroup 6 0x3d7a7f0cfe104ca096c7a54fe19e6e097c796470b8aee3f648378fe10e1559ae77493a2acd316ac08285aeaccf1afc2b388329d8b06c4762566595e62a9c1108a92acc7085c10c8bb2acc359845b68217162d598610e821915f531d60288c748ef3010c14b87791e314e469c880e4acb300f4b2c565f84d2020ab2ec03d00f9381e129824f065e4272700ce070a723802b2dc533035d5966131807aacaf0e4c23883dcacab00e403e56538862154271dc09b013238eab1dc5eb2c7540ae7148e191c4240ac711565180a217b4118564f839a07b27fcc1db1ff1593610282dd0499592ea268051019e4352b24c04f0295591e07e81ecac8b323463785191931590e0838421011d4fc62fc93f10f0a20dc31a5641801a004c11a432380ca019c191563f88864962a28c2e504a516062c094510aa10e960b5819e817f0e9434a80bea39b1b348e653f9827a159c9fc50f581de43d403f563d88d21272b1dc05f0465442e1f586dd0b824ec42fe83cd2216186ab1cc715108d43de87b954eac6f15949c756358b960fb430d56338d9a19ac3855355a6aa1c3ab18c6b50d5e143ab16d62d143e146450d562f968a2d5c28d8a22ac5b149c2908b3cac57041434756298b92185ab13c4d70a2158962b08832a687407c9a1562380be568a9b1c6bd26c5559e03995492acd5886036926b024200d2190c6d306414fbe2ff85f91f09420e16193ee8f671b4c3d99082ac3f460c23f850aa1df072c050810521dd1c8e1c7804b0e451d1e0318746ac3b028c04f82b7115d586e0e38dd28e9f11dc9f9413f8ea61d3c09f561981460b74072548b88e20e4c1ed50e782421fba803c1c702bd3dee1c683f709ca0ec24eec5c30cb125b6077807e929f1cd403e49318f9a0eca466c5c924f5228ea4583448d931b6480388cd0d9224c429385190046005c370894f028a228c44e494f80da01ac1a5819e926324c44b686e1129e4e7c4ee813d135d1b26364896d2836036c06c86e1129e0e041ba834b1ef525b636c896c8d93439c364561781e60e22364c8cd0d9241d4b0ac85f103a426aaa3c4310cad522e1b994b29c8304f49bf4d8b8a4e4e226c2c5ff2915277636c920129f927460a6819892bb158c28c8e4092871acc3558340919b23344a1941b13b9250e4a189d10d9a551c037806d0dce21547ec93130aea50c41b9895d28ba362a4a1c9430c5e36124a1c07100de18643348fdf06e658544a1837512b95856038806f00da1b7c7a286b3068949e61b89278ac2749ec1428c3eac231844a5353ff88d64ffa322c6610c8946962b991a493cf159c4f353b98cc24ee2759c3711d653c660758f18a51715a494555038d82540ab07c6db0e2a53a22d0c0fb0b410ab635e82aca1d701948754db980ca36e2b06c04708060e342ee84e50769582e206803f00f950a604c9428ac1301448434887910e581e14d93471615221e41987ed0f7a418c4438388a33f1af48cf5605809e0232b01c10522214a1694286e6a71304cc9c4560185b64c925b7cb6f0d1557fe2bf94a3a94630ec2918c6aabfb3a8c6f581751d7521d643a86eaabf715dc84155f980a60242afbc09f014a118aafac0a1014a155aaf9ccfb24561172af8c16d2bdf1444acb850eabdb05b41a055ebaaea55faaf4c16b255e579e35a92daabcb19e477655e38cf61a3aaf0c6ad0d5e04aaaefc3cf0bd947868f08766abbb17141e085ecabb71acc355833ea563183c35b529f898613aa7a2c6df0c353d0e94f92b09e7f3cfc7a18f44abb317ec5675099860e4262a4dc6e12935575eab68690973b2e4c6f08b9cabab073c4e955d38cee56bc34855d18cee1962945c57f25155046a088daaab9f378459155cd87e2162c28a55cb8782133c27c55c98ce61962424c6dd1091571e1b992ca9f673ecc7ce55c5aada1a3aad1c0a52b45570e2c58ef52b8307741b455bf8dfe1a3278dc4a51e3556f62bb8b3c9e871c247a155bb9bc22ddaadcc5630b3556de0c983529f6f032406a82fc9f673ecc3848fb6ab6b0cf49dd8352a27344e494b55b3aaea4efe26993beab6346ac2aa55af85aa0b6c32c557b8b8617bcabd95ad80be17b2ad5d38b0a32147462595a98c522b2aad3c2ef04dd4836ab6920ca95f1acc10094aeab4b074c0908170a4bb00bc92e55a3872e00d275aceb51d0d561e56b823918d13ad675a8db182ea36c294fd29f0a46561aad0c2ef15c91ea63d48312a7871b049e1559fa8264c4aacec16b21324b6cacdc2e3049d56661738680ab2f122c1f85595868a0d2aac9c43f08b956465df85771781563e91593e90d1d56367bd958b9f221c247ca4321aa9e43dc19055898d5e501c927558797922f3428c8bd4ab0b1b844e954098dbe55d435b4ddd9bba36eca048f2cab07085cac0c2ef053d55fe3708848aafb2cc428c8b2caaf7170c32e913d0bdd55d61849574aaf32ce45ab8517168955de0b18198aadb033c06886809bbb55b46ee5575861600d2ab9c0751179529e172824ea6434c8452a852718694c86290851914b13f763658fdc91431b2c450529ba6424a6ca538c6c984730943358c22aae3141c0cc556d84c6095c6e3556ba306144aab4cdef2acf3dd412e8f5eaacb1b8426b830b0d6d2ab65568577155d55863138a98aab715d492b555782d64abc28984d507e121ce9a7858b03b621caaa6c1670331) (ReplayFast.packedGroup 6 0x1394a5a89ae884f141421343afa39a0ab425d83af031635521d7c6a30d4e143c2ba851109160ebc8e682ad283e078c0f084bb0d8a1aa438186c30d8e4d44b5b86b9134231cc60880e529da50c45ed837306ce0b741a246b989760ab48e681e103c6507c1d786a30d4e143c288848b0aea4d44b5b85a30d7202fc2ba86a50d521c0c37d86c724ae19a442d80e52ba61a448b794f68d7312ec15691cd03c2078ca0f83af0d461a9c2878511091615d49a896b70d861b1c2bf85a30d4a1bec35c939318ca03942b0892d2ba631e2b5bc6c50d861b1cb5b8c73043a2b7ab5bc9af0d8a1aa438186c72d7208744d096b6ad731aa438186c7118e5ade072943106e609f41b35351827a0eba271c6cf26a2553a1d7c4bb0d860ebc26fc34b1aa90ebeb5a91cd055a507c0f181e109761a8c353850f0b4615fc35186a70a1e15d435487030d861b1cb5b8b7517022ddc26f84e3075d5ade36186a30d4e143c288848b0d8a1a9437d86c72d724e4c5cd8bb301ca1394b5b83850f7a20949dc95d317715ade35186a90e065adab5cc6a30d4e143c2ba851109161aa438194312d6f0dcc1a2961906cd5ad68e682ad031612ec6aa56b397662a9c10c8b0ca1ff2a7c5d38219160927b687f89ed16a15ab60b58198ad2b1a741894c5d86360d2a4d7cc5d0d8a1b1c4d78a8898bb1b143638c5cad0b54e459e55c9883e14428e6c4bb1a4945f63628051046207fc116870327b2400c15c4a6b8d461a9c28849af843a2cfa156c4bb1a4a0ab407e918f03c90ab625d82ad02f63302156c2ad0d861b1c44fca6d027a28da156c4bb0d521c0c36186c7055a28aca338a2f09ca137c271851d145245f42ba857f145a0ebe1d79120855b12ecb56813d113e1b1c503821d0e020ab41d48a6b14d226bc52a85232d0a12ccb4a4a6b8d4a1aa438186c72976473442a86610cca3f645358a1b24f60a14334836706e64caa156c6c7140e0874ae48a690d9a0ab434f9104ab931b1c35286cb2a724b7450d8a6b050a5722b56c6c50d8e4f3a8bec7010d461bec353850b2d5a16aa264d17d29150e4635186a70b1205bc28740158722132400a42ad8b721b3437382ad10ae0c4441285e4ad63017cb4756af815e0af2b56c41d1ac15aae0e28dd2ad5303c4b0556a786ea5a8aae8c6a52ba14dee36186c726f630f2b52c0270aa140963309024ad471b3c94256a1827a31b2b0fd18f283e1a8c353961f01c95a7e36186c725721b14abc82212d3b31cca4a8c90ad2f1474b4b569b9892525461b56998e021b1435286c701460064016809f014a4d6432e83d724795a5e2918c66ad2b507c38086fb0b565a4e83985b50d26160c992569180a61e7ab47c6c50d8e1e7a8c7c6a30d4e463aa92c6c52a4a230c290851914ee188453a55258d8a1b1c461968d0c425494633568d98d2149c5344a778a32148453b489f8d8e227ab01c6a30d4e05a428781d103311ece18083750f654e4e36186c7272626caa0fc6a30d4e507a969c67b0c2d230e38086fb11852676b00868a918712e48e592d325a112ee46184bb133a147446186c514fe04f455089af0c422a8a53fc13d1531267625d88c30d8604f455344bb918612ec312862f0c62580c4ce8a7f135f1a8c35283eb0c2a1a9c285848f0a22076c30d86fb0cf65a3c4d74a7f8d8629fc09b8bb6933b230c312862f0c62580c36196912d1a1bec34586a5285e503433c808913395a46461862f0c6212bcb01568d827a2eda4cec6a50d461a9c1f585110c2a186c0b581691339580e361937b827a2e3a789c67b2c05267633d93908977230c36286c3097614744ce44bb91861b1436184bb133b04f45d944bb91861b1436385190c5214844ce8f130c3a01c446185210c521b1437d86c30d8e0facb228a7b26f65a4425d8585202d3c4e38086c50df61b0c3638f1307d65914b4885aa9e271b14363861c933b1b14363861d0d4e1a8c285851103b61a944ce84bd09025a3478996918d8a1b0c36384b92c895a3603686c50d4a1a8c4d780e50c3627924d7c06d0d8e03949c8816b113d26760ed806d0e021b1437d842d1c7e444c2da8a75139e022480b48c38d8a1a9435186fb0d861b1c35388c3135e2684639899d0c5218cc6378c372d1a5a424d7c6a50d461bec36186c70d4e1894317863118ee26bc4d996931879230e36286a50d461bec36186c70d4e230c56c88c715be18b43108ac915b65a4e1f596918a22185428581db091e19ec072968f897a1a4c07f842cad1b1b143638c3707d631ba25dc7010df612ec0f185b49ef701247bd568787de144aa6dc6df0689514636a94daa88b5144a22868c8a93159c83c43a3874615242235685ad0a1474b43568b850240f2789cf130c290cc6198824cacef59dc4535689843a02fab43c4f314c957aeaf58034ac03123cb0056858a3a132c53255c183ae5702b41c56d0aa10456b4181151b7d5a0eb41825d04b23ce2b41cf2f04c63d3a6e7c3030629095e13282571b9d49560fe9254aa3f133418381ad2a3d54e636586652a715a06265967f8dc205ac288567d8aee50d29f5c38f086e4fac1d9567b89964abaab7c6cb25b92466ab7851d123159e6962856f2cef01742794ec58b925722725cec51c9559d6259922cace719cc923567181460b84b014243859e090aa2cc47928b159be074807eacdb3f8479e8f7504ae))) (q (ReplayFast.packedGroup 6 0x2846d086f10d661aac287816b0ebd368635886f08b27506c01093650b2615b4321c0d701a6029405095b08b2727fc4f080d701a627242c589b3098615dc2c98da113661afc05280290032028c0508abd06d60db4499814d12a20dcc17f813d0da64d543218eac9b43027c0148019014602847698e5d0362053474f45938986158c052809f0e0a1184afb8493083a0ea44c785170b25367616590ea9b2f0284945488b8d7a222a6c8c24d0c2d363605280a31df135ee01c86392cde20dc39c4cb584220ada654c56523390086a0d8020937b1bfc42348db9c8e3b040d88e728daf04cc73946d58dfa41a2119c26104d2099c79540218466236c133826904c203540648019014600ac0508021258626fc17e822b1e560ca479b40218466236c06b80d501a6008406493910696559c36b82fc8a6b43eca454233846614d436a89bd23ea27d255ec30710b527d606b80a301424b0c18395992b7e0db24dfc0a301421f024dec53501aa032405180a105fa1f06183903c8dab08cc2fe82110a6a17047a286d505d608dc05180a1137a236c4b7826b0f121f041c18373258526f682086850b823d1436f86ef064a3f249d446d58bfa25a49b7453584661b548fa80d701aa034c01080c9272226f429a46d7937a369236ac6d71f6e1b543898d8d20d11b5604f80a312a227ec46d89330daa08e41808da506e20dcc15d831f042243da4b4c09f014625a236bc6d7137b03544a4c0d307011b5e11989490dae26f48fa80d5137e14d24dec23323ea27fc4a880d5014600ac05089fb04aa27d41b7836b1b4a24cc35a86b30e0a241cafa85ef0cc627241088561137927d665a85fb195127962b288808daf08cc8fa80d701aa1b5c34087130d191b5e06a85c10dae186c4dfd44d0bf92526a0d88db0d8a008406980d7019203549c880a301420dbc6d2834b0d6a1abc63a966c846708cc4a4496986e20ae24a4d41b13de5b1c4fd80d701aa034c01080c9014602849c8875f12531abca1c45358c32028c050836f20be3a4a198ce1f0bba38aa119c2330192006404780d50192028c050830710b640f437f82fd238908ce29a83311af6035400c80a300560284183903d046624a42fd894911f64de41278db6929335ec2fd8019005608cc198862501aa00ac12788b5115e08846db4929803200ac05180a1060e40f411980d50192279449488ff0442093c46b82fd0a8736a46db4535866235ec06a80d30a8617ec4f289491b22365c4fa86610b762af435a83811252028c050836b1b4a1c1447f89692bea14d44df4d97814a028c32d4d9181aa035c06980a3014236422a1c0d501ae034c05180a10a86364634086f10d661d7a2a1c0d5005609540528dcb0146150c6e885f70cb627d26c6c6af157b035406980a301421d7e1c0836e8de30294051865c8a87370c3208dd0866303540698dd7157a0cc46c6875f02a2454430d8dd71b7a1bc41988d8d13de272446d8631131e54ac4f085771bd90cc605280a12d8a375c6c880d701aa034c01080c9014a02848d591cd0e0a150c36e83310d66216a198c0d50056186c19886b69b23029405085690aae1ab4358861b1b7a54ac38b86ef13de236c318898e8ebf1d7c6c680a501424daa6c6c0d701a64d942c5475f9bae029405180a10ebe368c6ec8d911bb614e46cb475f8ebe375c0698d8d2a2a02941958de69b1b375c6bd8d8d1b2f034ca8a80a501421b7c19583371e8a1ac42ac86f1139136361c984710bea035406980a107c61f6485d838106360cdc97c8da10a7237323afcd7b1b3a02946cb83930142363423b85390bea10d423b875f0fc1375e8dd8dd70142028c9614dd78696028c05092c312a225bc1ba8de29b4b028c050837106d535eeb618d7b1b4936f606a80d306520e026d2d3651b4935ee36b86f1013e034c00c80a300563ea41a382311b7a35ec15b91711b5d35ee04f8d7b0146375c14a8fb7115e09946ef4fa98bea0354015824d1b920064b6080a31bae096c7d490fd1f793ea60518dd7013e3ea46bd56c3ad86506c4f796c78c4a236a6d2c0d701a602940508da51c0346ac2b6858a9b4b02846d280a51c022724b62c4d30ab15b0e46b80d5003200ac1278dc904b65b061188dbcad7f12bc38286ff078a11942f990c723895af6317821d1d4f3a9c890543f8ae60f3ca1f92c89cef198473b54aba7724b744168699295524663168918ad770dc415482d906da075407256b98dee5a263179688ad6f15942b08c18ad6b0dc4b58828125055ac601a81ad24d547d605180a523e952761ea949cad33171c11392c882630c140988314ab2b159441954b58e021bec2da43af99820ebc6b753d1a266212a9c9c4130832101c6ae96b11ac54d46287848b0a213c4e0e786a50d4650bc9a880e507de3c4c9e853518d4a1a8c17182e70c2d473638091ab01420392789d0150c290ebe2008d66855b12ec6aa83af239a0ab48c7946098bb20944d7cd9f0d3a179235cc3e70a210ab68e682ad032a1ae4b5a817309761b0c6608d0f1a9200ec08680ef00fa1cbc3a88c5d02b524b635186a90d864ca48b695948d735ad41d791cd055a12ec35286a30df61b0c36386a707e601d495c918f0a22143c24586b9032a330420b84111ade358408296991ffe3c4c346916d0c2d1ae60968703033a03f49ec917d011e34ac00c80531a9a) (q (ReplayFast.packedGroup 6 0x64465e82ad19413646361834b195d35be86a8caa9abb1b0c03e807f02e6099ca734d5b804600a435486fb0d4e405c0ed81d70255356601180290d521a9c57881cd039604aa3a0c74109392bc646181ea94ff29fc56444bb85f60fcc1d78af1097635646b78d5d1ac6101c45a8cba9ab32bc425d8d591ac2356c2018d5e9ab312ec1d78af11ab20fcc36182fb1e3e3ff425284571b220d4c6de917302ce29aa6dec6c50e061b1c15d8dc51c8936de9a69349057536466a78d55080e32ba6acc6c30696137c6a78d4d1aa2101c7fe8cae89772bc41f986a50d461b0c17c84bb0d0e36dc1a58d4d2d1e3ffc00e8d908977356401084bb15e20ebc1f987010e061bec17d82f90d1632ec6ae9393196e0aec6e084609b6f0be46ac802110a612ec57883f31b6e32cc655968f00ba580a6dbc2f91ab200844298d59083606f418d8af102de370c6868dbd02b935ae1a992da9ab312ec57883af07e60be41478d611ade330426f968f196e1a1c0318449003200dc6708d731ad6214c0748475037a21b41bf82d31ab12bc657884111973104c6b84af195e2330425d8d6707ee35c2578c6c307f22bc41a58d4f097632ba578c40f07f2359418d8021075e0be425d8cbb0d0e214c5788cab02ce36da655c6c306a632ba578ccc30d8a1a9436182a9056232ac32c8ca70bba113465c864115e218cc64d44df8d86137a6e2c033003e4da26e1c6c302e60d4c6a94dbd87e60a3c20d8dbd19ba32dc6af4dbd8ea61cf44254db782e606f425d8dbd02ba36dc6708413193d36f665184131a1d36de02283a909760fcc3ac88130ea61cf407080d300e21c0417c828f08ca118c054884b0d0e33ec1ce80bb017a330c2fa8671194a18ec8c181cb266d12ee1f982fb011e013c0298da91b6e33dc25d8d5e9b6f0be41f983af05f6023c0278da9081e35b4047801910a6463c6904da99a060ab46b843af875e102c2048d70875f0fcc6d493d9075e32dc6b08419196532de02c968e875f124c1d783ff083232da6d4c6fb09261a2c1f987010d521c0c17d8db71b52118415d86531e3e12246de91729b83194c354870300e212340728dbdab82009a6dbcd61082a357a6d4c7010d8a1b1c02f8461072e0f5a6d0c17303ca365e1a98d1a9613159470249f58ce658a24f5d0cb1b72278600883da93ab275479e8f5f04b237ba4eac9d504c2096c6dd49d59e5a099c6e349cf987204f45c549c3a07a07541b349b7aa9255a24d9d4af045925be12d82611b81150e33283ad2b9d08ce2c5864301c9045608a896f0466150a4d5c1012c09262627283f714a9261654b8a85158125be08a826504ce096c6e248ffab5e19dc34648d98db653a246bc0ff116b014c047472d88163eea010c02b0032032406a80210dc61cb48fa88b511b20a3c17e88ff11ae093c4fa822b06963f8247fc8d90e5a0a3c00c802b12dd236646c80d501a626fc1c08da491b30064015822b1b41231e3af8984916b0084314872d0c4e1d7c46048af8996114a396c021131218bc45a8021131218bc05189b31d8a23644ca88af0c5a278439689ab0c4223fc0529271104e469446349ab8a66275247fc0a30cc219944828ec511fd269637e846093431aec7f94995813e0064051802b0462232a4c4c0a313663b144f5802111a21cb429986bb014225944c489bf258623ec4ea83731611262601088d1003200ac11886e301aa032404f80a3049a0d2cb3682fd11970dc415d472d80520064396814d26e22622396c0d301921cb44658d9703d525d606980c903d5232e010899513761d7c4ba8633119526564ca8020931300840528da3234a26ec31689748e5b1cb401089891376265631788ca93131cb448b80211312265496292d7136e148c4ba4995813e02846de498980421aec8fa89c313aa26944ca472d80424dc44ed89a123ea26244978e491b6e18fc32086bb0e5a370a4d2c13d1b5126264c4802101424dc44ed86bb134a04f44e58da92516273a4d2c021118e18a44d24989804247d49b886e30d76006401585fd04222624115809f0142276c6d48e4b137e0d2a4c4c02126e2276c4d589cb2a22273c28e856925a226226e1c6cb0e1a0dcc6e549a19b8636dc7249371004218fc3208dcd134218bc4634dcd814a0284b33887909a615642ba94349b97029405180a106d60dbc38286b50aad152609e85489b87008405189b31d8a27ac31788d88ebf12bc3af4dbd9d963a1a4edc5670aca4d944cc49d58aca15849b289b6939f008405189db23ea3b144e7862113a936de052809f0142393c7644da99b5239248fa80d701aa190431f8e8d0fda418c18c82110bfa1a026d4c0a5013e02847278e709b4715cc1e795f69b430084457862f0c5223ec2fe88fe93c300844bf862f118126ce9be802092df08ac2fe495186a60cfa456d66b28b9008606980c926ca506c4f0802112a227240f388ad26e226cc28d896f26e200a400c814a92df04d474349518a66506c010936513c2035c06980c9013e00a400c80a103ce162c2bb8e531d9a06c40a28e888b270f249144021a6ca164c9b880d701a6162c2c98da126ca506c4f093711392157401080d7005a028c2bb84af07e2132cb3d8ec529fe25444ff89ef2a061b4c330910106ea25ba6d0c57322f11d7e052809f078a117a2c9d36501ae034c05280a10b26380406a80d30146) (ReplayFast.packedGroup 6 0x336c66a8ce104ce17749a58ad915e62a8425c856713962b9a0f7c4bb0e060b3410882bb00c61aa417d82f903de33f46628687012e03a4b2a8d050e5e33a49298d0108f6116467381c30fba0b4c1688cf519da073c037931903d51166929836328fd07be25d8703059a084415d80a300e6058436182fb08b227c41a58a7f2a9a1a1c25d8703059a084415d80a30d4a1a8c36382fb05f2214c30a8db7139e12a48b981ef04ce09646a049cf8d4a1a8c30a86c715de273c6b98d670bfe350253fc0a305f60be4b0f49f18d8e33446aa8267036207bc53f8d1b1a22072c57844598146336c0d88d1f1a2a0d8c0e581af1b4e354438086a30d521bec36186a70696457c1a2858122d90b3625d89f101e20b3465d86c526ba342c17c8d17199605cc6618cd52c161ce43f5849d08ce11b42358cdf08b24c92661c9f11a2e124c37d868b059a32ec362805f046207f466689f109261c042308025199605cc078935d1a160bec17c848919c24664661932904c2331c0de92e519a527c625d89f0999f0a3c9ab49f1859a32ec1538dc50d8a4d7468587010d4a1a9c17d82f91a2e336c3438ce10cb227c466c847d088e12bc66781cb03a2154a667c6a50d46214c8b6861515dd27c63438ce3054e1a9432c8ce1199e1b149ae86a305f21904693885319ae18542fb934913e22bbc2548cc29a4f338c0e781d119a61c2466f4d1782c232ec68b828f1a3b03a49ab4d178d861b1c0b983532616341e658817b1aa5332e361835319a132ee166828f199603a425d842902e64d5a214c6c329cd0b3615882cd085232ec1f9840d196e34b265dc0b1056234dc2148071059a124c69382b1013e342c0b086fb19761a2c23696011a6910a616684931a4e0ac403981610d8e34bc2008d371a0e10a468b8a7f8d8a1b1c9bd861d0c5e29fa683c40108d60ac402c8cbb8d8e12740a687e719d61ccc01d8d5c859b349c15882a91a520be41478d310d0e32ec25d8d39059a341c154809f0d521c0c68e4d2785620aa4694809f0d521c0c17c828f017603c469884bb08ae341c68ec9c310a5341e69686871a7234dc35286a31a5e18541c692ef1a0e1f4c12790f903e209d2685c2f91a1603a468c912d1991342e25d8d1d0d860a3c6648d0b26ad349602e814c9a3b0ac468c4d1799d6343e02a814c9a1705cc6cb4aef8d8a1b0c5778c59159e18bc6284d079a6e34e469385f904c212bc5674cf385a209843a14cc38d8a1c0c17d916f22e6027c9af4cbb89760a3c25784571b7a0a9c69b8ccb0072212c39f87331ab9058636286c3288632ec66183530322346465d86c319860d4c0c881610062006c36286c719e60f5c2578d0701e2347a683c6c70d8a33cc00d803107ae32ec3618cc306a606441f9834b063605cc08c816102165974397875102b6341a679c161007a1b0c661834b063632ec1a981730322046c08c86c5288633cc6878d0b04ce3582679c0f11a3e12bc6794d0f8d86330c1a5831b06a605cc65d81910232058408587010d8a1b1c68b84112cba1cbc3a88d1d25a2056c68782670bba2b64579851915cd3476362934b1a49345e3618cc306960c6c1a981731976046c08c81611a2e12ec68691612cb9344e56485191595342e689916b1a1533ce3628d191a4a4d2c68e4cc39976058417d86c5288634ac01e8cc3004600a48b78d1b08ce33cc0b981eb1aa634f62c684ab09323542679c6c70291330e65d86c7198605cc0a44cc381c20584011802905f200bc65d81190d8a510c695811b1a22330c9948d1a9987342435186a9067e352c1268d3b04b207cc8984cbb8d86330c1a98cbb1aa5330e0b98cbb02c201cc3629443021634cc01e8cbf0636058c0ce8d0d0182055c8168735097602041338d7081830c6c06080b9038a3e0c6ab83291a7d32fe361946c99770584039802300521a8c35382ad1962580c0b2935122dd32c6361835319e529ae501813d140d12660789218875f0ab4679416185f6006c1d7808f1ade008c01486a50d461bec17c8cb10d16126433c80e527361bec34581610d461a9c308851089330be417d801b1ade0ebc01786a30d52093c24c84df02c60d049098da889330be4017824f0df60bec00d8d6f075e32c434586c52886008c014849914d6349c2fd8d2f091a03948c78d1894d70be4017824f09320bec00d8d6f075e32c45358cbf0d461aa465d83412426330c2fd8d3f055a33b2661cd65055a33e265fc6c30696353c2fd8d3a94d700bc12786fb0d1605cc01180290d461a9c24680e502d2143c0ee8d5b03ae47946848d3b1a9634440f9825b2261126617c802f049e1bec17d801b1ade0ebc658868b011e1b14a21802300521a8c3538a6b091a107c07288c302d2143c6ad91e51a5635342ee849894d70bec00d8d6f075e29ac65dc01b031a444c68d4cb18036023c01180290d461a9c21084a901ca05842884aef95de17e42fd8d6895df350c2fb8d3c89331b1436186c715de591412d8d3e875f0bec17c83af197612ec6528687198633046c886c52886329c00d8d6f0062008c01486c30d8e460c65f849907ae32cc2ee8c55159a1c243148cb11e26314224cc163004600a435186a909524ca419f81911ab10ebe00d83af194a124c17d8d6f1b22058c651831b02e6042c01180290df61a2cb008cbf08da071c0ab875b0fd612642c88cbc9b83)))) (q (q (ReplayFast.packedGroup 6 0x72c0fb831d199f333c70d4e839c4e0b8c19494012015375e1f9841307e20e547154d3f891a03f403580a3276a0b8471480e523320b3c0e58e191c360c744378759217634fc0f98dd7047939ce01085fb0bf238b48e48e389a7f34fc70f449f9c7211bc07985f5057e33a470c8065038a39c471082dd0c16388c99f88130ce219043848e2f1c6a127c9804e71838a019418e8e6d0faa43a43bf800f048939b6004800b2069127e1388e5d0a0a38642fa854d1c3639b47128e3301360afc24f8e3124a63872736c2bf05ae0b647108e2903ee0c74736449f837e019407994d7093e1494a144e6d848a1d5c4374e5d9c7211e423d84751c5a38d47178e331d8a0fac822943d0afe46ec33695ff1ca7316c64b851718f1393e70c83371c51392e160829105e939260818e1c9c8f3314235846d1c5a335471a4e0585820a4413a474b838e070c70c8e1b1c3a3a0c3a58d749c031f446a88fe31f9a38b42fa8ded99de0f826f3ce27226e387a6f1c5f91c6d376e008801302b21d5c11f4dd98fae1f6481690bb02b2003c11f4dd784b638da6e6c06b01fe03926e2c09b05961f526e1c18b1c4d370616182c91c4a45dc7114dbd87324bda6dbce27065a386241ac3dd0eef17ec71b474b9ace38940798263007a01fc39787d10e96388469a88348e97359c71280f304c600f403f87370f461cbc3e8874b0bea1ddc41ace390912522c71747779c4a098c07982c7269a0bd41488e228e97456c7178489106a38e2112c0fd262235d46b38263007a3642025c02b03fa387c3a58205003a023c71b8209083e17c41988da922da38ac0258e2303e236dc14782250eee1e3470e81cf28be38a26dbc1fd040a00743a5808f1c6e082420f85f10662466c6d4ce231c3e389415b829104ca2a326d0c1cf22e136761338d6f1ae93646078807e9adf03f41ec84931ade10940498d73832a389a6b7c0532016389a6b4c0f30941359e1fe8e329abb0cb47134835880211e41f046358bee38ac19883f925de20d431a497192e2023a6adc08104c2099c7108d59a89a387a6abc487074535461948e269a8b107c45a4d4381363f026a0c3631c3534fe8c48e269a7b097c71b4d399a1238da0fdc5ff08f243ec3bf83dd002607ea69ac0f305a2097420094589a63405468bc0211c6d1fa62a6904486ab02e42fc825f1f7a1e1442183550c821fa4717474b81fa38721aac373004247dc23c846f08f638b47188e3500e20d540fb8e2305be18de8c18e1c86ab17e412f82c3047e1e1441b8637212621fc3e2877f0f420e1417b42358586019c11a874b216a07c40fb8813051e388c338835506c618ec1af8fa499e717e468b8cf28fd3097c0de87e9092634a4697d3111c3934a624280710bf2097c9818e2303ee3ef481f90d705221cbc70f84491c5649248e18d748fd3030c7188d091c5a1fa46978d291c5134be0e481c11c6a153470d47e9873a1214223863b093a47dc40987e89a5338c46848e2d1a52386c0df81c31a5b38642828e349a5317e4061854d1c6a0d8c7118fbd0f0a1fac693c57b0941345e000800b217d1d0e04e84690e85345670c931722c534466768e269a17098c70f4d098bee0ffc23583e121f61f9ca854d079c66100c71b4d059c4e34060c68cfd9aea33be2028e3299db38748da818b0242386c0e08e292a6e4c52674c50519cf1c2471a4ce5831a389a671c5ff071a11e41f14ce1a5964b9c7d14cdfa5364c849ca85290a46299266dc70d0d964c1266cc5210a4e319a47bc8f715cd335e10c9663042e2e7c5d392691729335627e85032139334e77f8dab02f23ac2668c17902f639b2667d1e328bd3336269850e93870dc44e14ccb88da1262664c0c1229d331e60b813d1701330e5908b250a322caa65dd62d2c5d32ae28486b695e355d496d4aef82d206721d7c16f276d05860b08133026a2c020b0ca1b027a2852060c0c102c232ac6528dc1018232bc0b0c1610d860ebc1a9819519d229fe1568d20875f354c1d7816182c21b1c17d91e52c92063c68d49f1875e354a4e7c3e92bc924b6027814c8b031b148cb4459995605ac6c842cd803e0fc20f7cd33055a33aa060c0c10d8611641a981ef00e6058436382cd0b02343c0cc4581830e33a2166c0c10d8611641a5835300e604b4b5640c18d8611641a981ef0552027c0b086a905f6062c06081e1059a40f225dc09b1b390b3638086fb0d4e06bc2c0941f1259030622c86c306a6062c0c8834b063607bc15482cd051e030467f8cef19ca07d4a3081bd039e4cbc67a875321f2517a060c4590d860d4c0c5834b063605cc0f782a9059a0a3c1568d451a1a07d408680c102ae1d4c87c9461039e517c6ab445983de027c16681610d8e0bec17c8d1b1a1e116465891af1a1207a425d84b30b1a05d401e87010df635446a985ab09324c9423580711a9d12ee2c68175007a119c2558d510932354a22cc1731a3607bc04f82cd007a0bec17c8459233207346a984671a7a07aa22cc6c702c207bc6878073033907be0f78cd108b233141568cdc88b31b0c89a8cc883df07bc07884bb199e0bec361817306a61b1c6d08149196205d468d81cd1a1107be36186c703de05cc1a981491a0d07be25d8703059a084415d80a30d861b1c17d81ef06a627c40a48cb083df12ec16681610d8e0a3c0f7814d00ba347436286c30d8e) (q (ReplayFast.packedGroup 6 0x9427f0c2691c6d3a1e22980cf003633920fdcd3d1d0607ec71a847b1b3a33f47438fc99c6e3c7e20d8e329d0f3a1c71b41fb9fc23a0c6ce8cfd00ce048470d809905a61f542828e2d19de07ea67ec45301c6033c0908e1b05a6008c01480b90386070471a8e1d1c524054025932905c638e46ba8e251c4209742828e2d19de516241acd6728b235d2229c1bd08a638a40b683808f1f194471b44538242386c0858cfd206a1da4229848f091242a471a4453a06a1da467e900b0242386c1b988351c4204940918029005e33143c785f5246a38b471b86511e3e114c7114f1f83820b4c085803103ee350c7de81a508e21df42998e2f21f2111c31d827a8ca306f412f82611c4a37346ba44539f921944229478f806233f482f900b0242386c41a8e21024604940148023037a039478f868100ce331431d85070d6e19443c7505f99fa402c0908e1b106a38840188123024a00a401181bd01ca3c7c81a8769021638d482f90a9a7ca38ba82fce1b20be111c2a9c56d0aa5417e033863b0ca61e3e3c78e229e3f331482f8e3508ee11cc7168e2f19573c7c655505f8a0a38b481fc46b1a5d40d667e900b0242386c0e088351c42019c04c82d3004600a40de918b08ce039481a8e35207e11ac2828e2ca07f33f40908e1b0382026416988351c42019c805918b0052008c0de84671a5e039281ac46d1a5d402e0118029037a039c6d480e5090638c267ec023005206f471c8cfd01ce36a40728e310902339a67ece390242386c0e088351c42019c04c82d31fc21f5487d816519d238b467193391c560fccafc8cfc9fc3048c090847b08f238d48248e2c9f934fd414648359aba20d2688c60b0c261ada390ccc51e5638e423c85f5013238dc2038d110e413ea6017824e8c9f00bc984864f2ac920d6017824c85a720d415f802f049a20d47d48e3905a635ba7e0c15f205e522a7ddc8651c313ea601482bf004620d4018801b005e331492784d7049e3cae30492b09b834fd4783836e906b38841678e2905863894014883500464ca470e48359c420b4471c84891c5e12347168393091e38d40118dc11c620b2471182cf1c52031408583631c364f943b390fb1ace20d26e0c2d11c7206f42418dc09e3f1224327933699db0724676832b1c51332e2c88cca909f17e41688261047e1e143f5884e9e2719047114ef988de11e423a8e311c5a38bc052885292db09744b64ed382e607b2766c2e71d9706f41c04ec185b64442758c8451c4d36e66dc83da9d5b0c7485482429d3f42ec97c4e93883238da739c2611c6d36a60788d9c9a530fd48ff41bd9b3a38dc0de8e2104c238740e681cb039e386470d8e29063a34a46d491310eb240b400290bb0e6a39cc2fa82429d0f09841688cf29d0703bc6ce42f7858e0bda739c07b010203c420984071c6238ac7ff8e2c9b5307340e58e1921b6386a6cec3311ae935ce3438e30837b0cc40de4d6f9aa238a20decd751a5206f2103c41b1c6d06f670e81cf1c52074471a8207037a333a103ce1d039e072c103820506dd339667290d4837b38cc0de8e3503a238720ded6111c5a037c1268477037a05bc70c4d3f9c3e099c71b41bd837a037c127824d2c2217d418d8e2d1c6e0574201875b0fb60f82694ce1d039a4c5a693c00d1c460f8c2fa934c9633593404d8e2290870c6c126435580e200840729303057e0b8c16c8e231c42389404d81f71ce608fc07793fd0f0a0d54421841923ee38c43208d291c5d213e168826108ce122c23f84851c6a38c4717841901e2349c3a1463581e21d1a25dce491c49004618d807300d211ac07880110e5e1ccc3e890d70976213c70c82411c420ca49a68e290c6a388a120c40704c217ec120484f80e6004439787d10976124c20383d9065a388421682612bb1004620080f102e6597c041965d1c4a098470f8e2103fa42b419680111c3112ee2358d750bea4552008c0f105ae0ffc010806f02e611ac18d8329065e0c941278e290bea07149228e2b0976387cb2e872f0fa21d44427801102ad12ee0e28cc51b7a017c115810b054e12ec7114635838a3712198c04b1c39096e081919883e711a41c784368097096c0258e2d03e638dc010806b1ade38c47fe8e2b071a389c8c4900b003a006c42283311632529c31a8e389633092cab543319c4e402c00e8e37009638b46b78e311ffa4624198819503e6593458c825127a636a212dce2704b6012c71681f31c6e008403591891c3e09946ce8e251c620b5cab5404b83e638dc0258e27032a462470f82651c4a2c64197922684b707cc6ae91808097389c71b81f300d603f40258e3503a2008424580e505ca45b40ca809308421a3a025c04b04b5333e3848e38809707cc246804b2c21096e71c81f31d061c2471441f39c4238dc07e8ccf1c7207cc7128d73234e024c86a8e1f07e6014c12d8d3e83e735cc0f98e2d1c6e097c07e809323ae0fcc20f8e1f1a7f0cc49f84ccf9c4238dc07e8ccf1c4a07cc7168d3f1ae6024c8eb841f066217cc6d441f39ae638dc12f8e331ade38c47fe8e2b071a100c2fd82c323ae387c0f991e6999f3884743831b00d638dc01082db01fa41ac343828f1c6235bc716848d1a7e4ca46e691991c4638a40e58e1903ee333a743c06b1c6e008416d91811c3241ac343828f1c6235bc716848d1a7e4ca46e68e231c52) (ReplayFast.packedGroup 6 0xa40de80e71b520394718848108fa38d44328e2e824b11fc7184005866235d40ad85f5000a048c70c82d3004600a40928e21063a38a411a80b9038e06fc0aa8e351c3a386c24583632652388c71281f704ba08fc86b872f06f508d60928e21066235d473980310052008c00d81231c32001418e8e2905a6056c2fa8245066235d41a181bd046a389492788531c6236a46a18e2306c639e211ac15b046a181c30680310036008c014802f198a2b1211ac2d31d0609140ad85f5066235d412e8d431c46048c70c8005063a38a471c8235013235021a1c2d905be38947118e8304ba350a092c005063600bc894964d049a389471182e31d06049471442459b3a048c1229317068509162338005063600a401781bd048a033c71b826904c238948b68e20848b09341224343868602f41bdcfc901050d0e06181231c32042c8a441fb824638640118029037a1c820adc1231c32042c018815b07e20d0c71884211aea4c5c0fd80c3017a0564860864e83f700c40ad83f1068638c42108d75083a38ac01f8123262e38dc1f98e190216008c01481bd06f638d40e3815903f640b407380ef0e6a0394712808105ae0984710437b868638c40ad8005024638640118029037a0dec7128721a406041c714916d063a38821bdc03102b60fc41a18e31084235d471b81231c32008c01481bd1d0609a40fd81c51c3a38a4988901506aa38e21a1c03102b60fc40918e19004600a41988d75262e0d0c06181c51c3a38a4994837b1c490e8e6d4849c86f735d46d483f31c6e4534b2f43438062056c09183311aea4c5c6d483f107e63864169810b02b207ec91f902d1c5e1cd41d18083048b39cc71041fb8062056c1f883f302463864169810b03f60564865902d0002253a0fdc123262d056e002831b02463864169810b005e038c06884670916121423f82551c6a38bc7188e21038e02746d4831d1c52389c8658173262a3872002c1231c320b4c085800508ce122c242847f1c6a38bc71881c7013a36a4874400580360d0c0028e3102b653cc6ba415b83f6389474181231c664c5c0ad902d0e6a38dc20d965e83f70014718803106860fc40118029037a07ec0838ec122e63972002c03106860fc42fa812305a636a471983311aea1c840ad9317082e38943ac902d06f642ec39a8e2100fa001412247219c66048c0ad902d262e105c39a87908687048c1f98343205a1cd41988d750e4238841bd8e25262e1e423dac76b1c551e46741965f1c6d193e20e93171c6e430c71543a3824600bc662846f08da38e471a93090c9e0c2c3f483a302550dee01781bd03f60b5c1bd4721866235d41a1902d0e6a1d6485d83f305a61d5c3908e25017a07ea390c3f305a639cc390807e8eaf09744b68721800a08f21a1ce1d009635d40adc1231c32042c98b815a83f7048c70c806505a6042c01881fb05b60b5c16c82d51c7238847148e23038a026c1a187d51b5238c43908e370bf24be485d84210eb235d498b923a8e430fc42fa93dd04f31d5c97c41fb804600a40de81fa824b00a40de81251c4a09e47108275086739248b6437b9df238e4308824e84f309d40918e19063a07dc0928e25038a026c03282d30216008c01481bd06861e443ea827b0cda38e416d81fb9c920392092c1231c32071404d806505a6042c0fd8e2f024a388418e83430faa11a42398e1d1c62494c71a4125824a09d6245848d199e38d2092ccc5024a386c09381291a2207ec717809b006200bc1f88ce507e611d413a8e3906364c220fdc1251c3604a4093809b006200bc662848503f6388468883f119ca0fcc3908275824638640e282d302164f743a98759205a43e43db873506f638740258d7504ea09ec13c800505de01fa13ac63b0cda4b7c71c41fb824638640e282d3021607dc18e83430f221ed413a837b05de42dc3c0902d27b904960918e19038a0dcc138810b024a069429981fb1c4210cc71790450c7634f481544338216048c70c81c5024a0694169809b0a6607ec710831d03ee43a44378433223d114e24584851c6a14e471741fb81360b4c0918e19038a019413881a308a6462c816933f102600bc0fd8e3919ca17d430593011c5e19043384ce5824638640e28cab85a6042c01790e90e430c6c12841fb85ca18440fd4453824600bc2299309061639e2229ce3908f611d471a8e2f26021acc8244125824638640e282710136019416980310ece1da4399875523160494710845305ca38e42378e310e423ffc7fb8e2b0efb35d43b5d2491c6d1c861728e5c88a7119c0918e19004600a401781bd01ca07ec3088e3908de34ba0fdc255063621ba092c76b0f6e1e4c3b3877f03ee0c74a2f823d05de46fa091c2d3021600c466281210246049470d809908a633f40fd8e3905b60b947128e211d06019c3908e2d0a0a38d46558e2f27ca11cc868472188a607ec71c82e51c421c841708e2303ee0b4c00d80cf05b638943be8777047d1df612e8ce51ae91c8622981fb1c720b9471080670242386c1708e2303ee0b6c7128e8319fa038c04c82d3021600c43be877f21f21d943ea827b034a11c431d872083f7114c0fd8e2502420b6416a812306dd1c8629984471c5d07ee0928123005e33140fd8e210e4238b4688816d04a11c860fd8e211d063a1c6ba8fe11c4e048470d8123024a0b4c017832d0e42))) (q (q (ReplayFast.packedGroup 6 0x841988d75037a0b4405d917301ca388c13c82d91f7a38a486b872f0eb238b423c82448eb30cc46ba8dd7066235d43a1c08319d24c5a05dc2d100420cc46ba81bd01c6119c05d82451c5a214c24584851c6238d471784190e86213c0e181c903ee386c1bd8e28848b101c38d40bb866235d400281bd0172091405d87d902e642ec8fc8170848300841988d75037a042c16d8e3101ca36a4233848d0912123c7168e2f1c6a456c04e87d921f642ec3ac879124a200f470f9349048238823c8c3311aea09841338e212692387a3acc1bd0042042c71883311aea1224717848d1c5a456c3ed87390fb242ec87d809d091e38d423384191b520b6c1208e210c1e1d2c390807c8e970cc46ba8005198a000c01f803d1c56387c85681fd1b7a0c6c19a8fba84830cc46ba81bd266209048f58e288ce3014c86a42cd811e4bb4166465188d60fd48e9463785d638e42448e2f091e38d46b38393013a01a46d4846703fa081470f8e230582434c219874a8c1b3894741848d090a38e4717824f03fa081470f8e2304ca4c3a219c1c70392393a1f1c15d1c6a11b46d493491c3e00f471b841904ce01fc39c87eb09421644719415d837a122c0ae82d71c924f2a0aece33082e3314712850519aa386498b87910e5e1d44128824f06360b8c0ae81c51c5107ee0de843283e300140f88e19108a38720f8c72f0f1a07c47148751038a50b407380cf03f609547238d2e83e3033c99e8e1f065209547e681f11c0a388a1f0c03d01ce01fc70e8263020638921eec25d05863a0c00281bd0e661dfc041875702e64c5c18d817085bf3a0c25042d39c32071468a425b8b8617c205dce1d1b8600847418e251b5238c40de807304f2214c716840701ce01b47608e390bee461470e825b000a05c481b86e10a16129c358861514b902e698b8e1900423a0c7128da91c6206f4039827910a638b420380bd017202ec1698e35230a12040378e210ca217ec6ed8dd907b90b4e98b8e1900423a0c7128da91c6206f4039827910a638b420380bd01720b4c12283e100de17ec71042d3880e1f5c3ed902d0e7205746ca831b0006356a13ccd751d06389416d82d705aa38e47108e230bf209847de87850fb609e47168407267109e66ba8e831c4a0b6c71c82d91c5233a470c93171d06389416b8e2105b238a413082db1c7217e405c8eac848b06f40738da91c6200847418e251d8238e442980e51c5a11f40aa83931c5d07ee0318fcd1d7e388c70f809b059600f4859415b8fa2522a0aac40725dd048e0de806f0e6e1e8c3978063004203948b682e505c6389471c8e291d0609a4930837905ed042e0838ec08097516c7144005800a38b40ad8e1b009611dc238846b1c6a38bc718854d1ff63872025c023005206f40aa8e350216048c71c848f01ca34bc70e80051c5a09e47108d670052008c0918e3902aa38d4b008e2503f6012c6ba8777210507ee0918e3904f238840aa8e35004600a470e804b2c0235d412e8e24824738740fd810b02aa38d4011815b1c36048c71291a31c6209e471082d3000a38b42ff802900964c946b38d75090e459c99c82591c5e1f6470f8813054e3c4c33841fb8216055471a802302b6386c0918e25234638c40028e2d04f2388412282d31c3a012c41a4123800a38b413c8e2102aa38d408580230052387402591831aea34d4718410b84f238840028e2d02463864169810b07c638e42ff8e711c520b6416f8e251c4634f469c8fbd1c621e143ed933b19c638bc0afc4491c55042e07182791c42055471a80051c5a048c70c810b017236a47418e311c4a07ec16d82d502be38e471187590bfe3a7a1f1c2791c42048c70c82d302160b9c1708e291c46071418e917e84f338740258d7507c617d40918e1900ca09e416b8e251d060b4c16e8e2301360b8c71481c50faa43ec0028ded1c590f8e13c82d71c4a3a0c0918e1905c638a40e282dd1c46026c655427984f2001471681231c32042c01783311aea10047d485f507c21f5c816824d06364f746b7427982aa38d401180290c6e38c2122c023005206f40738da901ca12047184155805e0914710827905c6210c1228e2104f20b8c0918e19038e056c70d82d302160554874809b06f70d8c7114155805e055213cc2451c4200bc13c837b1d06389416b815582aa17d4127437b9c520dec0028e2d0216048c70c8279200e1d6c3ed8755048a38840e3815b1c36049c03282d3005e43a46e2800d1c460f8c16e85f525b609521bdc0051c5a042c0918e1904f2401c3ad87db0eaa091471081c700ca0b4c1bd90e91b8a349a1bdc15b1c3604a46628e831c4a0b5c70385f502a909e61228e210636048c002857502b6386c094802f28560942122c1231c32091418e860d1c5109161bd8e25000a38b41228e390bfe09e40918e19038e0b4c08581551cda43a2306c37b1c4a001471682451c7217fc13c81bd23d509e60918e1902160b5416c8e231c520c7413c9006848b0914306472182e6193e8b88e1c848b056c70d80310136027471182451c5d18361bd8e2505b6402c0918e19038e0b4c08590e906360c747668e2886f70dec6ce42358bfe34f411a437b9d06048c70c81c7000a38b4169825d06871ddc11a42458912194c0d68446846b498cb2083e282b7048c0d195e1000a589a0aac0051c5a048c70c810b0046) (ReplayFast.packedGroup 6 0x7ec71881551c5a01c400881bd048a09d41f8930301ca38a4170849e84eb1dfc1988d7500c60044741807b0246388416181551c5a1214717809d0e8a1d9412e80e303ee388c0de82751c520e0418d8363047a386c0078453034909d60aa82751c5907de0fd8e3100f6055471680110246388416183311aea09747418063013607dc6a1933f0faa17d43c98733048638ac1ca824519f64fa47178e390c8209ea122c3311aea00440918e2107e60f72121c03f081a36420fdc07b02aa38b403880110246388416183311aea09747418063037a11fc0fd8e37004203941708e230136090c3ea8d430e6617d49248fff1c55090e0fd81551c5a01c423f81bd1c6e008407282e7048507ee71b81fb1c5e027471c81551c5a11fc03d80110246388416183311aea09747418063037a17e41aa8e290486498426383750f3a0bda121ce29048307140e48d2c83f738e403d81551c5a00440918e2105860cc46ba825d1d0607ec714824119f60fcc71b82d319e614140e48e34848317d409181551c5a004471c81fb1c5201ec71082c3066235d412e8e831ce238642828e331c6a072471b841b19e508d600281bd02e605c41938e2683f70554716847f00f60cc46ba80110246388412e81bd02b70d5471b407b82aa38b403880110246388416183311aea097474181bd08ce056c16993171c524c0c71181fb1c6208d41208e391ffe38ac01f807b0e5e38dc86b85f91f7907ee0fd8e350022048c71082c31d060cc46ba825d02b60b4c71481551c5a01c423784691c7238bc0529014848306f40aa8e2d00e208d42338011024638841618e83066235d412e815b05a638a49818e5c846b07ec71a8011024638841618e83066235d412e815b05a638a40aa8e2d00e234c20fdc011024638841618e83066235d412e815b05a638a40aa8e2d00e206f4236847b08e638c471c8e2f05ce43c20adc1551c5a01c41988d750022048c710825d000a06f4662815b02e20c6c28085051c6638d4236847b08e638c471c8e2f1c6e345c1ce90f108360b8471190b721ae1cbc4b69249006e38acaba8c611ffd056e713818b1c3905560ad80c302a9056e1988d7500223a0c0918e21058609743bb82451c6d05560ad806d03f611c40aa8e2e83f700440918e2105860cc46ba825d1d060d0a0aac1551c620cc46ba81bd21e233bc00881231c420b0c1988d7504ba3a0ca2c8e391c6e0b842fd8e231f7a1e1486b87db0e5e0f7c003896c82b70f6400881231c420b0c1988d7504ba3a0c70c815b0bea07ec71c8e370042101c12284771c6a08d4714901502a650ba11ac25d063a090c3c090d7205a1cbc9ee800312d907ee00881231c420b0c74181fa82b700440918e2105863a0c0ad8e3903f711e411a415b82aa38c400881231c420cc46ba825d1d060bac0de8e370bf6101c70e815b1c463ef486b872f262e020a0add67113021a0c8e241558022048c71082c3066235d412e8e83080211ac3bb871a8247055417280112aaa12bc0aa82dd1c460b9471c80111d060cc46ba8e3704d2048c70f82771c9619043d08e2f0e6611249248e2a824700440aa82e51c7238dc1988d7504d20b74037800503fa048cb118e2b0826056c70e9253004d056e7628cfb159e17dc716412383fa00441988d7504d2055416e8e2305ca38e415f80e301aa01bc0028e2f0c82048c9248e2b00be00d41ca839b1c5a197c2038ad082ab01bc0de81551c6243c471781fb02b638b20fdc1551c6201bc0de847f03f5056e0aa8e3100de06f40ad8e35090207ee68b80e482b70554718806f1c6e00441988d75037a008407284831c7217dc163886b024b0494713415580de004417583311aea06f471b802104d2106407281550c1a38b46848e390c6e123c24482551c6a38bc18d84331b6e3f04a4580030fb61ce405c41559c6e004424982eb02aa38b4308868e82ab17d423383311aea10640088e83037a342471c84891c5e456c87d87db0fce1ce46b4965f0b1a3b4c70e40119c4a004471b412599da071c70c40bb85aa4f3205cc4011b2100461988d75004200442fa8791017238840fd93490fb2387c01e80bb1c5a17dc2038e3900fe1224397815b1c5d02ee1988d7507c6049205cc011004206f42fc85fb1c7238b416d91c680230cc46ba80bb00de388413088d3017602e400881bd0c9d004636f807100de24a403683410c3238b41988d75002235ca05cc0bb0172036c76540b9866235d40378e2104c201b405c8e29059e0b4a05dc021066235d400281bd198a090405d826104ce388470f8e2722da42b40fe832f065a44dc2338325017236f471581551c5a1c8492241559c5238e42458ce68177090471c8021066235d40de82d102aa388430c80bb22e60394711827905b23ef471490d70e5e1d0c1988f1f1ae9055616882411c7200841988d75000a06f48b683ef1c5a4e5c20386511c6211f42408e2f1c6a0e4c0aa87db0e721d2c8568e1f007a1d6404080b902e605c23a5c3311aea0e4c0aa87db0e72101c01081bd0dbe1d2c39080808ca30cc46ba8407004200146628da90eb2387c85681fd0dbe36f47158651007e1f6c39c8d9085a300841988d75037a0b4471081fb05ae4d2470f87d90eb238b442983e31c611f661988d75000a02e47588e1c8f6f42741274759866235d4203803d08ce4932168c2411c72)) (q (ReplayFast.packedGroup 6 0x11cc98644bb834615d429c85591459127e8c9959906cd11f6389909e88f3046c0e581ae88cf07a477f44538aee205a219c65d08a20aea193c21d064e0c621f1c5d102b50f86028809087bf0a1446543dd8ae6278a1d1c7171fc90dee38b92a884cf19849b1425984ce3da47a382591c2d099e4b78dd104ce3cc20b3c167060e41b21aac67311990d0e33b91fc86630f4427b432f8dfa1192193d3830bc90c7626a83ed0a210bde2e583ed0c290b9619282492afe36f216fc0791bdd0b6e2328461072e111a169c0311ddd0b4609a813317210a56052806f05ca51ea13dca772d1909e60528487264500260048e611cae0a4472f4277895a402213ac1cb2c8d0916afe82451cde05ec6c9424582f205dc6c04243a94e1962120ce111c2a1c246fb412580de049211fc301271108d626594fe844b0f0c96a4207a046315a0fdc375259507de15e83a904224c6a0f8d50d0bf906f6142865c82bf00d40aec5d10516056e221865c82af02cc06780fb20ae0a320aac5670aca31b2091c6fd08ba21dc231407f8d7e54fa03dc6c92b3d012e23681c90fb900461739326801f046c0d7400980123dac14a8f3880130a5c1498f34800f117c822856d08c9001666f8ea2800710f492340019c3a000400881031c4a0b1471482c11c460b1c71c82c31c4203141988d750006380439740038022040c71280031c5a00041628e29058638841128de6800700041628e290582388c1638e39058638846a88fe28003001c00880e7066235d4000800900063874988846d08de001471a8e391c420b4c0254003824638941988d7504ba38840918e2500020cc46ba80031a1500260088e4900020c6c0048e210186001c70c801101ce0cc46ba8e2504ba4c5c3c14009802234bc002c0051c5a0cc46ba846d08de38d471c861102b9001681f8010800707f400880cf066235d412780031fc23892001c011019e06f40838ef91c6238e423586111c59000600080051c42000c6a883311aea42bc69f4003800a3884000800302e6389c19483488007000c004872f0f1a001c70c81bf1c3600040028e21024638941b18e231bce07d4702400380020014710800f000e386400880e7066235d403190b3000600f48758e1f063601ea007c09b0132003a002c007066235d498b8004801f0dec70d4005800a002439c87eb0022387498883a30022387498883311d2635d2004c0111c3a4c4407383311aea3a4c04140058022034406780c90f1d000600884bb00020cc46ba800504c609740aa8e1f03fa3882002c01101ce0cc46ba8063000e386471481c5000a1f543bf87550012388418e8157001e4f72004c001066235d4004803d1c3e01ee0fe80110017033c12640098002001c70c8e29038a0cc46ba80630022039c00287dd0e5e033c70e9311289a01fc70f4005800238a40038e190022033c0658005013602740058e231c5e002470f81ff2c4638ac0aa807b0e5e435c0ab944d1c41055e18e823c82ab004406783311aea09741268e2080f700441988d75048634ba004c001000e386471483311aea098c0048e21063a22da004cb19000338a4008807b1c4205540ab8e2b1a5e001404d8e23040a027471780110196588c70f800900020c6c0038e190246389403f872f0ea24f7203fc3311aea098c00880e71d2601fa0abc0110976055400480071c3207140088d2f05d60c6c0038e1900220cc46ba8493081a04240ad875102ae05cc0af87390fd635a42c681e882bf0cc43be415b866235d4397876a82ab001c70c81c50022039c1988d7500c61f74397815b024605543da8e2482b734bc0084155800e38640e283311aea004407380cb0192001466281231c4a389c192832f024a387c01e82631d261d1a092c1fd1b79048e724801080f7001c11b8d88800f00447248e33066235d410380071c5a141471a8e33066235d4712807b1c42004407383dd0fce048c718846d0b221282091c011020a3872003ce2500f6388416183311aea0974003872f0fa2435c6838777047e004c1ef4007866235d4712807b1c42097400880e7000a06f4003817102e634140414007866235d4712807b1c42097400880e7019603240028cc506361b840038e3509fe38cc20283e100fe020c70f803f046a40846de8e2a800f0b0c1988d7504ba004423b8e1d2622359c05c8757000e48bc3c2407b800a06f403d8d5d02e101ee00880cf198a05ac03d8e2d0a0214249f3407b82d605cc712801101ce033c1988d7500f61cbcb2c8d5880f705ac0b98e250022039c06783311aea00143e88e27108a3404a2681092916387c71782632cb207c42fa93c902bd00460aa8e2d03ee004424581251c6900461208e2903ee01ec0aa8e2d00e20cc46ba80110246388412e81bd03f638640df81c71c3638d4050901502b638e20fdc1fb1c6201ec0aa8e2d0246388400883311aea14147198e35082e16441ee87e705bd09060fb8155048238b20fbc1fb1c6201ec0aa8e2d00e200440918e2105860cc46ba825d1d0600140de81f71c460914715803f081a090c3a3872f013a002c86b8e2f047a121418d93031c520c747138e19236a3872122c1f71c46028c0fd8e3100f6055471680710022048c71082c3066235d47418063037a0e5412287d5013a38bc242930301ca38a41708e39093e048c7108de3111109160fb8e230146) (ReplayFast.packedGroup 6 0x58443478f6b26913eb66b484f6876b139402483b49ee31adc26dc4db1ee13ea63a484d529793dc626c80349ed7014411885c12ca13da628984d30b153d1e02890d5019e4cf479a81fd1e8e1824b284f479e8e592c02890d5019e3ce499e4f4780a24354067933d1e6a07f430596509e7307f482082309e6b01440fe83c504611c5608f9242831715a438a84d30de61b642bf818b0a1d3cc60de848924f53c8602b82309e3f174414186589e2705e48ef4f0986e20a1415c4ef98dfe521a777d0112a793b4e05194529d9b2a3454483ad150d39c62dc821d1ce13b2e2e785d11ad13b0636392069d7f3f447ed94e49a4f009c69346419f723dc43208fac9bb337648084eb18a3a14645984ead9e421644791400b8016023a171c06b010a0394171836a9d3f493c4e94cf3877233ca749d02f239d3a465578ab70a322aaa743c7170ae212cc349846101f2382a70bce1705e24e9a741c28513b939e646e8565256939ce35786b30c2d382e2308e0b08b9326ea878b5d0cc6326a738c6250bc939bea7f86b1259139b618591949cc313ac1d485f29cbf1b4472ec5770e1d0c7e18f83849caf4dcc7544e538d7a409216dc70505b5394611a92b8900f14944034e478996391a727c6cf2121391e27996811c8e59ea65ac0a7196924b60b5819b125a00bc26b811d0e925672725c1bb058a1dee78c90f30ef5360e35d8d829c930f149084e47872a565a71dc4cb114e5a046b4839509e538e607e91909c5338a45c58633154538deaba80350ba24f0271ac6cd0c521b9a6f1c0ed1bc538ce42f8e31903a23f2717c5bf28a138b61e2825a9c570d2c0cd4d898e0a1bfc6c485aa9c5318a4ab043af8b0a0eba713c24b0cf654f2712c3852256448270bce170bd9388e0a48d15028935f66688d7c84ff09fc32d4e218062007c0a64e1f8cc2253a700c017004601ac700492d82d6066c49683a49c3b21848904e199c32386e3178633180938667848ac09bb3565c0a9418b8b5e062c0e68dd89c2f4a4411485f29c2b0bc4a354e118dc60d2a702c071085a254a578c0d52aea2bc2700c14d033937b604c853908e6031a578c6e121b22bc2531c0e926d90b461688a63027a28b26f3c47521d1366e0998d9a9bc711a44364ddb8ac206d43b8876d20c641bc8914dd9acd207942d74dd7830201e457247bf870a1ef43df87a710b24a3a6e8c5671202233244fc89f026a04cc5cd4dc3acce2e4a3cdc5670f3536f6b4e86611ca536dea0d83529b63319c3308c6a9b53304c3358c149b3b32546228c969b3704f45244d9382ca054a6c8c57f29bd36262ba88ac859f02c40a242cb859e0b2c7a44d758d5e14426b9c2330d92504a6b7c1a3257535a60a081430069359e933906680230414008486b8da221aa457c6c7115d095e13182569abb03bcb2f4d5b83a2486a6acc46f2a1535462b392809a8715940db4d4184ba4cca694c46b1a510bde36e82f692e303fc4b84d3f8ae6547269ec2032c7534e607496549a6b00e4b374d318dba58d2697c1772c3534b603796189a4f15ac9464d17812e38ea68ac4cb2cf1138633084e09a1701acb044d0987ea366a683c4872b8521ce24788729a0b158c8834d018cc2534a151c665054533f60bb8db099e715b4ac94cef8ae2446a676c55f26b5208e184882299d3159c4e54ce78e26558a0d4c63b035133963169520896302b4258423b8476374a671c0e103d5335635d86c11749333e02d9086998b05140a4805d062d32ae0c989aa98c3394414b8ee09757153480f4ba385c2194c93b46ad8d5a4f7a594c571095a0f1422e4a7795ba18bc638492b92562eac53b8577174615b44958bab165229dc2bb8ba31773134cb524b9989a62e5e0139682911b0d94446924e971b15943f64b298aea29de4958bab28362ee453b85230a322e349008b98963319a492b4a7792562eacb0a929694d34d341b3499da88e3a44897420f8492083a4b7c28106d925b62e092c8929f1aeca46401189060042422d2c509962114952492b9256537a1bdc6c706f524be38b8571257d24ae25985710e2e24ac497969291a70f3c9d8425584aa3f341b348cd827a159c0da48718dba14420b8c87102e10b36210847f020201ac16b9643059a25c400c86dd2652460caf3850e919719843328b2890d716fc335860490cb26743494397899a4dc436392c50afe4a2c91c967902364c4c1cb84490a1a16b48629449060e318467d484fa4ba490a422c5ab25d216ba421c5110232485241ac28b041d205e36d9468902711bca6b47dd867e0d0417187b684ab0b8c12a47db8d7e4a7218fd081063d1f6636787d58d76449a3dac21d0bc51e8626992b68f3b1b048ce449d88d612722f1c6c110821be441487af0bc51e4e3328221104a1e9c2f1d6950bc51e460ad86b12c7d1e3e032806302fd1e0e29392968f0321fc387477f8a464a5a3bec22d228208c23bbd1b30cb91dae423834a8ecb3f7ca7e46858d0a1c1a3acc6b306160c24a3547578cc2550224ac523092a15e482a41578b86056c12d93b303fe015c15581568e970f142f947438c421b348824721a76e4eb40b6931c8e37033c918465f805e00cc84a83d68ca301748fd464f8c9e04d409e8a328c9f29a40998b968c6f01648fd460d88ca15b4223845e8b97170c2f785ed00be44f21edc7d30e620f6c05e807c898f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c1e9828b06b23dc2083c0172c7e06b40af40dd8d6e036e00b91b281b315b438340cb8ac21f9203dc3bd217101d638b90a280e30924a93406f820e45b2036c211121d01ae35a8d7480c304cc84840258ad24a62011c56b25c5005e0118db7002e01c4035952b00f5005e01180cb068e01d4a7e88bd121a005c03a821d12f608443c5806f00da01ac12b85ef0bfa1acc3558981068a18a43668c08802f008c065890d068e53f403a88bd0636005c0128245130218a471a86cd10ae217441287a710620c4c34e82ff06060c1403080d90456037430180db0c090376334866b1d06261a06dc075130201bc2ff876506e64eea06cc0dd01b601c4037806b1e823cbca0585ff0d020962030c075117a18a4486888300e201bc036806b00c2005c012897b046239c47a08dbf1e5e3adc01f838d01b21c743a99006848b01d4038806f0dbe3d14a0385c912f653e431796b9298d032e03a82450196506c4c646c98602393a122c02300e201ac1a586ed085a12e436440cb9c22008e12280cb0046224c900889c912701ac0368245033e01c4036806b0a26494c216402380da01ac011812d033a1374449402390c6032c26e806d004638044554023a62615d4038806d02a61374700807100de008c00b814b1d423a6ca1788a501b317fc2fd9256819701b40358cd301b2032c8ea4245848a01b403888990dc2505244cc8fb00da380412280712d01091603a89390f1601b403588f711320914096939f121923ee036806b1132503c12248f780ea24e4036806b033a04b443194fd0d9e1e2c037806b121a0c048488e7f292e55ca477c56f0b55214ea1986b1256d1e2e03d895300d612e470246578ade4b42320c28b06d9186e2668fd68c270d9435b45458a8a184c64c863118b1184e315862518a915165698af30c462bda225c6b30d5e1ad430d94b7272d08ce25284b704650e46a6a83150d3e268a171c66920f50b3636291471589058e2e381fd0bdd021604282e30202058c135c04f011d058e04282e302020fbc309861102c6002c1c88189059a112c0158019013e0354135444b810a0e441f782e30a8a0404035844b0a9f092c99395e88897021417193d902c60e440c48611059a15143098ccd0c165934980844b0d191516171810103a248221c8c08505c604041f7861102c64f640478019072214140b4916d1a5a3b14346802708971bf42314391810a066a171c6130c221a3c4b8806b01fe0fbc16b808f0032059c07242b793da43fa136c6fb0d1509ae9e9806b031240c496a826b014602940108d8d056e002448288fb11d223bc1d6864084d700d407284d72319077e0509294810b02148dd834a810b0b8c35a89eb003a4374308808503be0d9a042c611010a077e1b88ef8810b0d1c12582e313d6007486e808500324f640c681950326182c308800b02c64f4c11b807307221bf42a282bd05d61a2c42992d509fa077c0d1826b04da2b645648adf0c5a3c8c291857115ad09b61a3826d15322a84553862d0a3a3c8a136c13d1d1a3a243848e7c84d71bf434592d527a6124c2ad9503089615c432b826d0a9e3b8413592b90f0e1e9c41983191b7a18cc317861c8a9f153c3c588f70bba3c4247bcc91161230b23c5c6330c5e312430e917a8a9f4ae410e969d0c665a6a136cf231dca09b495c821d0f163874b4e45458c221bf417e868c87230d1c12586b521ba4f640ca81930c22002c0b193d309f60e442a28f0705fa0da4923854b0862153c76687171e1623dc66b8ed705de300c70d8cc71d2d23de47b8edb1dc61c2477348f791ee318477b48f791ee4ae4110949515b13c2e7928f290e123c2a766c717068e06547668f231e4a3dacade8b3a9d9b0d1c0ca8f391d9a3dae75895789e732a24a668b3e9d9b3b847888ecd04ca3bda2a2d3d902c6002c15e868908c91436643857719210e46353870685c70e4428682e32c9a0c94688450d8c261bfc6889069064a0d2a171c9eb0032063430586110cb2151424290450a1a16243f482e28a8b4f641c889eb003a437400d818d0c26058c688850f064a093406f836b035e1514231439193d6007486e808500324f64305861102c601ac38083911e72196491e4f39a7b21c0c35489eb003a437400d818d0c223ce47838369248e1fbc2864f398e06002c06082bc87231c04354870306ce0b74b2683910aa25704a2a4391890a0e4469649eb8c22023c08080ff0d1d058e0058053083e0e540b1808f012203440c989eb07e1058e20f839502c625c4ac78f39083e058c4b88053001601ac1ca85810c261844b4784cb13d6050484e80352b46028c04f80211b1a0adc00491d112093ce620f95f893d750f42c0c5fd07ad058e029841f011e0e5420f80532d1e01ac06480d12aea0fc4124860b1e69002e035805103fa16040b1808f00160324067933d13d6182c7b583952bd51cb61fc872c9b733ed47e183f51f8d27ae035805103fa16040b1800b011e0324067933d13d618241188f6b077e57aa4f5c05102c6023c067933d03fa3ce4005400d93d600346dc4e43812e02747214fc986e20d9a7e0c6e10a22054c35a8f349f7b1af435f8c729f7315bc27d4f479f9e13e279ad49b2bd5058e79a81fd1e8e3ee47b581fd00a201aca20824f02c608c406a92912ca13ee679a81fd1f7210847ddc1532ca13ee679a81fd084a) (q (ReplayFast.packedGroup 6 0x133c47d8d6907a213ea120c2b51e420ae20f6c45d0c6e118200bc01703da19a430388a10aea1b8cb3d8353097e119a0f6c0170dc6228c0f690812cf507b6303929710c21f1400b88a30dc6420437183531c3207a47808384802f005c2ba860703da19a445041ed860e005c36f8a7710e605ac0f6824094ef1ac427e861483db21c41f7860b03da1ada439d06d0c0e1846371827386a6119a120c0170c0e1b7c4394017860e005c339866920da181c1208611275a1304269929710aa3f6442b87f10d76279c419827309ce51bc2ec90372cfa2e7a139ca771b621984b3e8c5e8483005c33486070dbe1b8c1208d31068909060b5905506a6354c82441ed84da008437d868d199201ba042c2731255005e0f68017066a58c200bc1ed05ee0084669816b2d0e144c042824106520e9400b897b2c55090666992af0d4e07b40b582f70a260214b43824b0c0e1b7c12081991bd61a3c95581031ccd37ae669816b05ee07b428980850dbe181c95786a7048206641259687096e37ac37f8e6783be0da2120c651048137ae70c868d05d644e2120d2550481334e0f682490496181c70c86e300420d4c7ca8d531f2211ec94b958d2b16218419b87c52d0e404475d8ecb038e00dca448deb2286334c22680971ccd37ae37e80371f120274669915308c1334e75d806500421a2425b8f73012603941638deb039e09a40778cd3216507b617b906d0c0e1b7c371802113ea1864777953d07de05ac0b6816f0b9a0d4c01a81ed01ca12dc0568027134a1a2a0f6c0cf03da3bfa698c3731fb9228e38b955e84833ecc120934b1e7d21ce30c8e731145181e371802120da344c36384cb20e2420484a8d3106765a04303909f221e21cc0e8830918c23adc6b480532a99427e36388d5028634b219dc6c7099642541a9833aa12b1844304887102de0cd49df910e8677132c19d934f0ad6235440d9677210f05b40a2508180420bdc843816b2d020fbc840824b0492021471d8d690332261c833508182d6132c36f8021210254f40ee85cd1c7615aca62508785ee132c010835321063fe4438860b0ae61b1cb3b8e1a9ff3092417b84cb004205b401a96770dfa15ac7fc868aa107186473990cca0e341b468984cb0d8e1b7c287850b02da420c838860717d1420e36f83350c161ada838c4cb004254f474685732ced344e37190712d3618bc689433b8dbe0cf419d8505125112fe33d8679004212fc072816f075e144c30886ac897f1c5c8a284bf0d25420673993baa0e318cc316851d15b141b638b802120d916d683585b4a0db12cc7f2cfe529bd419e37e868ca0bf293c3168a46914715d428288a2a0ab1ac42808f44a09348d49d650418b0a162443943878ace0e1a81fc67907d2186281bcb870c5a2e9a81ac1dd01c940ae0b68ed6894f05ac010874907d61ac4a548f450b0a160c12580e5094e0224a06502584923d12811c5270d961e0ca75885f04d241c280bcca9180940561f59680a01731bc6748baea00f0dc4b0950058aca2e1a7fdc4d51cfd36262598d889b3f15dc18086cf0d7657ec7e6943110f2176c6cf4fe590ca3f3a7f1c3a91f0121162b788449fc3159c2b28c349fb715bc2d74fcf8e2e3f3a7eac57529bd3f3e25985710b693f362bb90ce9f8b5934a9e4fc1827a42427d6cbc90a4228e27d4c5670ac230ca7b8c67d0cfe03927b5c2b920423c827a3c30703b6075c79ccdc106893cd6a3c83449e5f1af49b346f584321bd2794c3010e853c462b287d49e1718a46284ef9a78a150277bc8fb09e93b9e2b28bcc9dc7033c8024ee181a203840f2454f842e08645c44017802e153a76dc0171e8d3b4e00b8ed283bf005c0ef4ed7802e3f02766c0171ee1136e00b84da9d97005c79a4eb7802e3eb2750c0171f513a7e00b8eca859b005c1664e3b802e38ea71bc0171c6d333e00b8cce9ad3005c6b44e17802e385a578c01715e13a5e00b8e9e9c2b005c70a4011802e0042432c01710c9223600b888c8eef005c3bb4759802e1d6213cc01704f1197e00b865e85cb005c1724e8d802e3f1273fc0172a011c8600b87208687005c1a14e7d802e588a085c0170215393e00b96ba9c3b005cb5a4e1b802e5022708c0172d61381600b9290958b005c5624e01802e4a0a461c017118536fe00b95249b7b005c8774d8d802e58026bac0172b4534b600b95b28947005c2514cd7802e4c62630c0172ae930fe00b924e9613005c9354aeb802e2baa567c017212927ae00b93a69347005c9da498d802e45ca4c3c0172649260600b930292f7005c9944971802e45ba4a9c01724bd24e600b9014921b005c9014905802e405a072c01701c9129e00b84a6806b005c01a48fb802e3f3a47bc0171fa922f609e8135145122ae06d927a8d2f4d4c34b9084914b215c3d38e409133382c44c80b2913b15c425994df0b6a10e407b93e31c16226600f901e912719943308b369107236452d478b90ae52ea3b2c62f0c422b3a38ec0170b86110c32e828b0e3a136c1e992108e3b005c22185c30cba0a2cb1f85ff04660d741e983bf2d61041e1e881068467005cb1f81ab256e110c2b6967520ae12dc11983430512196a2ffc0172c7e06b495b844306c61ddc32d9015096e02b422d4259850a30fc0de425787aa4f5c27c415f802e47d42e180d902be055a122c56d0886056c1b1855482bf) (ReplayFast.packedGroup 6 0xc842fe82110c7e147428c8f0f000e1b8c7a18c0325722b2c18091ef2a9e2aae12f881f8f4a1ec4828463f9a260c842fe821127620ea478780070c7e18cc7f086cb252e30e442b869f0f4e0c4c5b994fb16c918fe00385670d964a5c61c88570d3e1e9c1898a9729f62a52190c63f1a2617f410880070dba2aac5ff8bc918762cb45c194ed0642198c40f857502a233347d44aab955618fc319852320da2b5a555cd130bfa18fc9d8805f0b820844003822b03fa54f433487150c662ffc75f8bc88e2b2a6c4878aaa8cf317f49d8805f0b821b1436e8f908c7f344c2fe82110c7e41b428e86e3294655f495c86632a5d18fe0108d130bfa4ec402f85c10d8a213c92e913d295e429c11581fd2a7a19e431f8f730d2f134c73f463f8cf2008468986e3000e0d2c2fe93b100be0ea436286dd1cfe50142698501088e279c38a8ea31eda3e2434b863f14693e565e4954f17053e461cc8ac49ee70efc2238e869e7f1c5c8b44d139a263cfc70c94fb1e8b001c5588633179d3cfe003862d0c5e2a645548ac915a20c0433085489a2741b46894f399d1a185a790c007155218b45584f0b815e1182780c5670aca2e4a305d27d078a17143054c2989ae30a277fc4db0aa13bbe1838fe89d7754ec2ba96529ce70f142568b292422399e8228424900300cc4004e078bd63b2a400c031003e20022d5c56f091e16aa692c11902363ce2672cc2902890ebe26583ae99c712cc80982b30745001e836800698eb1b142e1956484874d3412142d5851a0b549964801804218464f58e050bd909ee12794a71001005e308801184f618a40088c750a4e281a008c5192a45001e00b80070021320e07c95c498eb31a43148ad698734a8c273460b88be18348b38f1a891b02cc86395c4800f12341e29211095e10bc21291bd000d123693e86ab0d620f1490884af0e96520401087590d8a10bc212800b0c1631d400382b10d1e1234acc4c298dc257c257acc4b1872272c5c54ae388ae1a3a139cc6127810046008827294f70efc2f642738dc6005c11a8cdf04e529a630694c108bd1c560ce8e390335004600b8235002e00440b589f50bda0efc1e9802118c2005c0b589f50bde1b8436295ab0e2a15d4acb94b31dae0dcc0b183448e2b05acaab92af01a2038438a919103d606624fac5c51bb10fbe16b8e0685cb12dc25280e485b7034467140118dc6005c9d885fd00be00841df8c610022170436f86c500424ea4ab2812520aa54ca008c021276217f402f83bf18c21b142e08d2d079e1b7c1f7816b05ca00449d495651d961c5409294cb044e01c44fa867b14d206640478725019a0b6c9024a69839e51848f492048023008436293b10bfa170402f83bf18c20b940b583cf1ffa4ea4765871500e200440cc42e582d61b7c95682e5068927ce38b88a3096627cc7434a678a4e41d443087c510be2074571495d94ea1464533495189b61562467c5db0f511e0e17591ca8caf0c1c534457b850a0dcc7e4426d804209b46f58343018248320bfc8ef10ca195a00bd06d002d04be0108d24802f005c4ae8c290636254453d89291522233c31488890f0621843e2885f103a1d8484d8389204615ec2bc826905da0bcc09790e902fd233e00b8951125225746148a7b15223394467878310be1d843c788610f8a20743658ae38aca426c2cd94eb070a15ec2bc80f306ee4562534ca692775257600b895115ea18a449486cb0eca1b840b58ae312ba48046374af5802e254449486cb002e1d94370816b24022b8c4ae8ad892a3005c310862f15860c1c3b28ae90c5e18842b28e6712a2198457a82852a5a218464192969ccf320ca394d2592e21a4a641d201160d2b8e2ba8577199a2b8c3148c82985330a4310862f15d2149c5074c2994f6149c4944a8f8a322a3cb224b078c4218bc574851915b52a46614862915812a3e3148ad8925324a45734a7b941a18a453d4a77960e2cfc6748b5092a318843178665151d24a63148c8c90e309ec314862119b228323b2cce50eca33947858acc8c13066c0cf804f29e50fbe33c83ef0c290cee3308a90866b19cc3454017866a005c371802107d64054265835310e24a840b786090cf219ec0728873281a03f432b833a8c13132c95083eb10e240548418eed1ff212e43044873895212f407243e985d6090219ac01707d20cd2305c33d031a0d12253c3c70162117a1f4c6df00420fac0b584a729521d240a984d709a629dc7a2910f0492074475080872a9a34942154335802e1b7c19a84a90cf20fa481f86090c290cd6305801707d621cc35a833510e121ce00b83eb0c1621cc83686df1252254430a8e670dbe1b8c1a9833f269e134c4384e67849600840b784ff01ca399c07f940c92a3182c4948609002d24a600b860b049621cc36f86e3004212f4072816f03ba2542305c8730dbe005c371802107d618647a289290cf6410407284bd2a660fac010816d1c7e3a32304c60b0c1210b471f90470d1d34c61be837f01c9334e19e834106fa487a439c01707d621cca4c89ce90e7005c1f586df19a621cc35a83350a2921ce6698249002e34c4304824b10e5399e7958deb8df61a4a439c3eb00424a8428986a702de3b2c43980e49a63005c1f5931e99a7005c1f594991e8921ce25e8e3e8c6f2a5c3178b7a8c0f15cc25f84f509e60ef46b444bf8ae6))) (q (ReplayFast.packedGroup 6 0x14a42c98b87157e4dfa721c5270d9e1b9c42b87a7104a132c45384f3025a0ea49bf93b9174d344e42b87a71a25364e6388add171b0874aa74aaf82660c6413181808e9b1bac42c86bb171a4494190874d1b262aba3a6c5bb0cc208743a64e2998ae2aea70ed6671455384642b88251fc64ee2700d01f004d372e37183511b7f00447c94d938aca4492542ca85130a086457e49299f020ea49dc892924020e5a6adcb792aa22c9251ec317147923be25692a50dfe496c6ab88ee971b2e345b54d3f8cc65652689d381125505a6014816893eb17044fa476586fe3d1a2a2c7650a89197e015865e959f29ec5674bc9875e2f22038c5cd00e13416259900884b30dc412c4ce3820a356a53dc5c514f5323e04c8e4296cf1aec7de4af5899e34fa443c6c1110d2ba635e87ec95b7018c859488d8aca54b2409c35b1119114e2ae8452897710c425d42c7858e204a556c09f1c9d08fe367823e8cbf007432f4aa39b96384254dc0211b7d2a46082961e8e4702743914a3fa4ce58824fcc9f92af117863308d048b7b499c70043ab875616f42f049f9aafa3ac42918b3c93e7007c058805d24791a5e9ac8696939f159463549cb8ace15845eb49298ac22f9247bcbdb0ac62fb2465d66717b5210e1f586dd0996210c96a48118ade2fda33dc827283250da2abc6ff056912f654f8519153512c646585190a4e28ea254cb6b0a322d9a244c56724e90cee2b58592864315945f642cf97da2f6c4e58b6c84db31c46748c8e849b0f0c2b990a1044a27e426784d1059e48f2008cd13002104be1e485f2817707548a540178d9e1b345fa401186760c8400380210022033c06680d1097a04bc37e8381096202bc232846107723874223401186760c840088021049a02ec8368017151e385c93e83e71b2502ee003801101c60cec19080e109520e04136874b078a49f43598fc901760aac78d845e84db0044070833b064212a4126826d0d96155c40880750912338a126c0070022038c190903f049a17344e7455789521b2c83a88551fb2215c4018a9123961a4c34786fd0cd2122475f8af524822ab2233c1ab03b2155435a95c083b306ac2ab41a792e20a9c4e1416986e200c400d8e01161209f40d380e480230c840b494811252076400386e3069e5204008846683b30c8419d802102d2385c0b28371000e5204371830f03b207ac4e9811b1c550766187816509ae037c0d395c10d022ba4808868f220617ba0b4c33b064205a44f9800706e20fac33d81d908971aa422541d98dba57044e1828111ee14540ec95a506d105a619d83710642001c371834b02d227ce3658811125312e438b8b6e90232a440038a8f20ea21547ec87b1102218a43108e29156120464948a8f201618bc55193f915b505a61f5867b102205a426b88f70a2600740e8814d1fe119ee010897101ca19ec77686190b9a593412048cb947e14845ec433b867627cc4658d139a260c82548ca91158718843178ac29c530dd4a72866b0bf24bac4954cd9835a3e92615cbef0a322f72583c1ad29e1232e19d832111962c1c54748cb86760c844658b07960e182c246874a9197001c3658b071856232a583c4af0641123602b848c92bb33644ae4ae9a02240042f64a8f960e1b8c547892995d224a25fbc6dd07d6132c42188a6919742145fb88ca90231b741f588109c33159c2b28bd898571e6c58d856715e92fde58d897728e52c6e7e888610f8a3afcaac947092ef25dc58b8661163525de331866517ed232e465897718552ab60038aad0c5e2f945f694351afe14e46764aad955a50d2661d4f7167e198c638433b8642442c19d48278dba4e7219dc33b0642209c3178d1320da2ad62b2856718cd209e190906d1a2618de2b3856515ad0cee31b8085104e0cec317832120da344c5a889cb167d0cee19d8a8c904f0c84331866520da344c64789cb18e118de31b88270d9e0c8437186bb210a41b468995351985209e0038b170c5e2a0a31bc3210d7620cc3f687bd20c651cc68988270c6e18bc62b912f16f518de31b899b060241e409e8ad88c6f1aeca9a8636904f2ad44138af49a2712bc1e191a513f2399a413c007104e18bcb30952f16d9209e54a882715612bd6003950917b52ad60038bf70c5e2ad233cc6a907d6112a319c57f10890c863198321046a1d92319d06d0c660c8433c4633864238a4190938b0642001c31986270a3a529455946799c524e2c7f089cb2b522bd2190c3210ae6001c33c83710d8e008436e84cb09e613d4b3b83bd15d630fc08d811913a6570428746798642234c83686789873132ca8c46798cf21c5461c86bb1c320dd4689862f19522b2a689d017189130e60038bcf0c5e3c8238ac8931666198c629467986421c545718678979316144224ae38d8e15bc3cac717251119e638a832100421e542e082f12bba5274ac4867885630ac45714aab9ad2229a3cac62d0c663d1470c8bc915cd1c5638a88d306411c5683680070c5a1c5455587950a52148c53a47958f2a1b3c11f94fb20bd2f261ba852329412aae19085730d8e008436e84cb114e42e4b3b8141077a2baa3cad4fb16f51c5658b8bf70f2a2fb231fc6cb0e190c8668980070bfa0844190863f0e2a30e45ff8bc917062b247ca8301155647ba61cc6330a463c3c56b4715800e1c5494b863310ae1e9c7ca463f9a26) (q (ReplayFast.packedGroup 6 0xc867c083a92add018600881f1002a01844a7866112ee2db45ed83711b22537c09e86cb22422f942ba909105fe546a030c1f1002200544a78ae312ed0056030801503e238641e78565062e0b3e2b08be2849b368ca1f92c90282050c7024061802a1bdc0f880110dc6018412688f709525a24748424d8aca0c845b58561049a2f8a030c6f70e990056167806103e200545b58bd90dc64fe47a1948118563a4471a88570f4e12fe3a58211134d005603082cf03e200443718015097e44943ea8f430a3252049b044bf83e2198c5888ce915f5005603082cf03e2005400886e306e21f647a18519078a24fc1a5927d095e385c35886b30d560594217850f01123c0cae081ea859f01840f880110dc60b3c25f84a90cc21ed474842cf80c207c400886bb0dd6215c4198661059d018611a81f1002201842c98bed1ca60ea46c345938a46253c3309201179d01862b981f1002a0044375885710be1dbc40e91250cc225dc4a38bed287a181c2658371025a164c03046498dd6215c3b788091e3206ea25fc64917b50c8e008894e83e307c4495801109c612fc10b86cf06024244191813d15b90c8e0f8892b060200443679091025a4b1419144bf83e224ac18080110d9e12fc848812d064604f4442484d8ace273a191c1f112561b3c00886e710ae1e9caa7821106024244096884d064650fc72089ce864707c425f884d12561b3c00886e70602424409688570f4e553c10888990646227414c80111d1522765aa8ce9287e2d0a44ccc2519d250fc60a4885a58a2d0a408c6e710b22ba225fc84d0d8a3a6436781f10022204437388610f8a215c3b7892b09c608441809091002a213425f813d18d60e14745837305d60dc415e80a70162350c0d193f516121acc1df85f0902300540f8892b109a12fc18086cf00222042426c1f112560c0436780110dce424442b87a7109a04f46c9484d8d9e004449583012122210e096943c90233f0460a460ba7b20af229bc69b09d51386a1f83cf2d3208a476d434d8146027c15d41f1869a07c21cbd201042b0e5c7c041f1802207c410a82350c16138427ac7171b222272270c6e318061e6c36786e510ae1e9c29b8663224908560f88015002208542b88fcf09663644a6f81e3113210e210ac21509c107c60f882cd9f9e1c5c9b284b310ca537a0f8c6e309ea08d436780110f360b3437387d510ae21543d387f110063f640f88843102252049d88e4118060ea4add48438c7a39045bc8d7f16ed07c66068c0f03e259f2408c85d106222945be8e2f152d0b3627a80110d9e08d4373885710aa1e9c7ec856d26b2134c166881128690b3633481f10cd639045be86dd2762170417b83d3059907c65ba81f11b5120462ba81a90aa113d61b8801500224e1c27a8fcf0e2e12cca6f81e10aea160c4b88b190d2113d627a801109c31e6c36786e70faa215c33087a709c113d600882158ae6132c27a812d04291f66371834b1b7d1a8638b889c8c1749f4257874b0b8e43943054593a13635bc46e44bf9b465a6425f94fe8a6f2bf47208b2089c32dec7208c10842b1b3c37388570f4e1aec10a937f0cc24b7441983a90ac20c5c5bb44b1879e008a030c30d05020db44e1800e802b372c00a8061148614a42908bd324022f7a030c01500c229441a6c6cf0022164a030c0150d9e004468986e6802b372c00a8061069a13845208a3b0a3a28e429b84b089c3018400a8dcb069a28ec00884e0869b08d400a806100222904365866125ba1f541d485611479018600a8dcb002214a42908061177a12c47d6834d0cc22f6c29bcd911ce50d364a789cb0afe134c950834d17b9018611a8dcb0a4e14a400a801100c23e041d492012ade2f3a030cbed179a0184330855b1ca61f541d486cd10862fba1a6d12110aa3f6442b883b0cd654ec6228fdf086214dc91c9334849b235418b812d075252aa030cbed179a19845fb92290d422fba00ac0110d761b3c00a8061049a0d34373885710aa3f643ec86630faa159c331959514ca3f54a2e47d98d9e004437388570f4e286c7208a14869b09340308a490ace005450b8663064700443ec424d80225a9c6e5852100c20054367801116421b9c42b87a71c522dd2030c23500c21b3c00886e710ae20943d384cb287a42e409683a926fe393a030c2350d9e004403086e710aa3f6442b87a7104a372c294824d1f024b141d4812d27724dfc5c4881129ca19ac5d7424d9b96004472140619b96149c00a86cf00221b9c42b80610d9e1b9c42b87a7104a3e0496283a9025a4ee410ad37f16f501863d38d5b1841011e2b2856714c90056367801100c209341a686e710ae005470e86611e1e28c200ac6cf0dce215c3d3937f002a3c3c9e740158d9e1b9c42b87a726fe138c02388550f620c04191883b0d7619842dd892725ba0854b3387d9109a04c42b08014869b1b3c00886e710ae20941a68f81046a399a1a6c6cf00220c044429090849b1b8c1a681e900223c0a030cdcb00220934b5380608b271b9c43087c52745018629086cf00c22dd2126c5931b9614a411a86cf00221b9c42b87a7104a3e0496283a9025a4ee49bf824d1711164e6e585270a421b3c008859300c22e4a2c9cdcb0d9e004437388570f4e390c2b985929c8715cc72140618602018273fca2b0a3228ba733c3a91c9f4ee451845938a4e) (ReplayFast.packedGroup 6 0xd0c13f4afb8d0609fc17240d99f56005412a856d0c860dc406c45d786e20e8c0608f3e8a870a1452442e9981a39045df425584aa15cc3658fab0dce21843e2885710061e9c42a80150d7a150c1748f9f129e2bec58883c3234a324c2188b1309c60c042eb872696272c549d58b1296231b9c43087c515f63e7c4a7885f103a215435e8b110d92138c180812d0bae3eb2588cb15161e2c4c57ec52311f92bee57e8afa85d315cc1748014820f041c11945438ae654e48cf908b05d3190c26682332c7e3e241e881ad01b5095612a86cb1f561b9c43087c510be207442b87a71f520ba45888afd1c82150a57ed3a315f90ba625780150ada110c679905708c2382c1e3953701f247a4551828b0b7909563658fab0dce21843e2885f103a215c3f88fa91f4e253c12a8b1105d2150e9d18b2085d33ac417493f915fd0ba617483750a850ba6712854284ab00542ea856d0886095482b846100b20f5c2e784d91f11095600a84432ce63eac2b68643096e134c7d785ff046607647c48f951a7a197c17283430d661a2412a82e89f6315d44294fa78dee3e9a7d7c4d3235207641ae83430cb53ea633295391f513eb639384c123e50d667628359127d3eae45186691faa495a7d4cf01129d3c2e2b686431f4103662b6844301b21a9c352855124b250cc0eb867706860b947854fa7a242215c35e966710661594b428f009ccf59f473393aa9f43110c0de82590d6217fa167c565059d3e7e2b08565168d2c4658a8b1116263e7628c88fc9f373c7c1204f9581b21a9c3528f889f2313347c4d433256e19a4aad4f87875a37ea41ac30d10693dce1838f469edb148c1634f47a4f2423c7594f45827a0c642ef94829e6b172470d4f29800e253a790c6bb2a69204635d88110d2a4d9a614d34703751c768fa871c906b174441a4745a6ca1d124e7c0311851083e2e6820e899f173c4e7407b899e01ea78dc55f2a353bfe36091d891bf1b0446f4ef98ac23be20afc6c502bd37b60e18dec9dfb1bdcb034d25861e3492409c0a110252ab607c8aac87df0fbc1a24eed8a3a1b9275fd5fb2cfa3aee1b98669200d2f165e287d4919717244654eb18dc64ae4a9c89f89d4708747944e91814202942aa4d759aea3bfa746c6e102da135ca624e7382da1f72733c6692a8d393e2658eb689db15bc7238e4e85d30a2417443d585de3a2a1e0c4ed1bc20b42139c3d5078209ca107c309041d399628094da99cb132c453967719c9393e9628d15099633961698ce49c872b246748aca9c5f05ac4fa4e2985162a8a70ec48323251b9609e937525261b92709c371050a10ca531d3d114c5383e36e8ac49c1b07840f183429bff127c4b8868e9bfb3cd49fa4dfb8a3a37826fbd40b002137d633980748477071c11d48ff8ce6172437f95bf11fe51f419a4b55850610ca5a8cb550cc22d42004c0a30042027c0044df3ab422d3a6e5d0ed085936fe33482668013002408a961c9b7346f48d382b89b5733ec9f4865a9b27270c0d7491ba04248ca258c219123503ee25880fa9b23058c1284d6f8ac2159c56a4d5ba4a62192689d211002130ae2b28c968947128c8094a51850a2942612c3d30be12fde17594be97e33aec6224bef8d7a47025f1cb611ca62d7205cd23d00aa21dc059845d01a2538201ec03d01712f7e1a1865897bb00b405280c92bee382c25783d695d32ba43784bd3806a11143bb4bc58d2a246a5bec5b90c092d0e43b845c9633159c2b08b3a95d31ac4afa47638ec6069254bc6730b924f1a532c577115929461b681d5001d293606f828d03a9292e2ba866910a529261b3838103ab0d9c0ea836c94874cd46064a4180a6023250bca431482285a521cf9b1be610147ce4a4188220fdc6fa4a3b9b5628ec77d472dad365a5cb4e43ff87fe3e845208fb107fa3eaa1ffcdb90e5a3ebc1ff8fa6948310241fb8fbe947b159c2b08c6494770fec77e491b8d7a246a50dca4b0aee29324e9c1af13a5285e6fb83fb1f3d273e220865c92ef121c32d439f873e14424a6c5010681115622a889887db0fb4225445588aa0f5a494c2d727cd226649488990836103c20a8dfa92971724424c8491ff600d209fc10d027e374a49fc5c9115d24a644c89290822102470749299bfe105c7d848f7aa862d1428f8a2291df00c41eb4899913223bc205840d1c2523be70684131f8d232e3398fc51d89227644e8dc6914b15cc23141799eb605e475c46358c6a1d1c0748e648bef17dc2fc85fb1f0d17de7aa85f71ec122767aa84011eb122667da8faf083237f2442c05d07ad11561ca845490130a9c8d847578d7a1d5a3eccf871ec217ec7cc47b9ab360d02139ce0504e51d363dc86e681f750fc6d183cf0ae6572c91e80571db65a6405980d101f6111c82d4745895a1c5c7f246498ace15845c84645904a20ec9dc94750c89164e2b3856118bd12a61e188ee83e3158463e4061a5e63a3470d401583e200540308bc50022448443087c50e2e12cca6f8575071249cc92b406183e200545f88bc5125633a45ef857300c2148c9008bd280c333a45ef85651296253400886eb27aa217c430881d0f8a166c84d838908da03cc0e482c50e8a1cf455f8648802b005427a80611e1e0052190c51d27f1018603086f7002a07c400883212242215c412892911950c8600881f1002a01841908d911395)))) (q (q (ReplayFast.packedGroup 6 0x15942b08567192a32241cb8c7696bf2edc5af8c2f202e2f3444381bb0ee21dcc480901fa0c61f0c18c82990711405e57b8c2f16be0bbc1c48b5f176e085c3de87a710860c6280ad34f1a0e196a50bc4c30bc112ae6178a1706e640541b8837517f62cd4183849f09560e8c67ac0c11bd5285e80a8ae318ee285c33489fb29be15d424781dd28b61c44acc8971060e21e478492c10ede029c0d18d51176d0e4635f8390942f1c5c50b901f18ed285e80b8c59202a13745db813d1d321b146a58cf51c4205240c9888527d2285a80fc6c70ade4a2280bc7172396030474a501586e2405406083a2a02b1c5c88c501384fa0ae25e9c1ad17a5402e09989968a6f1fd429b5009834633b2800d3cf01b2227a619cc33027a2e127fdc13d17c13fe624090349fe31ac4359812a9fd3001c06c4fe597422c327f1d6651fba598c8528b0c9fbb2bccb318b5c9fa3036485296b28947116c251903a87db00b41f6884896b71be45ad87d49f8f3f0497d4e138b86384c12d4fc58a3636124eec7a70fe227727e0c7f10f4e599c7a2c5671e89277618a869f21c5172e2e589dc9f7f0dcc59a4fbd860e3f227dac0072a713ece099908907113ebe00894229eef0dc414292049e9b08a4113803486930d2436d835287df1aac35983ef2bb5377e20f85129b9330fc1b74b2793660dba12fcb271bbe382412f8dc89bbf09a412e8f64964f3ddc6ef82611e992a1635b9021024e39f24c2ca85130a2dec10b8b269b5f144428984d320752dfe59f8b7f17292ab655e8aac9b5b4fa4915868a87f336b41fc84131b5d3c3696086b303793ad61b885c31d060a14a4f84cf0b7a30fc17385429b1f1b049bb4d7d86e2482c15e4cfd99fa149c2908ad699fb281c28c8a0a896b140c27e9020893b127425a8f1693c3215c42a88031fb2399a3b4c0d915991276234886887eb0fd424e47238e461da49f244778ea21f4423b89e11b29334675a8cd11afa33f46c74dad9e1a101c6d64fadabaa4fd2477c01b11dd3eae2b38a069f5323ec27b4fa780c601a46f24f9d861641827cdc0071fbd2bc601080a5014647444ff43cd879a0eec57889ea9f2b02c46cf4f898ada11248d44f7192a60af27b6d34d2b360d9a7b3c6c50d6217147394f2185e200d41148ace9ce71b846308e7300692bc60b68b6315e2093a779c6b1293a23ea6c2cd8511f93abeb4083e51ad1361683f8ea896c71b845b1464f82923abc7e18f671b0a193a75fc4432af5186e30d800f230d3aee059801b00ae2b3a740c30b1d013ac697092bc9cff170ca194e4183fa090a714c5ed0bde017c7654dd98aee31026cfc2e508c933ce1df83d318c1312e1d48bee82ff12e438b817e8eef10c43bb4c43827a31e25e6c13d18ed2f2e2b28aec978304f456f4ba1827a2d125c5c8d90dfe2af25b2c5650ace2cf2411c4cb104638ea561cac31402087450a4b63861657b25a1c2d315e92cd6183927890ef015c43b4b158b9e3762589c37114a12c462b98b4311492c3e2b38a2a95f715845044ac38442538a356c16b0e923a8412486ac956710f46984aad860e0182542c5d5150929967b886589497482c2304a43a7b2464450dc10108c9268690085731c8d266e00c802d07ae57da49ec0df01c21a0249dd4c71255244e48e8519122524de4658544919f17247b893c690eb110401a43a788820ee42e783a68f3b163c66747999de6196414580348bb739fc29085271725163e01994c889631994258431fa156292c43a42e3875217920f8c389058e403a06cc01503e219cc1aa8ec5114609c454b80d8859f1af433282210f31036600a85c928660364316953d046e0b8c16786cf0b1e0c041ba831e8b1f2bfc84586651e410b3e35e8b0f16ca2f2c49b82cf179a24ec33282210f321b2c2bb8fcd22ca41f41bc82c685c72dcc5dd8b1f2d6e266a0f8c0d90c5e188401080151586163c257893d15662684836830106ea1e7431081f1119e3c8417585db05c61a3a4d0cba120da29945d4493d895e15b42218fa119e6415c2308e0b078e033ca9b80f9187e47a47148a488b1f036456186210c5a008400a8b8b17a20dd42c78c430ac2367c4678c4b05d63cfa2c7c4431f423a1c59a8c4b0b1e266a467c37523de176c4d0479d8b1e233c3ce43e9887a196a13fc371050a3acc1ef84cf013e02c461f85bd20ee2ab212ac31905fe08447a340d984aa005413f86c70ae61b2c37388610f8a204c1b9838504aa3eac06c827f0baa0fa41b89387002a1b1c2b9881306e61b2c37388570f4e0054a188fdf2b2219a49c08f1f0c0e286a409c285099e0dc4803927906d61a1440943e98d961b9c42a88611fb2005414284cf06e21f141f4893d1c4a22341b9838906d60bac409493d802a2ddc75f8b6287d300545888b7884ff03647d582550d961b9c42a885f10c23f6440e827f07d10ba61ef8f47016230fa13fc6cb0dce217c40e88551fb2215c3d3876f04fe0ba47128ce924de3a2c1ba8379148623f4807893d1eda59f2174c9e7129e1b9c43087c510ae1fc43d38f4527462f6213fc01505d209fc2bb967d1d7650c213fc27f181d0fa62ea87c5002a0a141b88afb162222341c4830d07d12c465b594e528e219a41758f9a95f72de45ba8f9d16ed09fe7208bc081b33eac00a825501b2110c2b6864309a64f6c8d492b703ae2bec23080af1ae6) (q (ReplayFast.packedGroup 6 0xb0413a87cd076e13947ad40c982e6032213ac0ed1dd605cc3f3849b0362163413a8ece8597298c3e440e782e6039a160c46f08da3d846c68f5c81cf00f486a40c9812600f677580d1019a033c4a981031cb23d2c01e8e9b01ce0324122c1b11d9d039e122873f019a033c06889531cb203f46e3803901ce02a2122c03d1d36033406780d112a6396407e8dc70c6e1ccc69c817b1eb500f607e8103059600f47ae84791d9e070c4db8489019a033c06889531cb2025c07e8dc70072040c7a582451eb200f47ae846d0c6e18d416282c11ea20d7c7a442cb807a122435a85530f36279c24483651e920d847a882cb007a3d740e48293117a09147ac803d1eba11b407380632731032624486b30d5e1ad469d8293066500f61228f59007a3d4c06488531b8e5aa439787d10ea21f1c6948f550a0a3ae427f91cf1ea23b3cb558e9b1dd60fd623c85330a9a3c5c7ab40c990a600f47a98dc701920fd47aa40c98a0a05e201ec2451eb200f406280c308d63d542828f5b1d72184c1ca84890192014c61f461389121acc35786b50c6e039c06880cd019e032469d8dc71dd6254c4c38e591e9626dc01c8f1321ea04441498ecf0667184c7a4403d9eb600f424488531b8e194c0bc817b1dd60ccc8628e9a8ca700f46e384ff9dd6122431b80d1019a033c4a98e591a721cbc3a884ff1d72473c1b08ece89ff12241999536807b122435986af0d6a18dc1228f5901a2033c0648d3b1ea21e1c72c8eeb01fa261c6e38f4b058a13fc0e081c51d9e3ae42828f550ca634e439787d129163d5c542803c8ca705cc18395a489ff371c01c8f4b012e18dc0738d410e8d12263cd88531b8e3d6c36b82451eb213fc7a9865302f237e4244465389fe3d4c06480d10dae033c77589871e96214c6e38f5b0c6e09147ac8d391a3a1cbc39c828f052e0a4c3e387eb1e5a3d248ae92771ec218ec32981f31ead13fe06480d10dae033c77589871e96214c6e38f5b0c6e09147ac84ff1a72347439c828f052e0a4c3f58f2d1e92457493b8f610ca627ec283c4691ead13fe06480d10dae033c775898710a6371c7ad82451eb234ec0bc817b1d360464283850509fe0e64667803d1ea90fd61228f5901ce0fd43f390fb1a5100f67a58f2d007a44cc78c484d8e662132531c7d11a5127ee31b82451eb2039c8a6884c8daf1b5c1228f5913b73d742c88f5a807b371c6ee803d1e591b5e7ae82451eb211b436b87e70e66276c4f3cf4b02063baa4edc6370f0e396442688bd9b8e214e07e8eea909b350469a479b9cb21e1e07b8eea8daf18dc1228f5901ce128231bc2451eb23d6c20ac4151ebd13662098f5e891314147aa426f9a3a3c6414782931e5a2e8c7a44245820a3baa0fdcd030e0d055e172845a82ab27ec430414f800e50c2023c55b008e055c55a80d902aa278c45e8f010c6e011c0ab8ab501b205540a7866919ce3f8470c8b8d0c621eac73b8829109a511c4658488829f1e6c0238e1929ca07ec5b28371008e055c55a80d9029e05520fdc87f0f8a011c70c81fb0c6d057e1088df682af011c4f3815702aa1c7400a4157808e38643cd83751e020c040a7863719c222f20a7c55b13c5011e2ad804713c60554003814f16ca055c55a95391e01055e0ab830713ce156c02389e302aa1b2c003912110aa3f642ba870f06e60da42a5871d27522134622848882af279c2ad8157109a06a42d9415793ce156c0238443256e214c35386b109b21c1c32e82450d06118422e828b00b22a8a0a7c157156a156c02389e302aa053c780415793ce156c02389e302aa001c4ed86c5224221547ec8157109a057c24493b10b8229ec17883d309b6386a0abc1570b86056c14192cf07a6136a0afc55b008e278c0aa80072242215c41d86f70b7e19ac7cd864706e63c9a0a7d6b90c6d011e78088bd0f361b5c2448637008e267455a40478dae12243cd8637042e0bbcb5f8fe10c56057c3c3885704de38d403c8155029e0d1c023415f8dae122431b879b0dfe279c2ad86f7107627ec430887f1c6a055436d815f109a134c5f849fb8f8a44ba36bc6d7117b0dc45b246d78c6e1bfc36b83070e06279c2e093be8daf3c0410b828f0dee2ad4116968902aa23640a481e90dae011a410c8bd14aa04cc5c1471b9dc21c6c0ef9199025505d60ba8a628cdb130c09e8efe89574fdc1b98ca881d7405c64a866d01d62edc5e68c2f202e32545af84ab18ee159c1b88af71042084411483190f5a1e9c3b987bd037623741c48385014e068c175837305724fdc9fa8b09269a0d2c3598e21290a3a6c93e8e3904ba3602410c0eb176e2f346179017192a2d7c2558c770ace0dc43a58c590a2e27ec3fb88211d5213a4a128c89098215d45cb49fb8f8a1dd41c48bf7037512ae5af84ab193232543368c9d176e03ac5e68c2f192a31dc2b386bf16be198465494031ba20dcc5fd89f783464fda336cb5f01d631dc61789fb050a3e846448577115a2fec183888d2582202c80440eb8cda326435e80ea8cdb2d7c4fd96991de653fa075cb5f193212ac5af8371185e27ec64a80eb0cc232741428fa1191215dc4568bfb1fda50f2075cc2f192a15945af85730d8e0a3c4fb88330df232a4a9a87bd0eea0dcc1bb837917f60e249fb8813060e068c64e888d11ba350c2dd8271008203ac93f866d10d9405e2558b5f96be) (ReplayFast.packedGroup 6 0x20c7a98f5b081e3d7a032c0831ea63d6c01e806507e610440bb40659dd601947678f5b00121634022803d239e1d6c81687ff0e6a14ac26e80bd21be371a05ec04501cd019603280831ea602f47ae81c71dd611e418b8149031e371c0628f5908da051a062c08308f20c5c0a4818f1b8e14cc0478f55007a11fc0ef814d057e00242c6804500aa016c72c8f2d012e34e4074872f018e1e3423d92f504ea3d8205ec0830012075c3f7854b001e3d5c952853302923bac0418f53001216342d1818f1eb212746e3408f8012023c0418f80811f023c72c80c5017a3ae2062c151007a023c72c90e107b2020c7a98009008a34ec289857f0b0a0dc4007859d1d9e10547ac408f8012020c0538d048107023c7ac80831eaa3d6c7fe8dc7080a023c7ac8ffd1b8e115c72c805d008a34e439787350ea21ff406284dd029a046408d82e11d7103167ad80090b1a0114295408f81063d547ad8045007a0ff406287e70e66023c7ab84511cb234e40c18dc6818b020c7aa8f5b07fa11ac004858d019203146e34183852640e2062c0f10935023e7ad83fd0a69020e041808f1b8d020e004808309663d62041c0831cb201147ad84171a721ce43f587310e7a03a4004858d093611bc2348f611eae02941378f4b05823baa041cf5b008a115c7ac808f1b8e03c420b80c50fce1cccb2e80831e5a431c4db408f80ba00f420f808e818b115c7ac8f5b0012163407884170189051e004858d008a060a062c4510a0e126a004c009095e09aa05ec1191a1d022e6e38045010234e420640098012022c7a9805d1dd6051c05e80211ebd02f675c80bd04d6372c77540bd84d63d640458f531dd6070c1f98045018a02f4237846b08d20b047b08f551eae3d2c20f8f5f136e371c6ae87310e6e1cf43d1826f05ea46b472c41c383863d740e8808b1ea63d641358045007a107c2458f5f1b8e008407880e5057e0d820e1cf5908da3d6c2c8857501163d4c02e826b00123bac0a38eb903ce070c6ef8dc683870fcc0e141e7838e01143a8880d239e15f4767853308f1070e078846d0b221f8a045c08b1dd5060eb5487390fd621a2045cf5901163d742368f5b0b22011401e81831d72070c0e38ecf08f2072c29981e70afa063c4078dc70e665aa20e1c08b1eba3d6c7ac81831d7211b42c883a904d60fcc00480450386473c20a875b205a3d543ff88150e6a14bc2be96a90a6614e46e38f57031e41147af9513242221c20c1c03d0306593a045ceeb21da00f413583a91dd6022c75c8f59008a371cb54872f0ea21f1c1fa82e08117022c21344159d2634a2206ce59136e431c4ea426b9eb60024431812d180609ac7a192b90602207c9bf426b8012218c7ad909919bd05de1358dc681cf34e46878e58801304b402284dd00123d647ad920102ee3ae420a847d1b8e03c40738b870a561fe43fe87510e6a473c69c965d123e06ca073c0e71eaa10341ca84f109de00247ac847d1b8e03c47ad920102ee3ae420a8045007a34ec2c88eeb1eba122c0e895972066122476791cf205a1cd469c965d1cb23cb404f84b51556079a244c05d0142046c575440d88fa371c0048f5902ee3ae40228f53062e5aa43978751081911f69008488882b00f420484171ea6371c02e808e82ef3d6c0048f59082a3d6c0048f5901ce3d5490080450a0a3d742c88a5903063baa073cf5b00123d6401e80e702ee16447758f5d03a2060c0f340e781ce00247ac92011d7211f46e38489a0623baa23ec04527fe40b4206ceeb239e11e476740e780123d6423583d92402011401e937101ce3ae428985890b0e039415f8eeb2062371c0788361a8520cce6d38ece81cf0c5c0738eea82ef3d6c0048f5907fa480426e804514b214ac0c287fd27fe371a064d0ed1dd5002601e8d3b00123d6c03d80c91eaa11fc6c383c300ba13bc22483cf1ffe40cc760967323760dc48ee808f1b8e3d7c4ea81768193032477542e1a39e3b3a064cf5b008a361c22b83c3089239647ab903102f2371a004cd8700f63d6c0648141028615cc22b83c308920f3c7ab80090527063c775428d88063d7a004ce59008a34ec6e380091eaa05e6202839308e2508469c40098dfe11fc7ff903324161a0c3be80091e7103260648eea82ef106c0088ad2819348042b98045019211247ad8f5719c613bc2a88f5d08f23b3c29c8a6f14ae148c23e8a72819326ac6e386ff008a34ec7a9920b1ebe26dc2098a04808b00f40b98eeb008a371c0bc81cd03ce01146e381791eb605ec74d81730232388a022c0451eb23bac0bb85a31eba3d6c0b98ff51ea603242108f5f1eaa1d3c3e987cb21da475c74d960d1e5905de775817721da3a6a13ac2e11e91047e0a48145023e13ca0bbcf5b1dd605dc8068eb8808b3bac0b9803d03ca01140b991bd1dd607341464045808a09d4146c1791b8d01160228f5302e600f433842759dd607340b9803d03c9039e02e9042809f4d743ce404582e600f402283f3081a024c6e340459cb23bac0b98045009e034c8b8404f9dd60b04076804f051e1d0491b404f82e6509c7754045808a371c7a58e59009e1cfc3f087e710963c646ac828f05263cb47b08f4903fe2e8c170828d1eae18ec0f9404f9e9621346e340459cb20114073801900a2013c7968e9b1ebe177413a8f4b2cda3c643bc873f002624c213ac0451dd6))) (q (ReplayFast.packedGroup 6 0x371c0068f57071e00f401d83f3018d00f60348dc7007a3d4c26c8045001200f496a8e9b1ea63d6c2728a5500d206740b28aef001a3d5c01f8f5d08e60e3c6e3803b07621f243e38435098e14cc0d78ece807f00f47a980691b8e01940048e9b008a141427e819d1eb613dc272841114a900f60348dc700ca3d7c01f8f591ffe023475c84571cb201340048e9b021a3d7c01080691b8e0034022803d1a721cbc3a88159239e5aac0e38ecf1ea23d7449c890d00c626dc9238ad0811b01947ff847f1ebe00840048e9b00d2371c01d8eeb001a3d5c04e8045007a0734282804d23323d7415f8473011a3d440e480b502163d2c4db80ef15b502d67a88f5d0e123d82046c06508fe3d7c01080691dd6003401e91b9134625eca9e93a1136e1724568403f9ebe002474d80691b8e00ec032800d1eae011423480f1083201f439c87eb007e3ae428289db094100fe02280691b8e3d7c20c80091d3600ec078807d0e5e1d443998493004201941ca8eeb007a374c8e781c71d9e3d742459597007e077a034c06500d23d6c0468f59001a3d5c0048e9b008a3d4c024838f081213941d887c90f9e1f1c3fe81f30c763d7c008852c811b3ff403284211dd600340048e9b011a3ae40c4900d27da48e472c9479048902360048e9b1eb63d4c272800d1eae0e3c0248eeb1ebe103c1d887c90ea234bc9298f5c80cb02347aa8eeb001a3d5c0048e9b008a02dc7ac80b5201a371c44e803b01e2019205aceeb011a073401e858d203202dc7ac800d1eae3d542388dc7113a02d205bc08d1eaa3bac0068f5700123a6c02280b70b1a168c2d38f5b1eba02f406181891b8e05e42028e592916115c3eb8f530ffa4bf2061c00d1eae002474d95a5114e48e4767853905a102f6775803d011a07340f2816b011902de775808d001a3d5c7aa839300123a6c022900d1b8e00ec7ad8179080a39641ed84570f963dec7a940b580123a6c022803b01e2485a046ceb9001a3d5c7aa808d29160a347ad408f891e5662031c03d014224e40068062811b002474d810d001a3d5c1c98471008a00f43e987d70fbe40b421b8d95239e5aac7ae8ecf1ea2028449c806386c64e82026c41b1eb500fe06f8f591b8e03c4031803d007e3d440e295e3058226346e28f48807f0b9c4bd868e801b003472c808d007e3d747ad80091d36011422684511eb23d4c204859109ca14ac0048e9b0ff21d44697804c811b00fc7ae8431011d013675c91b71dd500fe01f800d1cb2002474d8049009900fe0068e591dd602d43b38733007e01362288f52807f00f413c808d007e003472c8045009a371cb5492531eb10136052804d0e4a09f421f8c3f207902d60e8803d011a14cc0048e9b007e3b3c087800d1cb23d6c02281a5018606fc75c844d203607ac7ac8dc70b1a1262046c00d1cb23d6c0048e9b007a11447a98eeb04f20234822844d1eaa3d641658f7a811b002474d803f001a396422682891e923d6c2288f5309ca029496a8441011a1acc61f95af009a02c402b8f4b1e5a37741488a88811b0a2401e836f06da24e416c8fe68107006c18792c1016500fe0068e59014a00f401f8f5d090e075c07287ef005e006c018812701662eac93c827d06e224e416c93af048100fe0068e590862020c7ac808f009a3d6c2c8846d014a002474d8045007a11447a9804909ca102401f849b0fce43ec3aa87cd0ff61d3c69783b1076e14c47aa8eb907160364242850918c2334a01fc0831eb23d6c0068e590862023c2288f530812002474d80490e4a164423681a3008a02dc05a80f31dd63d2c80d82a9218e3ae47a48f2d03ea08ec2628ef8801b3bac218800d011e3d740e8803d014a002401f8ecf0a9a3f5c0d790e7024e067438d403f801206c474d400d80123a6c01e800d073a00fc2108ff7017a091482285c9014a072c6de828914c900fe0068069090a029c0048e9b1a763d640d88ecf0396406c75c808d007e3d742a682770b1500fe076846d007d02361ce8485206602343f78ccd035d02361ce8485206633ec052802f003604a4093850f12961fa2034c03d1a8900367ad8f5500d23d4c2248f5907fa0032034cf551eb603140468eb907ee01a47af408d9eb6002474d8045007a062404680531ea64b544c440c59eaa3d6c0048e9b008a0fcc00684491ea63d7c27280691d7206240628f5d0e9e1f5c3fe81b10a5a3b3c00395a4818b168c80640699eaa0e340048e9b09ca01a40208097008a00f408680c51eba074406493f32792030c2fb8dd3027e47b476987530eb60c0c7a487cb0ffe07d41da87430a59032627280410fa6031e3e583b0818b34bc817874e801b3d547ad80091d3601147ac80ed03623b3c80d8eb9001a031c7ae85910189031e2a68487205100362358045007a34ec2c680c51eba09e42d2859f057e00340e2870706ae3d42062c46b08ee1f8a05ec449073a12148198cfb014e134c05e8ccd00123a6c7ad8f5309ca50f468291bb2762337c39692af01b230f42088dc703123baa05ec0091d361534122408f9eb63d5c0048e9b1b8e00ec022808319963d62041c4b300123a6c01e844d1cb206c41998eea80cb132403e403f812e002474d8045007a04340e390cb057e077c7754009807e3ae4004808f1eaa1414a6f403f81063d4c022806502363b3c05e80c91b8e00fc8f8808a817b) (q (ReplayFast.packedGroup 6 0x570400d86fb1d2e07a4a8f8d2d0dc206442f5891b0d5a1942087c56d1d223e845cc410d8ada0dc4233845b1496404c172410b86e20ae415e8465050239f2080d6172b7103fe26189e081e71b1c7c08d15099648041de8f3509d903c6218905a81db068c1b993f681cf0154a8240678cc218ec033866b146646ec51b80110d96253c96e8919075228ac2b28561145e28b479f8d0511aa0acc910406780ce18ec00889bd146d019e07380f101ce019c51287050cc21af451786d322ca222c2ba8577086216cc516406780ce039e2b280ed145d019e0338e1f146d019e330863b01ce019c1b88ac281e319842dd888b1e5e03be21883a92ce9039e36d87030baa2c3c2b08a2d099a235466280e71f3903b631d8b0f0952158410a8a2c81cf24ac2b28a2f144e03b4073837306ea289436f8b0f11aa349466240ed8d96062c51b40e78aca28bc382870d10f212cc32240c9a83628da063c5730ada15c45158a2d142e28ba062c37306ea2cd4512404d816e0054495804d0bfa28c400886e306a63cf456186610b76448442b883b10aa3f6405e86690d964b7450182130d7622440628373286215d40d48f8b23a20d8c76a84bb0e46130408b8726818b0dc4183866900e2225436f8f7d28964fdc19f870904960bdc0e98f97147e14147c28f9307ee28a44398e3e817b18fc323837304e23ef2026c0b7125608440268a310cc216ec7d7404d8dc602dc00883531aaa005436f88950b824ec402f912110aa3f6402686690c7e0dcca25830703fa2122026d3b100be170471386df00e2185430b822b072a013426b8f4c816f19ccb398ec5016e07fc05e93b100be08ac061c2a708921a3a05ec0b706aa08b205bc6e306a6280c2fe8a310c5e3cf41aa8ac2816b1ac42f584f8811b1b343a68604811715c4a77407d80fa1c4c423807d80fa022c633407d98da02045ec807d167a2e4c04684e30422384c6368081002902360089211078a425a045cc6d01b20206183807d167a0dc40408c6b18da001c0239121129e21746d88831011631a4335886b1f3608dc1b986e10cae0d4c19e408b8d8a0c1c03e8b3d133217f42e082271c5102066368c0f00fa2cf40038999050a2cd41b991211f36218433487c50cb60e0c1758f09015e2aca03ecc0f011a01f40458ad705de02045ec828f0cc631ac4658d910b86561c7a795af229e0dd41c08f6280fb2b5c040808b0cc601f46358c35119618ac634408b95ae02045ec80470115023663386650d7a011c37c8ad7043202045ec87af2a9e2e4a045cb930d82081a040d41b18da001c89088610f8a53d41c4407d8cca198c6338e4918d501a65108a31042e2832033c5e3127500e61808bcb0a92500c09d8ade806f32a4576401380d2209c3a5803d28361b141f9831b16c6002403380390026001c40080eb0bf6023405a8aa70116396c6bc8e63216e01f486b80350e5e00dc02d808125ae000409b8ade816b004c03480092836209c00380eb0bf617e4033803d0e961b144db82611bca37c403e83cd0d0e10ba046c06916c61d2c0338827002620047a686e103fe0f34908904b2895022e034803d0026001c004831b0baa0fcc0458dd5216e1e1441b86388117004c00385d507e635ea03ec6e1040225348104013807201a4004831b007a0fcc6f7807d002639a40458f6e807300f4034874b00ce2d8c37086c500ae381470a90a70456318481083410a0210b422b842a802701f401e8def00d2209c3a5806700120c6c2ea83f303fe44fc1e68e6924223dfc01c8d3510121cbc3988f7521ae1f2c161823d00260eca03ec07d02de05ac034803d136e019c5b1875902e23684781407d80d2019c37087590681019e0348009063600f405080a3012a027c05280211cd237bc7b78f8b1daa03a4164806700fa3af47cc81bf0222379a045d1db1a69019e0b583f3007a01a441388c70012028c0108f6f059237bc04f8e6901d2028476a80a51f1647d4033941b00fa00fc57891d10a0a22a47c98f970a4e37b203ed1f501ae035403488270d0101a63a5803d07e607f403485f507d619ec18d8fa700fa0284051809f014a00847348def1ede3e2c7c28ed501d2595c23887d721f640b44378ebd066e3df40e08dc480fb1b1403485c10e9607f433d956513d64ec2034c74b28824cf406a81fd079a17b43a581fd26921acca5395bf1ed9019609e8390809b386c9f3403d8e96002c413804d007a035406b91f50d01018e7568f24807b00f40288e0524f9013601e80510ebe381470a86110bda00cc0ff84230d1e4aac07f921d0b790116014802f205500fe9f787d8807b0f1426b8031005200bc00588272836484401e8b63007e393c0b28089002a03ac2f686b30d56054c80886b9008a066c427800b16c601a478185f91e0a516c0b440458842135c01490ed10ca04ac2d28da6807f48440188051237a435406881010c1900f690884d7006200a4017800b104e0144a0d803d07ce108401f86e102da3184390834503ba023c1a9808901ca0b64347403fa83600fc0b2834e807f4624a0d83512b6e38aa01ec02f00a2109408090d502ca3eea01dc0d303ae3fc401a4009808a01a46e3803d07e6002474d803b00ca00fc7a9841d1eb203c403e87390fd60034b1e8f56807f00f41f980091d3601a46e3803b007e1cc4045403f80123a6c7ad84e500d2) (ReplayFast.packedGroup 6 0x34c4ada415d869600e40d48f371e7a09a46dd4157860e0d2c09d88cb089600542828fe3033a4004747413bab2e15147c2410f8212001437f87130e2e042c269856d0c861bec0a69259021e1acc183830d06ca30fc4d9834b07da09440b889d50071043e08480050dfe1c4c38b810b09a61bec2b68643029a49640d68697027600cc53d83a107720e6c765822f0a8a3d040878fc28277042400286ff0e2e042c26986fb0ada190c0a69259035a00d40ae856d000a1c5c32181090dfe1c4c08584d30df6053492c81ad006a1a5c9ed8589093e055c0b4850302ee02cc09d8a4b04be00e20bbc0cf096e2a9425141698ada001438b864324b206b401a81090dfe1bec8a391fb268a12bc2de95371c15055e2b680050e2e190c2699259035a00d49ed86ff0df64efc37085c7041a47ec2de84af1a622a94230414d89a61624221843f175630fcac293408277042400286ff0ada00cc186820502c60f5c1b684af0a9a382a086cc9b17c6055c4eb80368217134c2b692b72d490016084856d021608b438e8bb90ada042c09d80050d26431c2304005821604242b6822d287604ec086805f045600ac6ad83cf1a7a05a4b5f871d1ffa26cc427822d0d8a134c81086d9277e55c400a876b113e0012086c10d24b504ee0858109045a1c7485380a508762eac6ab814c801b0054a208039069603ac09d82390019053611689b3029a2c9c0b78b6f011e06220b7c6c50b3105a6084810b045a1c748538e8725162eac013414d83fe505a086c87708c5042e037871d00de042c086413b802a2f1c5fe8b71163a2fcc36082ef1a7e2c2a01cc015156e2be45498aa70cc600e201fc03f0011043603793db021a3e242f9410d8bfa2dba085c1ad01422b3a037c109021a05c40b7810b087610fc0138bab1aae05340b4817700de0c1c9618d3106fa04ec25b8f2b0d1501be0a680271aae51140c7892900de183c345418f8d261a3425b82948307598454a8a8304422ac20bbc109021a05c40bb818f002a060a0d4c01528363f8a0c7c10d02e2042c013843f175604244c28575087605bc96183731a6212dc349868b05d619a41c18ee90e2105de08681710216009c21f8bab029a355c21d810902de05dc18392c31a6212dc3458d5b16de48d436f8ed9065614420bbc169021a05c40858027087e2eac084816f02ee12bc172818f06de1abc359876b1e7a1bbc9698544831f516c0c4c90d0d1905de0bb856d021a05c40858027087e2eac084816f08ca1a2ca2d8dc900ba356c46d4177821204340b8810b089a05a4013816f02ee03e44824177821a05c4085844d0ada009c21f8bab029a47a43834169821a05c40858589004d042e084810d02de15b40858177096e037c0d581691ff215520b7c56d02dd05de0868171021215b408584b3096e0b940bb818903d646a41ad83570352092c36f818e8353211c0cdc01503170d2c7f18ed8831304340b8856d0212278c3838fd3069600547f18d2a82ef15b48d481770d520d6c3834069958601a20bbc109021a05c408584b7094a12bc1728177031234c40c5818fa0d256d20c5c24704f5062608681710212042c25780150312211c2a2418983061dac79e4183908e3f8a0bbc6d90dc21dac0bb4179869605de2a280151fc63cf2085c56d08c2042408541718ada110c574879107c6197432d8bd303561ac433b834305ca154405684a282df00649b88bdc82d306aca6781d882cb1184705815981f2575a0abcc31185a22c4729413f808e219c7ec80eb1b3a311409f414d8e061aa41b6413f98f25244b1b41278ace1b9208bc54d004d0436084810d088610fc0139417041a3c1c21d81170d262dbca0e820d041600742b68589131a03e4457858108c9045e084810d0886009ca0b82870146049a086c56d021a1c1c1ae91a8821b15b435381d90aa2043408b845a82570ab4699410d8d4e15b42a881d9021a045e25284b7131a3b4c346410f9fa21cb2086c1090ada042e8ab8e0a821315b41b8810f0212119c085943b0e0e4e1c060810d057a0ad4057827d1da60b94348410d821215b41b8810b0e0e50ec9c38467021e278c086827d0556055a086c0c10d520dc49c382b91f9202bc49c8691096612941728d311dc60d2c68d410b8ada0dc408484670df61c5c321810d0162042c0d68117025625c415a813f14f63d3209fc371022e1bec084856d0e2e190c0868467021e04ac4b882b50162042c2a5813f0dba3daa0a3c607168504fe2b6837113c61c5c78581170df60424321810d015e119c087812b1ae63f4c00a80eb12e20ad4058834b046251040048201096a127c01f413b86721eda095c56d0212490208bc1090ada1c5c32186fb021a0dc423380af04fa4904072410b86e2496435a896f09b5042608783710ada153421d81090216045c383410b86e21aa406095c127ea0db44c080af096e042a08bc43b021e029408b858912e104a6004803f01d5045e084843f021e1534052856d06e2045c8278f4d006a39f4058824108ca09f4093c58905c9045e1b882bd0aae02c414080348213110c0878d57087e10ec2a680a50ada0dc44f1802f00360c3c55195c106da26044b8827d015e12dc15e8d9f024e1bec74b81171a5a1b840b68e81021217ac48d95b70016206a08bc30f2b82006c74b871703d2045c73641278ada50eca214117861e))))) (q (q (q (ReplayFast.packedGroup 6 0x57448e82f11c2e19ec0b684d70e91035e06b81590c522a7a06bcb7928362eb489088551fb2035c5b594e50cd2057400a8e8301b22e9a06bd41b175a448442e883102ba05a4495866b10d63f7c11b8373000a1b8406b4169a8362eb43688b79250a3efc0ae416586e2150a091c5c90e260cd4091868c82bb05340acd41b175905360ac8ba90d9a2c140a68ba70c4219940ab87d4829b05349088b051256198c0ab832282b305645d380d902b20adc54f8007160a2e9c33286cb22422ed442b892b0f2e3b1413882a116f105660a693b082af0014845414d960a1b8c0a6892b0022198c1e283cf008e4ae4892414d87521b2c37183c5079e4ae475f92a3173904fe1b882f9202504ee02e85f2825329ec7904123ab5e51f2049d3ed012657e450d41179f82215a07fc0072241039e2b984e081a30d4c3dc40c99e3a3c541fd8db4818f221c0dd406d80da4b2205bc0051c01019e2e192b2809b013451581171462007c51780b7019228a4a0d8a3700ce1b2c83a85c301fe28b40638e7e809b506c51b804d1462007c05b8067009a28c45148123003e28bc36583cf20ea039c42f8e311459031e3348a370246134c063892b0ce628cc3138f790aea4ada063ca37009a28c400f863b00cf28bc4958067146208d40238a2b019228dc365801120ea215c42e88550fe220c47ec80c707520f4c06883c0818f1b2c9d88a33140616fc335886b188a08e4301967d0aea28941ec89251459019e05b804d146e28a40338a030c62031c4f140c9816e28a40648123809a148c518801f145d02dea0d8a37009a28c400f80b7046a176a05bc0b7240228aa05bd41b146e0134518801f145e158c3628895252e215c42a87f10f62289c09180b70b86484407f8a3302120ea41dd8a2d09ce34b434f8a252a8a280a091ca37009a28c400a83530025045e02680c8818b1bb41a486f2809b1b8c02686e3022e289c06281231c49039e9d984cd0046039cb1f40bd996a350a026ca37017a013451940bd925616ec3308a3701b252ec42b885510763f6408b866b0179048e31080b71465045e51b80d9000e448442b8a15233e00142b08a2c822b0dc4777410f834e1a32086ca7318ca147c6234109ab5a17ba083c6630645035e1838dfc815b51f434540398cd624aa00fc5710d8a1c5c38380ad01ae24bc08385fd09661c5c2b8837102ca04240ac84870166007c01c844682173fec5b8410981ae1c5c259892f015a00e421c410781ae24bc25980ad020e001421c410789661c5c863869281af035c362871729be168c2cf88650d261a2c34282af1f6d035ea6f84b30bfa02b438b88a310ca035406b8680815b3cfc7878fcf0b861c5c25995d320d500e62b4857f0b6100362cf94de800b042400286ff01d20344006801d060e3e9408b80e901a2007400286ff021200341838a4d0ada1c5c3218039015a1c4c22e84a505ca34c47e98f0701f31b84ada40e98072001438b856d0c86134c119400d800a1c4c0848717007215b432186ff01a202b4006846708c607ac75d8057033500362b680050e2e190c01c80d1015a007c00e8713002a042437f843b004e355c5d58fa50d66003411680e91dc6062a056c0cf019a02b46cf40e99ae607746b3400da76200342f840d180720424002810b024500e62b680050e2e190c01c83d1077a042437f84cd079e0f0c0838129006a30fc38986fb1a4e042c11695c127b61a5c24f8177027e22d46b9868902ba0a1c7e94039800a1c5c02383a902121c4c37f80e907b2043c5b380d1003a007c02f8053078e016407c80390892009c16a8bab1f4a0dac183844b06e600542a2810c807303e4002871302121c5c2b686430dfe1bec2338461149612dc34182e503d600e47e9819a807315b49b583d905ba0d9408a86190ba616cc2b6936b0a964efc01c40f98ada001438b86430dfe110c0b8846708c20a2417240d1821e042400287170ada190c38986ff0df60344221967302e20a2c233828920ba4d3426d82e50bfe58fc705845b15460d9439280f907720e6c9df811508aa1da456940d1821e001437f813b00660c341eb84af01a21ac410685cd03aa042c09fc109000a1c5c2b686431c161544ab6817681a3043c09d803307ae12bc07483d9021215b406890250216116c6418e0a81a3042c257830d0212001437f856d08b6382c07c80cf01a21a3c524849f040a507209dc109000a1bfc094810f01d20f642b687170c861c4c01a8d75045e0ee41cd813b060e112c0bc413b8ada001437f810902521c5c38986fb0aea2d9c34b93bf002a326c09f4129805e2c1a087c0e907b2042400287170ada190c37f871d078a0efc1e98c3f021e197c66c8ace821f15b400287170c860f4c1df8c3f02121c7438986ff209a17ac0d68035227a058c2de810f094a12dc3418d310c3200541a58128821f042c084856d021e382a085c0050e2e1bfc37d81090215043e00287170ada190c37d8d2d2a6d03a60028717021215b437f86fb01d21c947fe805308c2110c085c0270ada190c0a640e98212001438986ff021615d4087801d003e0f4c02f805d078e01640ab81691eda565c2a2813b1eca38247a08e6b06960d4c7f1898501d20c6c0b9943106ee3e0a0b4d3db09a6162408480050e2e15b432187130dfe1bec36e86b70b924d042a6845b149612dc172815d0496) (q (ReplayFast.packedGroup 6 0x2fbc3d79694842729ec2c7420d879e484400a411f879e03ec737805b023d082e34c8205800e1b9a0afc6cf20c62164aa7815f0dcd07b62dc8b8d043a18949c241bd800a15cc5a180fb079e02dc05c93d71621047e08f84fa82cb04f4091c21d06320c9c29b87ac8117059452f808b14c2291c0f6812314720dd4b51862911962972091ca470116298400381ed02ca297c3658e8b1c4a0bbc105408b82ca297c045804324221c4c2e186c502462864944844f0379048e52381ed009a059452f808b0086502c108871305de47bc51c86db20d1022e523820514c2059452f808b1432048c52e899d03d9022e1028a6102ca297c1aa8a5d0b72059452f835514ba1b441b88285009a0f74002808b14aa20840a48a5714b207a4336857714723a24183901516690816109820d040a0132109c62f03d90836365816514be0134a9c84e3143228e459a83732509082e7df8a18840f15742bb945682cb506c0b24205843a07b20fec661064505965308a470c76004489088610f8a217c40e88551fb2226c44b800514ae158419186610086007c52c838502ca59f20fac825043a26ba0f6d41b142607d437b81ed141a08145078d770752081c0fe4205942607d40f68a0d040a284400886cb25ba0ea47d5820783ea0c5c57d4205942607b45068fe903ea284c1028a070b923e4457d420583ea13742af8047258e28220fac1fd03ea1bf455f81ed141a506c50980d9060e07d437f804d000e54e45008353111e360c3308a111f42294475241fd83ea1bfc37d941b142607b450680d9000e01345038127074633f20fad41b142607b4506804d01b2001ca9c8a0106e23b045038a6b0292049c6588e9519f907b600f941b046a07b20f9c211025a50fa0f8c12d130507b65098a07141633a402640c987f203220f3ce5726fd048e3398122808b006c0224135826a3f120eec5c9162907663788bde823b047492141cd8b9a40920e4c55f253d039e6d180e6800719f400141c789aa0e7a0e1c3f311ed070624185aa8363159414b8299132d06a609988dc833b170436282f10212383c424830707d9063ea0d817683171aec5ad417795a605dc565818b02ee2b2c569818f000e03640cdc01f0085063e54c8ad32242215c0bb8acb06e2007c0218fc106f62b220c5ca87003e010c06c8fb5153103a636791ef06ea084407441778b1a2a64569818b046a15cc56588c1008603640bb8527140a1b8426592af134238ec0b58575061209241a2814f86e6053a0bbc1772242217c40e86cb008603645658ab9117622fc84d8a670aea59ec502418b9c862b4a0bbc00700222aa406c88cb0086344c6fb83cf042256ac48740e99bee1ca202bc04328362eec5548bd506961b2c00a940b11962f44a20862900123a2c781825d1c7237ba021cc0502ee015c61b8043166603a45e78005031631040c78c550d96001c07f87d524ae215c33187a70fe2200c9118b890c3a11d418c9483043e4faa0c7c04316662b34177819b14b60e243de87a7031d066e0748817179d063e5c480431666015c61b813729a20c620c5c575000a3764a6f8c4882ef015c2b38c3681d3015c0748b8880af015c5e78c050d8e05dc62481799b120e8a0bbc00500ae2f3c0bb8c0480af30140218b3300ae315456682ef0e26236452d8b890a9e3eca02bcc0512f225f436580072242215442f88611fb220743e280051882015c624967d1bb21c3c0b2c37903e1015e00380051882010c4bf8561129e03cc38a4043980a010c4bf817918aa00541aa82850316063c0b292c11386033c071867705f204fc5ef8f1f1d66015c35886ab0b9e22ac5e981212b99063e021817918aa00541aa8bcf06ea1acc93d86690a8a3f7a0c5c0151d320a1435495d102c905e60218bcf06e200140458c4902ef376445640e98c3a4e7a021cc0501d20c1c62a80430af605da074c0e918a20dc40bc808b18910626a2181ae82f30dc44f1830702f20a1493c92c106e60624446887e83134cac72f86691882151c32d41798e261b44629866b000a0f746208c3708a6146c44140e986aa46ec021cc550d96001c373817710ae21541b988031fb24fdc0d180430e2e31240748007129e15740bc40e998a61bdc0028c411bb214fc31e967c808705dc1b993f703461b2c00386e710ae200c1b880e90dee010c0028ec1189231046768c3681d3001c1b8894f000a3b042c94043800e1b2c37388571006253c074804302f3001462040e98e061c141b8871501d212cc620830712fe1b8407981ed292630da021c30702f2010c1b44179860e001c36586e710c21f141b9837d06fe3f7c1c1866905d61c5c66b86908087001c2b085330d961b9c42b88030fe21e9c3b7897912fa068c0bc8c3724ca2e2430e81311aa20c646e7948300860e3c38c4179875e186a0bbc0071c4a30120b8c2a70d1a3874349410fa0ee0dc424f885b021d05a68fa8eb482b3011c776807c828334c459a40d781ae2ea40a0835502b905060b48bad002a00440ac892b01ae2ea40b888d3174e19840a08157224905063638b8701ae2ea40ae8529287a28bc1b884cb0286050455641718dbe2eb45c3815d123a011c03e92b90eae1bac5d388570d8a17049d885fd0fe2527c1d48cf3044e3b345ce416981ae53620acc92b02b22e9c330941b175a004489088572402370a0acc0d71752) (ReplayFast.packedGroup 6 0x23b414f82ef118908ee3cb806d012e09cc11d88ed274a231211dc2730f2e01b404b809b04760a8c9d288b2847708ec470418b8ede026404b818b0f2e01b404b809b04ee2444ac188c484ef027404c880324ca1dbc00f800524de26d2139c803013202744cf9265000a26e2038c07103ca005413b8273124d09de03881e5002a09dc0ab890304f20794038827702ae240c4ec8011050e1bac42b880301320274932800513810a1e0f280150a3209e213bc1e5002a09dc401857100e207940088099013a24aca9c8005120627043ca92650d8e26a213cc031135101c60f2801500e203fc42b876f13d2007c93789d880e3079400a807104e720f442c80fe80e3079400a82731112026404e80710b6e1a5434d869d040a215c3d3880304ea234c00f85fd008e08442a08313000a245213ac099013a00144dc926517d2267a038c1e5002a09cc444809d0136192c32686630cd201c447c827504ef215c07f4275813202744018371000a26e493292a7133e0dec4e6407183ca005404a85c10bfa4ec40848071047909ce04e809b296109ae0f286cb01fe09aa137c32528c909ae0f286e71c6a0044465888884771dbc04c823a84c303644a2954f1241097e108940a848707e405b412f81320274097418b91c23544476412f9222499448a406d83ca24240368007000a256c12189570ae6097c472812f12d654e407f896310ae007c1e785c30f4e257c64989e0825f097c4728909025e00144ad856103ca01b400386630315097e484800512b6090c4ab803100d904be484812f12be007c12f412f84222424097825f92c6087445c412f9212079467489570ae61634371824d12da04bc1e7943f03d22d0c4aa95f3277a0d4c51d406d9212079406c8015126a258c2e1801f24fa257c4aa8ce90a4601b44ab424381320274121425d8ac224520b7c60725aa00bc100816e83cb0794389884703cb026404e81e513be49bc3b6906f000a4a9c4e341e583ca00144e341e58e2e026404b8561278a158404c809d24ca14fc2a089b10aea13042b78fdb17922114b3492af03c9092604c809b1a2e254c7614243a4ca202c3ba823b812e354205dc28504b23c3405d865a83bb035cb448a8a82af036400386652a72077410c815710220ea400381571b0e12f489241dd81b2001ca9c866502ae2f120ebc6c1110106465ea88ad181505be2e88b54828b0d440f48f028277450415e40dd8062036205ac035187e5a2a027c85b040200d2018c5730d8e1b8401884cb2042013c030c87d046100c6018816b099648046c391f307a20182018d43d016a013c18380290dc2132c36393c101ba00c484e85d31a221442018c307278202d401883531285037618380b50dc21b1c0e3406186e20d3418386e1099614449db83952b2e132c363819100c102d605a80d180ba024205ac029062e421c2b989f2809f0c1c9e080b51c5e013c0188352816b013c18393c10b8e132c01886e125ae0f24952833b016a4074a6280d31d5e08ea05ad2d7009e0c1c9e085c700620dc41a68eaf06a5013e2b986c70dc20c1c265816f0fba05b49e08371009e13e405a834d04e5013e36386e1060e132c0b787dd02da4f042e3959d028a016c09d4031860e1b8426586c7009e00c40b58b8b068e0d0484e8e3a8063013c45384cb2cee00c4048c1910289013e37086d480631b84124402980521acc0278309061600c4048865d014600d430382d28123029443a404f80621b1c02e805b00aa15cc6be84648063132c198802906120c2c1b88031069a2bd401a403180521acc378802906120c2c0188273046100c601483091f5100a601488d5006251e496040318052132c96a93c10b861b841b886c703ba075c1e5938701b900a637093c10052170c1b884cb0d8e013c1a680dd00ba42e2014d3c10b8605b40188029005e132c370809103ae3adc3a486ed01a1024637082430122092636a92288123006c01780290062090c72780911f0207a4a2186c701a20d4c1248efb14763c0c76c85dd0085090e265819123e5075e370816d048a135c28781911d0200c400d96270e92107412e86c30e02075c5d5846119ea4f8c0cc80d083af0974352816d0dc200a401784d70e920644740850f03ae0c2c12183630cb2056c461910e84871a943708243068909760b684d703221b84b13841d048a143c0b684d71d0200a4370825d2aee075c6ad871703d6531477a80f708b50976014801b09ae00c40b68749005e36dc7394245883e589a068c16d061600bc37080d11ad50646122819102da1b8401784d70e920c2c12e86ed01a10976370816d0616489c96d4037806e2b1a122c19100620914442816d0dc21b1cb13857319ca09248dd83528493135c1858d1116c509160c883cf029106460188029005e35a40c888ef04ba09220c8c191048a097636285eb2ac90916017801b046206460b686e12c4e205c20e84d70a1e00a4017801b1d4209140c8825d06161b84ada816d0dc2589c2458fcf000a4c1a12ec24f2c220b5c34742498062006c2c089ce848b0c2c0b68031003600bc0148d690dc2589cace83eb0b0108f63628cf31c0d08ee2e085c704520d4c7b3423983d2227c73d42338b7218942584201840207fc6c9904e845f0f5c02c82bc82cb0eb40b2422b862e011a113c13d16d9087e37b80be81732d0c05c42158df2))) (q (ReplayFast.packedGroup 6 0x1acc2f68273072a142a139ca490d661abc56289490b7909ae55b8aa720f62b1a130c1ad12a109760188c0284930014683802683bf0dc477182db03be07ac7d6837f06d108ee17d96ae83f316fc30140bf95ca02fc54e41138a46145c63241078442044a057cabb015e01f40028c0d2836305c124823b020e170c59081f9182638d442b89e10f4e1a7c7d18b74820f0924590941b182e02bc023810718290926057807d049215dc0028c0c8493506c60b81f918262aec3149257286219a46d48373200d02be55d801f182202bc10e8b74815f58e460b825d177a03fc42b8825003e30440fc8c130c4209242dc89590bca18041d48c151a0a59d4057843d02810976b1c8c17003e30440fc8c131d462dd2124c01f18222c845ba82210476305c0fc8c131576511c41687af18ae0c645de960f1b3508ee6088b210cca07e460986f5157507e68dd8c1703f2007c6088b75049237d460a8015002203fc42b882504761802124d1bb16ea305c0fc801f18222ffc3168abb043a0924590912110ae0d544128601182909268dd8c1703f2007c6088bff0c5a54e45ba41f992b2092460a8ec52ce617248dd8c1706aa0a2c590815718221b140fc81091c1d092631d804704922c84331941b0646305a124c63b16ea092412e8c110b76506c11d8faf182d09764ac819c84932564330819d182108ee10e8aba847341e434f87da815b02b43464237a006235c2f9420b8d761fb2102c52300f90796183837d04964eea0cbc6e32c8a055c5a0402380464162025c0230095062e01182c682ff008c38f414d804642d2097d411032e015208fc4312af5044e33285e281fb2ec460f40e79676055c62f40db827a3e32064cc7f19d2318a05fcce915a902ce9008b90813b04f4753409b826e277204cc0fd1e05025e36e9404812b227c003900081172f04553407b8752072202aca53009a1b0403d8a81011629f4330800514e6158437c87c500aa0e2416280970ae62afc36086f90eea02546c74097809a1b0403d8a81011629f4330800514e6158437c87c500aa0e24162877514da227ca978095837608743bd408b80f6007c0388573023d01ee03d8a6d0ae61b1c0028a730ac2013404a8a23011630e453e408b968615cc2e183cf11a649f400f92c92be6022c52181e9019102561aa88130f2a03ac1b98a7900aa02367748e5e80f70014539804d098604f403d8a7d2aba3f0451187bd06e20a141aa80eb0b72237c522830720ca3f4c7a394431eed01ee03d84dd0b8649f400f8cde80f7013409e800514e6079c7548a450fee0c1c3e287af063208447a3807b144501c61a9807080f7085c5094071829208e2036d279050a0dcc446878080ab0e14529402383ca008c42b80ff00aa22dc036837500464bec03640558046215c13540238046079407f807b0422015413f807080f701ec02a87a700e2079404a8eb504c101ee01180ff03c901560118055012e01ec11d827304ee023204bc21100aa008c11d808d83ca37dc89081e480f7008c3d381e511c2553c189820b11c501563b7802300f6079402a8157025e023444486cd040a0832046c76f004601ec0f2805502ae234c097407b80e20dec03d808d06b22222046c01f03ca025436686e70c4e05fc021407b80e2079406c8307297624fc4444055a4de23d2011c05500461dbc0f288e100f6007c49080d90cca001c4a7800504b901ee0f2926f0299015601180bf0ede2b8c089402381ce02fc02a8023079e08b2011c0bf0f4e01b402a8211063204b4189869f01ce1e5c04b809b004601ec4799581119101ee4018099013a4a1a02ac0bf0ae601c407387a700f60f4412d8c9300aa110c40187970132027404b809b011901562b987a707a2324c40187970132027404b809b114a0154011808d811a0a8c94388f2811b026404e9287137101ee05f807b017e039c0c580b30ae60254038808d05163bda059c09500e2023414580350602026404e811b0166445476486c700e21954964954b0dc209d2059c09500e20a2c01a811b1ad207943718099012e323c71e865517d20d42046c3010d3a01c404a8237049202cc68b811b01b600d4964808d04e9092603880950132027404d8ed10cba046c06d40b380e2025421e845104b609d40468035023602cc85880cf049109d613c81e4846f0c0434e857303ca0254a1f823704ea114476d808d04f303644a24275813a026c79983111d3908de04b809b1caa0c44000408d83ca001c0388095005e20d42e8820f0f3208dc44486690119062e0f280bf10aa3f6442e883110061e9c0388095062a04b4a1f818b0d62134447d8799051620d4334823704f2001c10788890d9a2df413a427980da079406c94e51289062e05f87a7062a04b48f9412fa4de2732073c06d017e21843e287a700e2025414284cf05d201c41b880951f42039c142821106260bfc96081d50311039e7098211063204b407340bf8ede01c40f28095031604bc7d080bf133e170c75a927d1222007c003897324de056205fc1e5025e0364003818b10c21f144c9891110061e9c0f28099013a0a1c1088313017e1a7c37b8540825f062c401876f0132025c13c8d51025d0a1e03881e500da3dcc06c427980e202547d0418b831608ea13bc09d0132200c93282110f2e01b404b809b053e0bbc00288c884e71e5c03680970136) (q (ReplayFast.packedGroup 6 0x10a41a98fe3015a040c68d40ad8d4a1a8c35482fd243a56bc19e801480db02b4257806d0d8a1b0c2a284de815b01b406086fb20e61b1436186c7045a137c1a5906b1a5652d47f18a8f197d01be02e879e80db030435480692776489416c947d296a1b1411686fb0d4e02b4957806f269d01a6060955326920b5c06086c50d8e094c127801d005e01b4196906b01c6052c66880691a31038e36382d700da41ac19689d080db1aa436389f102960e9491292ac80af1af433289d68087506c036805701c6010c0cd80e90d76036407f88571066224c33087170ae23f0461d86c7251103a649581fd0335010e036805701c6004437b80e90086036407f885701e224ac08796671705043e70880fe81e301b4074810f008503a600f80e3824240140368057002203a40218121008e057c07180311dcd038e02b80e900860484023806d025203fc42b87a702da03c407d812d01c60c620b6d0050241057e27181f30d9104860368057024203a402186bb025203fc42b87a71066057c3318b3115fe33a411a8b2c82bf010c626892b166e33a40c78c3b042e513c07d412980da015c00a412181d2010c02b800881d3015c03686bb01b203fc42b885901d21fb4449866112563f040188c3a81d30484036405780ae010c03680d900da015c07480ff0252215c0af8b3506e63e6c33488a282bf010c4748aff1f8203cc5964129808601b436580ff10c21f1442f881d10aa3f64003812911ce2cc458f83851d1600141bc8b2f2cfa062c807412980da03fc42b812901ae3f04018807c825301b407f88551fb22184003830706aa0a1459a888d06e609746038e5f063e3002090d005021f5ae40bb40f18aca2cc2074c0ff10ae001c02186bb0cca1e4cb1280051709015e036805701fe215c3d380e901e2063c10b8319003e001409e806d01fe215c3d3818f1f461a7c2e1810f17d22784619410f97d201f2078c01f01ae242c07f88610f8a217c40e88551fb2001c0028b73170a59f47128389201e0de40c540e980da015c00380e915fe2dcc7df8e2481d3007c03680570b8603a45988ce917d22cb2074c06d00ae03fc42b87a70b8647d436282f10bde084418982ff1c51015e2e195df0baa015c074825f003e01b45b98c03121d03a62ea805700da007c2e180f102be21ec07494e505d619a434792bd089217b2078c06d257253ea077c5c32bbd038e10b817680cb159c032406d971e1b040028c4700da007c02180e31672199411085612aba1be46c78c3d0f5e04b4189869d18963ee2071c06d1faa01b400f80e306e20dec61e8b8f00863f0443c80ef18b60d5459a80eb06e64232077c005188e157c261806d003e010c5c786c10cc201940778fee80db038c6058b8f0d820c1c0028c471316313c2ae80f1021e010c2bb806d18b619842558ca90df2219c83e81a306f21f14385818b071101b61aa806d0da203aa087c0e3131e00242e18e13293e0bc411e921081e32ce46058c4f000a311c2ae8b8f131615dc0878043031e085c89787bd0f861e9c401881d1f460c64807869f027a124c9d580f11879043e36086650442467c654907d222e1ef41bc86990712062c8b240e3971e2f5418080e30086302c1ba818f043a1ea2071c01f189e00146238577032103860b4800881bf09b449540d582b2035a05cc37301f1028e1868640812f1474102408f96321924a9c859280b31924419403fa59209342b9943f079e02e2016c51d024d006e8298594803302241a740139c8a08ba004c2f10d8a0dc400c8009061e04a2004c00906e2570400f8013090200142c5401385e20dc4362800900320674ae0802d091e52e4004848f09160bc41b886c5003e00640ce8f6d003615d41a9803f01d6004400a80310026337c327402d86e237fa00dc00900b2006c36282f106e2006401686b30b823db2016c37105e217bc0ce934d049e3f4ca2040198146006401680d5157a09ca02cc01f12ea494c0e8801f00b240ec0f5405983a2007c2c3897103d61a3c0ce956c803700241b8941b003600f49ec823700b2023c4b482b90696122c282819d23261824347408f812e0024a0d8371007a4f6411b8059057a00541a5919101d655b401f401b8036506c004837105e201641a589d5136e067c0d0822905f2037caee8e2080b30bc436280588037506c004857505e21b1400d834b00b326fc18386e10eca4eec714819d011e0df40b586b113ea1ae43a58873034e1a3a00dd099033e005455b8151154e1ecc563400985e21b1400489bf060e38a435885c500363d340b693b6803717cc1e980090e9626fc36282f1060e38a42e089cf1c0900261b882f100124bfc128926703390026013837105e200242fe874b0bde17cc35886b30d56171402c82f914920aa4071801b293236b41f886fd01c249044e940e38b8a1aac35880df0a2a36b491589a480b30dc415a82bd2b1e09f402c851501bf3b1c51f400984ea25a40ce800901be038c13e813f042625a4114801506e21b1461f8f4d0b7a3a5c24f810f0242046c833868f0e260ac42d0834b095e290c097400984ea25a40ce82290422009c178827702e20aac37e871304263d3413080090bd648f2004c5ed24fa0d2c004801501d6563c9f7803f04d655b445a89b684ef08a41b882f10d8a084c139427584520dc417886c505f20a9c52486b50d5e) (ReplayFast.packedGroup 6 0x1f1467483851f7e039a060c1150d960c1c07f88610f8a217c40e876110ae1e9c0038565070a3c44745837306ee0de459a9201127e010c4d08523092a166c24b80c111e228740a68133100d03060ab829912c229c205fc03f0d96170c05980bf00ce4b2402182110a4607c4a8b40bf807e02cc02385c30baa18ec93e80430a461dfca39885f10c220743e28ce9070a426c2cd899106ee125c0258667225e02fa01fc0b301820024121805b007e032202dc009048606f41e780fb02862c4201fc01501fe215c66a8ce91a7e2cec1e780fb1622016c01f40c18aca005407f88570166335441980e9018203c2074c01501d2198407a40e9802a33a40188c5e8167335484580b3002a24ac07f8857106603a43308009173d02ce08c8b6929f6148c28c80b30085046607f800710c21f14712838906e62cd458182ef1539045602980d917c902f61b88fc906d60bfc0d180bd062503d601880c881e32d347da8c8481d324ac3318b0281c747d463a85c3099615cc12b8e3681831bdc0fe8b4a81474fe45eb407980f22a7204ac2192b4d01d63a584af24fa52041e28a7b0b8612341978a6880df198408a406d80020e8a034c5d1005e0a2c18680a302b6366202ec5d1005e00743cc40538636036402886cf16f60c040298c2100d202bc09e805c80d34b14096805da0da4242029c0051836259400a8ce900a602bc00e802f0ba248043cc80430cd2148c2bb88a080a725946748d8b015e181c52740518636005402996a706360364371805d00a2151202ec31b1195014e1ba805300d20bac38b805d223a3f7a034c05306ea1b3c394805d8bea1b8c2a280750cd2189c02183750d9e1e0c77840538bea5a9c313804300a612bc58d4053a4022a3a028c3750dc641b4a5092012c8900665e18015156200641b88b1702aa38d447f8bf480332ac400a86cb1786028c00c8b1706aa0a141208bf506d60bac3148c088033000455886e306962db45e1828f05de085c002822d17ca3cdc1d1914f22ce2fb42c58e84800301bc02e870301820004362822d00a2492c353806902764424351850f00ba030438180010d8a08b4028924b03fe36e40c980690276442407a935d2312002c35186a912720d1404a400180020ab46b880010032030402e80690d861b1c0298d471a66099456f8aa7026e01540ca8d2080a70ab4000c6c700020524034870300a60af400c86c50d8601b2029c001237a0172000c0010032030402e80690e021b1435187030df61b0c353818d032633ac67881fb04ca2bcc2ee95c919ed000602e80690e06014c305800080a745f402e400180ba4f6402e80c101c6064c0c6801900a6000409580190d8a1b0c7f1400180d233ac67882970001014e021805d0d8a1a8c36186c70d4e2d745a28fe5075a33dc029879f0a21038e00c80c100ba01a436287030d861b1c1f093ed057a227c071806c8033030402e8019032a1b0c1a9401994fe006204ac05d018206343618e2a8033030402e87010e061bec00c8043012a064c67f851d03f61b1436380110c5a189c3398c6e812b017438080928033025406087010e061bec0718cff01e203a40fd81db00ba1b0c0108011000e2a6c00c88ce81d303c406080e319fe1a9c0748749153503c606080e300ba1b0c0c680e9000e38aa074c0c101c61c0438186fb03f5025602e86a30d4e025485e812081c7017436381930291025607186c700ba1b1435186a70086025c04a80e91abe014c3cf850a81d31b1c04b8d6d1a46102c06a40958d8e010c04b80c100ba1a8c3538cab012a063428740958d8a1b0c3638d71012a33fa071c7010df616ba060c0c101c6017403486a30df61a9c4f8818523421a4a071c05d00d21a8c36386a713e2592408c8511084237aa060cd55008603046a784031aa5030602180c11a9a103c6a940c180ba1b14363969080bb0484257805c80df01a437d868c80bb017406080e3008601bc20284170966358a02ec0e3008601bc02e8120818301a46f586a301c61a9c060804300de1014074851100bb106c02e40e9855a1b1c3618cdf0a0a33e40c38d4e80df038c090806f194604a41568ca1030e32ba037c04302a201bc65980f1198101be07186c50d461b1c35382ad0a2201bc65040e3997a030403486c50d8e038c0748d471abe32dc1ca850519ba22147228d0d19fe05c40af8d3281d332e402140e39aca010c2038d7081831a8c353850b024212cc0a5816d008603a407180c081d305d40b6814b024201a438086c50e061b1c22b839513362214722801302e207bc0748cdd0ef60afc5488d2082eb05b4021814b00d2351c20d8d4882e309a41318d3682db12bc090415f852e05d20a5c6a30d4e1164287412980d232b438186c30d8e0ab4650811929864c2c64f82bd194e0a5c65d81c30972010a090c0691bd5043e1138bda81e3103c2098cbc81d3010c36380972d3d017638087030df6010c07180e900ba0ab40fd40e98d8a1b1c20e879e81c7106c2088d60818332e46af406980d2030466486c306961b141168d2b130a060ca9483751a9501a666486a30d521b0c03482d905ae56d2034c0c122ce41ac7db8dcd194a0304a3e906b01c61a9c034816b0e92010c362822d05d61b0c68c8d1f1fc6261420b913881c71b0c6cb40ad92ba055cb16406d9fc633aa034c06900da1b0c06086c5045a)))) (q (q (ReplayFast.packedGroup 6 0x380a031d2d5083e5a0201ec06300e603a40268087032a064c044803d1f9e03bc078822501ae146407f885d0f12001c25e80af172a025458040f181ae146407f88610f8a08940578913074e31847a340ef8b1e08b4118935d03fe31842e889c303b103a6371817306a5018e03180e9007a132c269892b009a148432481fd1729018e07484d709aa00f407f8857104a001c0b58087032a24ac03185130aea03bc9dc83a91bd103be07f88551fb2248cb198035039a2eba031c42109fa16b403180d681d3000401e86e101d259fc0b592af0e920f942ba83070d6e174c104814f277503a6371835281cf14743958dfa81b715b401f40c5802a02ce05180e1014602cc021801f012e172c33486cb24220ea400f8ebf20ea00fc42b88550fe23f646f0967d00f902f6465801481670834051c0d9001d0066000887d23b9003e029804301460054265800f17da148c3bf885f103a426c47e8575256e00fa007c0a3258a1c5c3198bc9001e0062051c04300a62db41908bda80ef47d47d040678d8254d202ec525008500fe01f801f00ba019ca0d8c8680cf00fc051806700ba01dc5d2960f16d20276000817880ef017403b941b15c901de01f80770e8a010a03bc07700ba2724033803f013a02a62b78078813b18c402e8a3d02ca319203bc21d0146019c01f960f237601dc5f38fd529d901de01f80672c1e01dc0f6862512821ed42ad8079139501de04e941b00ba00fc5a7866500ed028e02e941b183d02760008e99007d019e02e8067007e58e402a409b875a010a02ec05d0146026c2c9809c813702cc04d80a901fe017442b803f1f82318c0fe855b017902ce04d80a9016603fc02e80a310c21f14003809d0b26087c04782111ee50276000805d01523ca404d80ff0146215c3b78007007e15c405e8c5f027a02743ca8b49017f0a740dd40bd800203fc42b8fb51f8202f2059c00101fe215c003809b00ba00fc0578fc1024e027406d8c1b0a3a084417f80430dc252b47168b2927c21ac49a140a9807e007c08a409b807e02a402e8649007e036479486650bae2c0a02ec03f00ba026c9b286068137000404d80d9000e03fc42b80b30f2600fc2b78067017d0176000809b01b2001c07f885701661e4c01f856f00ce017405fc79514390176015803f0ade0172059c03f0ade019c48b80790099026e01f801f007e15bc03389bb14e201e602e8606809f0dc4027405d80021e543508fcf1c1a0172033c0670086480405f809b007e02cc03c40bf813600fc054c01f173d026e03c8067008605cc06c80ff10ae1dbc04d920105a219245c881b5037614840d180be813701e40338043070e04ccb5e920115a901e601f807902e6031203cc001007e15c43ca80a3190e2e940338043169e4804aae8c6480ef007c6434067807e026c571806700ee028c64380790266026c0b9803f169e199411083190f5620a496c80eb168612cc38b88a31d0e0cd40e084468147007c01f407780f204cc365852900ee02a4a8b87bf29d641d411f938910ae217c18183050ede1e9c3b08aaf02fa1de40e280a3036502a601f801f183501de29480790266036431680ff10ae217c412876f0f4e1e4c8ba87610262373c111878f030205f403b80e702fe0eac37b81bb036a02a40df87630e75039e39f8767109606cc0df81a481831dec0dd4079813601e409692c5007d01e60338ba50d9614a483a885f0ec201e40c040bf96ee1b2c83a88610f8a0e141b994eb28e653ec14d8b6927ee2c0a04dc06702e60b4404d8b77174a1924365852920ea215c42f94fb0ede1d840da817d037e044405140b3803e02ca051d1e10349026e0b982d100ce0fcc051810d147a319404d875d1bad028e000803f0a524a5c42b8571014618b47e08793017b1e5459d40a38a5208fc05140b3870e317a051c03f0146001c093801f18bd019eb1c803fa836335401f8b771832307c67480af017a019c60d811502ae02ca033cb7719d202bc2e180672592010c1088523121e2fa45df40bd96ee33a40578015183a03fc42b8d3f016700c4591403f807e035c64080b318fe004405e804700fa05640fe809d008631ec108874a817b31fc06b805b18f61984b448ae0816700fc64080d7016603bc05e804318f604540ab862d01fe2d1c42b8861104a1f14142830706e20d54832836d1fda3d1c63e8fd7042216e417184f6817b019c63d811502ae2d1c142830706e241941b68fed07863f5c27b40b380fa4fe428e8043152e31f40598c7b1f821e2a059d40b042236cc04e403f800200fc5d28967016602f42e180bf18ca04f49cf8beb0dc20c1c35b84c10182032693e80428183319409e89c5022613a43fb87f10f8a1dd43d7881915ca0e141c481bb06321654080821b225e0bb41bc857910d902fe05980bd0b8600fc5d281f1273e2fa45f540bd816600fc4b38cd5191600245a78663017d02ce66a803f0166321c64586611952259c07e82c505d637cc66a866119520dcc5d2959510321be43d787750b76271414780bd04e249fca3b89fd06f21c242558597034639e46a181391bc502ce01f8c87016603045a7837113922e940188beb273e2d4c096816f00a9030601f896719aa199405fd5a101f902ce5d28c65016655745a740b3974a04f4059939f17d502ce59a83731f8d00fe059803f017e045406080ff10c2) (q (ReplayFast.packedGroup 6 0x480406c80ff10c21f1400d8211057a0bac04780d901fe215c7e080488183036400380ff10ae0124257846507523174108801b22f20f1c1dc8c6103ea20949dc920110c21f14056c117015e3d1c56e4059a40202b402c804901b2006c37180c1012204f404040c18092036407f885700361b8c8ba8211050a0c1c1ef92c106aa133c1a980b1137e0dc40348fa103aa3f5c08040ad8036175c90086e3008e03640038353129e07a40a48661146a39ea024c0d900b2006c02480d701233efc011408f871202ba02cc5d70035012602c80d901fe215c412892b0cc2001c9dc83a9009208ac936404981fe2164024803e80b3023c06c892b0cc2006c0128058811f0dc400d40739a0a0acc79f405981fe215c35d803100b1012635d920f01ad00be1a183e8804703fc42a8fd9000e3e6c8498e750cd204a200ec551007d006e00e81570036159437b81dc8037175400d801d01b2008c08c80ff10be207447e80ad0a46480402140238dc6006c00e80d901fe21843e2885f0ec2215c3d3876f02ae2c9450f838507120014162803f0d961ba40409201008614a40ae813322ea2abc060401d81b2006c00e92c51a2a02447c0401d800a00fc2b080d901fe215c00d919f0ac2036407f88610f8a215c3d3876f02c2008c0578b010632087400e838480471fc47548fc10a42013200ece4b0711006e00d85d500023f3a00dc01d01b203fc42f881d10ae200c3d388250baa0124002803f026e00bc00d8022803b0364183801d009f24fc4d0401d803a480402180050d4200fc06c80ff10be207442b85d50d76055c7cf883315fa2d4200ec0d901fe2164003801d0baa330c1058005011d0076027857101b203fc42b87f10baa001401f8f87003a010a027c0d901fe217c40e84dd0092146484d8137023100769688001802600742cf85a50b06168c09581e303c205ac9b280e500c613d41a195d31a62079434886b100010076a6f8013803a0454095816b0dc2001c009816705b604847c940138256007408a8013005f0c1c371804701fe21547ec885710061e9c3708005007e3ca401785c9007613047338142805f02146618ce90275004e0958307003a1b840b5831d032a04541b881df020604146d783eb0086004c44c401d825603fc43087c510aa3f640b586e1000e1b8c098837105b6007418380730cae03dc08183731e120e1407885d300d600fc73a8c2319b50076098812b003a00bc0198309029a080c035804e829b04ac77182db029a04c41b88657039e25ec7b8414d932a04c608a8047025603fc42b876f0dc604c42ba9463007e04dc53b857701ae02040a5c13d185104de2bb8049808e03fc42b87f10f4e001c371804882630454023812b01fe217c40e885710061fc43d38825000e1b8c00d814b0046012606b80811e8a253a011c157008e165409b8197160223ac1528a890e8639c409883190d3e0c0c0248023071e00149d5803e8297011c07f88610f8a217c40e88570f4e1b8c53b8143026e2b6489780ae8287035c040813b856e269a09bc5190b29006e0238007012e006c06a4115825605ac370967b09960744a629371022a2682095c12b03c2078c06c8053178600540518ab1026e2a5c5fa4137928e38d431488611c4a1f141b9912f162e0d0c803412b82564804051412b81b2014c5ed8bed19d22db2094cfb1007d048604b80430e920fac7b441158ad603f203ccc2d176601e4639813d02562d74002803f0ac24e7c4438bf90376048409b407982562d74002803f0d8201e40949625022901e6095800500f200fa063c133018d04ae2eb812b02760a14002803f0a1a22b46ed8bf903461f0209dc371000a00fc4f785d7192214344568bf90dc20c1c0188c73027a04d46ed8d8514fa068c396816b27ee40f412480f1095e0dfc1408e8d094e00d2092c125110e265a09bc6c1233a24041b981b50376068c44393f716b904563de8114825704f44218c72825332445ae8573185a2afc092c6f71dfa06ec3b8877320c61f0c18c81b1071104863b88773203d0466002803e822b44bc579407995e62ecc29989ef1fba15c408a87bd0f4e0c64099813d14fa01e46394115a25e2d72089cced015d044607f80c4800300041f7410d80022ab2080c0011ce503f6000882281f7000471440f58002292a012c001004903c600081c681df00043ca40e980023b5a069c001024902560008d0a81130004ab2406b80024efa031c001251100f600083988077000435b400b8dc60d4c0ca8193031a002c01d803c808b26fc59a8285028224e44bb403d8a26018c043857500023f3c02380ff10ae200c54b967f008a054c03593bf0de2130401f80950eee14ea01dc00b007a06540c980630112107c7e79211000e00ec1168ee513da14641528b7e807726fc59a83e71a6100ae000802f2aca3a3401d90108017002c015800508420224043904501a6432422f40d387ce0fac039c371137e34c432b402b895e0004043819300c6002ca5480452cfe134c26a8d5700e600ac01f84c10aea03fc42b8803245a117c023853d034602d43924073806a409c069858b095a48b2005c6e1011206340438423083e0914a54967f09a613540058035204e027c06984390b15002e2ba818d00d6073404a80e9001601ca074c4d327f60ca41238fc909ea0bf4347893d221d02569a68073829e) (ReplayFast.packedGroup 6 0x2f60008c2a8173000451e40b58002326a059c001113d02b60008cc68153000479d40a38002259a04fc0011265025e0008c26812700045c0409180022dc2047c001173502160008c308103000463c407380022ff2035c001192d016e00089fe80a700045e3405180022f82027c00115d901360008b44809700045ab404980022caa01dc00116c100ae0008906805300045f9402380022c7200dc0011619005e0008a92802b0004553401380022b1a008c001156d003e0008ade801700044d64007800254bc63c4003860e00ea000c0110002392400880012422502c00a82f10b86527c8fa823d0189000601180150006004400d80130002005c003805317862fd4005862910ae218484887a70f8a0952005c0030036004c71a8bf4800f004c000800f2402014c0874001802200540148371270e004c00093cf01fe217c40e88570fe200a41b880131f4201b401f895d1d5201ca000c02b01fe215c3d38011002a00a40038371000224b4024804b00163c8a024c015270e008c008812d1f420c5417f8b128057004400a80290086001c2eb809101a9008e00a8011004600ac024404b82d600040cc40498026248c01483711f422e540368085007d00b62bb80588057004400a80232816484417885c3293e47d411e4023802a004400980230056248c7d0402b80920042011c023003e035c01180810029008e009802c802b004c00a8023005600b60298b6c8057046400a802d008603fc42f881d00562bf40ae402b8026005401180111246000c0168043005612cc0798e87172a33ec07383a907fd00b607f88570f4e000c00a801300462ebc36686e324022e54002803f013e1ba40a1804d0e2e012a011c011002a008c71680b323ea096c1df85c3184a318400f802b224205742e18ebf0dc200fc01d84c113c1008e00a801f02ba014400885c30006390437183070172008a015c0150006006c00980070c5201445d740158006006c0098015045a00ac016821700b6013c003862900a62fd202dc0130dc605249e783191d1e1ebc1a7886101fd013e00d802d042e005411680011dc900b601580150006006c0098b59167e29dc3148127005a148438b80431442012e0008cee8057005401592010dc6000c2a280430ae6004400d80130096024c1a982df1441012e90080a3060e013a015c015045a480408888570f4e028c37180030a8a004400d82171f463cf417f804f06a50056008801500a2170c5f4801b042e03fc42b87a706261a6418c8007027a0f540574015803e023c00885c324fa014400a92c9214e038a00ac003224221843e2885f103a004431d801b00261b8c02389f927f22d0459088eb00fa1b3484d83851d16253c2cd837705e6012c3334003817a0c1c0088003050a3b1400840038022172400a88af00d61b7c01d84c100b6025c05480030b921bc436f803b019e092c0158d311cc902a600885710ce61c5c25985b52231025e07f88570f4e1b8c0a1405b8022172401f89e101fd00ae2e4867f0496187a00ac0110b9217f47628109227a4ec4b3985fd1d8a19cc06140118056004402d8009002a03fc42b87f100ea0014021803f0a3a3aa409e8085813e035a02dc0110012005407f885f103a00ac03a800500b6010c01f809700e723f403e402b803e004603b80730022253c2b9800501522afc01580850022448442b87a706321a8415b40a9807e480402180112242217c40e8afc80ef158408c4073802201dc00d802b00e6159c4a74073802201cc8904077805613d40098a770cc6037a039c013167e0554057402b802600ac0398c7100620052039c02b0026175c26e80de8057175c015801506e2004403983072242217441886cb00260014900803f00fa3c6c374857514ea05ac28983d907d6323433581f880e7010c01880d48057004489088551fb221643658371002a0c1c002803f2cfa201431e8f108037006c039802b00ee0022015c01b00e600ac040c009007e15dc74186691142148c040409f8a3238cc94b4073803601cc03a804280e7006c047912110be2074015852300e5023e00380508103170c064401b80364a5c42f881d003600ac039c00511fa00fa00dc02b0026148c28c801b008501663d0803e8057016401580ff10ae1e9c003801f01ae01cc0ac807d097e010a039c05900560c1c02d85c3278101660098ae7158215c44688aa1005603fc42b876f01de0014546803f0ac2031c50680a902962b62028c075018900ae00a802b0093170c93e80c48057004c56080511561006e9008ad88027006c37180d901fe215c42f87f1103a004c0218371005601b40028097007e3e1c47e8080808b15ccafb8eda8057037400d4025937e0d541428141008a133c6d5843d0cea129424840138092036407f8857002604b48ba821d04221e9c90088610f8a006c35d831505fe00946b788330cc202b2012c0d901fe215c0248013025a45d400d856d004a2ba47d040138036004c058809f00b203641b88307000a01b4370816b01e200ac01a80b5035e0a044e14025a402012406c80ff10ae209442c800700361aec10e808f0cc24ee43f683a9008e35bc0398024811f3f0456e4013818212bc02c92010092036407f885710061e9c00385d50dc61c142b8856d007e023c8ba8c5d0752117c21880e509ca004c79140e581020c4c34f93aa811f))) (q (q (ReplayFast.packedGroup 6 0x46a0d8013006a0dc40088211046a01e4a638007270e01a4303401d95c6004e11a822d0023132c00883a921710046008943d025a506c11a807900320074332801300450046a0d8011046a01e401a8371069a50f46c38607075200aa009c66500764e7c0244011a83600641a8801303d23b64a0d82350032004402a4013a83600641a8920100ee3e02008c0c7011a00140088b53002500ae017834d05063a7c219401da83600d411a8079018e17a200cc2350ae6229c00c9229102e034200cc2cd2402540c26580190076027c06b803900aa017400e4019914e04b4018950309960224015803901a20b4c02186e1003201e40f480c11db9010e018804b005600e402a805d006a1b842658019060e01e40f480a5016a177c49f91752be61d7440c8edf0302010c72640a5a016075c053849308c9022601a8079099619942f3401d806a035c9c785750aee022400e40a3812e019c0144087810e10aa04cc66501b1023e047804d042e003a048c6bd0429023603c821d000a031a042c079010a00cc0634085800e16ec330803517dd01de379805500ee3fd46f78f931e0605ec2d185a91d4a034442240779f1e02146f780771f25021604c8a408037170c022801b00071b84001401b81c201acabd4015810a001400d8035003e01e48cf8014811301ac0134085800a006c06b803b2b2a00563de80148087100402140838c56010a040c631008501de20b804280e7145c021403f8ab200fa035c443007d01860d5803e80bf111401f405b835a00fa023c569007d0116269803e805b15940dd4005805a19a40028025200d00b601685d701ad00b6022803f0aba024c01695030076081c433837306ea1c2c4fb8090808b0114003809f1f41011631d8004805b001401d85c3003e392406b8e512bbe00b49e19636807700ec04980450036199403c801f1c92035c0168e51213620743e18015a25e0052022c5d7012600ec06b802d115a02440128b348077001c3318005003500b62ba802c807303f47234005800e0dc404f8009012601e4a818661006a20cc40c8879007609c413380390192001401f806d0066035c04788fd0aee403c95c946728ba124c07280908077540c03c8661006a1fb42dd8093004a0dc41b382ff060e02443698375107e04641b88fcd0986035c1bd808e806f037c73c4035806e00d41cb8561007d00de00280b8806b0014051402f9ca6001a012c025001a175c0194025801a00dc1b892010ae6133c035802f004a02ec0708069006a04fc52486b500c100d61b88069014a02c42288035008a046c041402f85f64bc2006c03b095e0034017837100124e1c00294430b1e080405b80350162017c22f402f801a001c00480790b7619841b893c3000a00fc2eb8047006e0dcc15a82bb05d6029c02784c3005e016c17f8ff31fd61b4c029405b85f20dc4524402fa786011c1b9830706da1be47f981a30eea02b40dc400d807600dc1b88e49270e003411d827f06fe00bc0a0400d86e200ec7249387006e133c006805b0d6a1abc3598307061e047432c8f312a6e0254173921f00c70d2c06a405b86e2392400281d503120db201dc03b00f2002453d940b23ea170c0b480891e9900ee0218005007e00dc2eb83730076001c76280c90c4616e402d806300d608442f2882b0fea537403981c880d70dc411d802504fd018e057808f070a1ef40fa800e80b70dcc1d6807d011a02ba01dc5d706e618ec02d40378bae0dcc1428007000a028c01f806300124f0c03c8661009e130c01d8043006e178403580738002035a01dc37100760aa414285d706be092407a86fd000e002403c8005014609c42578dbf0d1501ae03c8661075a00dc6804063a402016c021404f809e01f201bc0790c6200da01dc5d70076010c142837300b7001401f80a3000e002401980792a0619843f690630fe6016c06b807d00020eb4a41405baa0601e4a6e804f995202ba01dc285000e09c42eb800900f2540c33085bb095e0014051804e801b073c01d800d28c100ee1b8800d039e07ac08280f705723c241388007001201e42dd86612a0600ec027d13b24fd00ee0198046801b1c5c0068062806708d41b89387000e01e43309503000a028c37c8841105220e4027803b016e00cc0a3404f8ae648a4058800501464804021837107520ef422b931b1ca630fc108863100b63aac027888d0025016e2dd86610d1e541c15a403b8ae60dc445280f503ed001e01d800715c6016c0188072807700ec00380850ae624ac03b806b017a2afc09240779256007c836807900ee041a02dc085115a0014054400782320204003805b01ba030c29980a900d6130c35f80850196037e0768ca8818701ac35f808500e60dd43698fcc80b7037c05a8533000e02a40358081010a04d402a8371018601cc02d80c90cae0dcc046c08d0709030e456808480b7001c0358081026a015402d80c31b0a52440b583eb095e038a061c0c3125503960b583eb01c738fc0e680e881bf002406ec03b12560214003806b0102157c0618124800f175c003801f0169001e49585d7000d036600f8078800f00ec00f80790442001a000c0012d4101e6000807880e3000403840d5800204ba067c0010215022e000808a80ab000402a4037800200da064c00101d5031e0008fe2818b00045d040c38002310a060c0012149) (ReplayFast.packedGroup 5 0xa3c00a8017001601f4009804f1a860de40208fcb201d005e012800d060e3f241388035000601e400480070cc2003c0d182670d7a01fc384919c802b044c04b40139cf201f2006c00f0346000c03c8009000e198435e803506e20014008800d00da028c37c85770f5e44343f2400f802200d400180790012001c330802527ee00141b8836905fe1af437c87af062a003601a80cf00ce02b2004c0251b4a0dc41428b3524f20dac35a86af061e003413f80090396074c267809500c5002680386751b4a0d0c4b880091e1100360128b3524f209fc008811c80130a147e4830f06e20dac12c80cd0156596c02f8c3e800700440068009166a0382000c01100260004001801f00f2003c00a8665013a012200ac01f00f20c04360803500ce1fb402480ad20c64e32007c01f00f20044011955d00a1000e00880350026000400180cf0052014c09280228007004c008830100060314056837519c2022a001c0130022003c9bf87a70f7a000c3d28fd9006a1b4ca0186650cc601e4003801500ea079c9cf8c0280074e8c02440018026000400c80350022007c00e802106321eac3d688310ee61fd440e8075001e000c2fe80c90036001c33185bf002e012c4fc95b90da219ac041802d291e3424301401b84b601ec00d400f806a0134057812500f9000e00980010032004400f807102d601d44fa801326de4974000802106321e9c3de87ad0fea006418386e1006a004400185ed09820ea406984eb01f2003c02695c7015d00860098001003208443a580130002006410885fd0022023c01a86e1060e007c038816b003a54c41d4803d2bde130402284eb0fee1dd401589f9004100ae01a80be80433614025401d8d82004442890791b1e1fd434f82111cc2023a00cc6c1006a004403c80c70632418c00c94c7000e1fb406383190f5a1dcc3d2906f00f200d4332804d002e048c1d4809b095e00742618021086235fc29d8fd500950086b3a845f0096029c016401d81b601ac22e4019818e0c643d5882900f2363c33280b50bb2005c7388081152e0322000c013006a004406280b3015a022c0b5821705de000403c822d0466199408382cf01920244010808104e2083c75083eb0752021a000c3070026004406280ad011600641b980f901664ab4000826f1b821bfc050816304f6170407d40018026004400f8001018a02b404585c300061304022912f0f7a200c08f93aa80331b0401a801119c2275c96580570d32198c04c87bb00f2001c0008fd91cba005602c806b0aea3ac2009c09300224f0c00a4011a83608d490080110032132c49b906d21720ea40424011a836004400e80190289)) (q (ReplayFast.packedGroup 3 0x1c33086bd006a003c37c87af0eea219c7ec8005002602bc0568c030a36015400b8c4501920facb3f937f00a5005e2ba8015804e23340d1803e8027001c33086bd006a1be43ba80050b76019c0098575004e00fc0d188cd035201449578054802700d437c877510ce3f64002802506e2311483e80c9001604f403988cd006e068c33c8368801700d437c87750f8a0014147800b00a20c1c9fb8037071246747e481a302720b141bc8271036e378c966400f808e03ba006c00d06e201b40048032801b009400683071f9209c401a800300f200240038661001e068c1b8806d04ce19bc35e8851103a1be43ba886720de) (ReplayFast.packedGroup 2 0x506c000800d008a000c03c8009000e198435e8035001a003c433882f1fb2001400880251b4a0dc400580a300fa0c1c9fb806f00ca3f2402d806101920ea413e810d01b63e52005c03500f2001c33086bd10a2207437c8775000a16ec0128013002e019c84d89e50aea00540054017806a02bc05682388027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43032 : (runProg 6 (evenMask 217) (s43032,get4 s43032 0) p43032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h78 h84 h90 h93 h96 h102 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s43032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4751 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5590 u96 96),Z1825,Z1825⟩,⟨Z2633,Z6863,Z2633,Z2633⟩⟩,⟨⟨Z165,Z3895,Z165,Z165⟩,⟨(R u93 Z1054 93),Z4899,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),Z5821,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),(R Z7075 u16 16),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4237,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5198 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2230 107),Z6158,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3205 126),(R (R Z7450 u16 16) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4494,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5350 u90 90) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2429,(R Z6738 u28 28),Z2429,Z2429⟩,⟨Z3503,(R (R Z7750 u28 28) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,Z4778,Z882,Z882⟩,⟨Z1851,(R Z5632 u96 96),Z1851,Z1851⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4018,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),Z5958,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7130 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4291 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5237 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,(R (R Z6334 u16 16) u108 108),Z2258,Z2258⟩,⟨Z3322,(R (R Z7481 u16 16) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z598 u108 108),Z4568,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1701 65),(R Z5392 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,Z6766,Z2488,Z2488⟩,⟨Z3547,Z7779,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z4807,Z941,Z941⟩,⟨(R u102 Z1903 102),Z5681,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2735,Z6925,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z4144 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5121 u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z6022 u116 116),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7293 u16 16),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z470,Z4340,Z470,Z470⟩,⟨Z1391,Z5272,Z1391,Z1391⟩,⟨(R Z2320 u61 61),(R Z6442 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3380,(R Z7550 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4635,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z5436 u96 96),Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6805,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7827 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z980,Z4847,Z980,Z980⟩,⟨(R (R u102 Z1974 102) u118 118),Z5763,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u62 Z2777 62),(R Z6990 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4191 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5165 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2147,(R Z6094 u116 116),Z2147,Z2147⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7407 u16 16) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z520,(R Z4446 u96 96),Z520,Z520⟩,⟨(R u93 Z1485 93),Z5308,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6622 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3437,(R Z7596 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z791,Z4668,Z791,Z791⟩,⟨(R Z1790 u43 43),Z5471,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2581,(R Z6837 u116 116),Z2581,Z2581⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4760 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,(R Z5594 u96 96),Z1829,Z1829⟩,⟨Z2652,(R Z6867 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z185,Z3955,Z185,Z185⟩,⟨(R u93 Z1064 93),(R Z5063 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2924 120),(R Z7079 u16 16),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z386,(R (R Z4263 u90 90) u96 96),Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2235 107),(R Z6194 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 Z3231 63),(R Z7458 u16 16),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z577,Z4500,Z577,Z577⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5357 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6745,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,(R (R Z7755 u28 28) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z4787 u90 90),Z909,Z909⟩,⟨(R Z1867 u116 116),(R Z5638 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2675,Z6892,Z2675,Z2675⟩⟩,⟨⟨(R Z270 u38 38),Z4036,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,(R Z5090 u84 84),Z1105,Z1105⟩,⟨(R u120 Z2062 120),Z5977,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2953 121),(R Z7154 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4296 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5243 u96 96),Z1372,Z1372⟩,⟨Z2262,Z6354,Z2262,Z2262⟩,⟨Z3333,(R (R Z7488 u16 16) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z638,Z4575,Z638,Z638⟩,⟨Z1712,(R Z5398 u90 90),Z1712,Z1712⟩,⟨Z2500,(R Z6780 u16 16),Z2500,Z2500⟩,⟨Z3566,Z7800,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R Z4828 u96 96),Z958,Z958⟩,⟨(R u102 Z1951 102),Z5687,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2743 u61 61),(R Z6934 u16 16),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4159 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5128 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),(R Z6042 u16 16),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3018,(R Z7301 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4352,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5286,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2332,(R Z6526 u116 116),Z2332,Z2332⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4644,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z5444,Z1752,Z1752⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,(R (R Z7849 u108 108) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z4863,Z989,Z989⟩,⟨(R u7 Z1981 7),Z5769,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,(R (R Z6999 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4208,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R Z5173 u84 84),Z1177,Z1177⟩,⟨Z2159,(R Z6110 u16 16),Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7412 u16 16),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4452 u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5319 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6650,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7632 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4679,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1797,Z5484,Z1797,Z1797⟩,⟨Z2586,(R Z6843 u28 28),Z2586,Z2586⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z4764 u84 84),Z864,Z864⟩,⟨Z1833,(R Z5611 u96 96),Z1833,Z1833⟩,⟨Z2658,(R Z6878 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z191 u84 84),(R Z3985 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1077,(R Z5069 u84 84),Z1077,Z1077⟩,⟨Z2024,Z5841,Z2024,Z2024⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7087,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5212,Z1296,Z1296⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6254 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7464 u16 16) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z584,Z4557,Z584,Z584⟩,⟨(R u1 Z1668 1),(R Z5374 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,Z6752,Z2459,Z2459⟩,⟨Z3521,(R (R Z7763 u28 28) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4793 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5648 u96 96),Z1871,Z1871⟩,⟨Z2682,Z6896,Z2682,Z2682⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4126 u84 84) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R Z5096 u84 84),Z1114,Z1114⟩,⟨(R u102 Z2069 102),Z5994,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2961 121),(R (R Z7192 u16 16) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4306 u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1378,Z5251,Z1378,Z1378⟩,⟨Z2268,Z6382,Z2268,Z2268⟩,⟨Z3352,Z7500,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z657 14),Z4583,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1734 u38 38),(R Z5404 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2504,(R (R Z6789 u16 16) u108 108),Z2504,Z2504⟩,⟨Z3572,(R Z7810 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z4834 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),Z5693,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2758,(R (R Z6942 u16 16) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5134 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6062 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7337,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z4364,Z493,Z493⟩,⟨(R (R Z1445 u84 84) u96 96),Z5292,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2342 u125 125),(R Z6550 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z4654,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1756 102),Z5449,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2551 121),Z6817,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z4877,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5775,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),Z7062,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4221,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5179 u84 84),Z1196,Z1196⟩,⟨Z2180,Z6126,Z2180,Z2180⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7421 u16 16) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z540,Z4474,Z540,Z540⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5325 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z6694 u108 108) u116 116),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3454,(R Z7665 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z811,Z4694,Z811,Z811⟩,⟨Z1814,Z5490,Z1814,Z1814⟩,⟨(R Z2611 u118 118),(R Z6847 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,Z4772,Z877,Z877⟩,⟨Z1837,(R Z5625 u96 96),Z1837,Z1837⟩,⟨(R Z2662 u116 116),Z6884,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1089,(R (R Z5076 u84 84) u90 90),Z1089,Z1089⟩,⟨(R (R Z2051 u38 38) u56 56),Z5855,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u57 Z2941 57),Z7092,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5217,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,(R Z6294 u16 16),Z2254,Z2254⟩,⟨Z3317,(R (R Z7470 u16 16) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z594 u108 108),Z4564,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),(R Z5378 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6759,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3531,(R (R Z7768 u28 28) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4801,Z926,Z926⟩,⟨(R u102 Z1898 102),Z5667,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2692 u56 56),Z6900,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4139 u84 84) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),(R (R Z5115 u84 84) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2073 120),Z6006,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2965,(R Z7217 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z457 14),Z4322,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨Z2310,Z6398,Z2310,Z2310⟩,⟨Z3359,(R Z7520 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4627,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u102 Z1739 102),(R Z5413 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7817 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z4842,Z973,Z973⟩,⟨(R u102 Z1965 102),Z5700,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4176 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7401 u16 16) u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4432 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1478 93),Z5298,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2347 u125 125),(R Z6594 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R Z7592 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4659,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨Z2572,Z6823,Z2572,Z2572⟩,Z3649⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨(R Z1047 u29 29),Z4887,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2857 120),(R Z7071 u16 16),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R Z5188 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7442 u16 16) u116 116),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,Z4489,Z555,Z555⟩,⟨(R u63 Z1563 63),(R (R Z5345 u90 90) u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2409 63),(R Z6721 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3491,(R (R Z7728 u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),Z4703,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z5497,Z1821,Z1821⟩,⟨Z2620,Z6856,Z2620,Z2620⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z4752 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5591 u96 96),Z1826,Z1826⟩,⟨Z2634,Z6864,Z2634,Z2634⟩⟩,⟨⟨Z166,Z3927,Z166,Z166⟩,⟨Z1056,(R Z5058 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z5823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2912 120),(R Z7076 u16 16),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4239,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R Z5200 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2232 107),(R Z6162 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z573,Z4495,Z573,Z573⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5353 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6741,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4782,Z884,Z884⟩,⟨Z1857,(R Z5633 u96 96),Z1857,Z1857⟩,⟨Z2669,Z6889,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z2058 102),Z5962,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2949 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4292 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5239 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R Z6338 u16 16),Z2259,Z2259⟩,⟨Z3323,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z5393 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6767,Z2489,Z2489⟩,⟨Z3550,Z7795,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,Z4809,Z942,Z942⟩,⟨(R u102 Z1905 102),Z5682,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2738,Z6926,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z4150 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5122 u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6026,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7295 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,Z4342,Z481,Z481⟩,⟨Z1392,Z5273,Z1392,Z1392⟩,⟨Z2322,Z6446,Z2322,Z2322⟩,⟨Z3382,(R Z7561 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4636,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1749 102),(R Z5437 u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2538 121),Z6806,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3618,(R (R Z7828 u108 108) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z4860,Z982,Z982⟩,⟨(R (R u102 Z1975 102) u118 118),Z5764,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 Z2781 62),(R Z6994 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4195,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5166 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2149,Z6098,Z2149,Z2149⟩,⟨Z3071,(R Z7408 u16 16),Z3071,Z3071⟩⟩,⟨⟨Z522,(R Z4447 u96 96),Z522,Z522⟩,⟨(R u93 Z1487 93),(R (R Z5314 u90 90) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2360 62),Z6634,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,(R Z7603 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z802,Z4675,Z802,Z802⟩,⟨(R Z1791 u43 43),Z5481,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2582,(R Z6839 u28 28),Z2582,Z2582⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4761 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5596 u96 96),Z1830,Z1830⟩,⟨Z2655,Z6868,Z2655,Z2655⟩⟩,⟨⟨(R Z188 u84 84),Z3959,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1067 93),(R Z5066 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z7080 u16 16) u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,(R Z4265 u90 90),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5204 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6202,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7459 u16 16) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z578,Z4505,Z578,Z578⟩,⟨Z1659,(R Z5358 u90 90),Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R Z6746 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3515,(R (R Z7757 u28 28) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4789 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5639 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2676,Z6893,Z2676,Z2676⟩⟩,⟨⟨Z285,Z4042,Z285,Z285⟩,⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨(R u120 Z2064 120),Z5982,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2955 121),(R Z7156 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R Z4298 u90 90),Z436,Z436⟩,⟨Z1373,(R Z5245 u96 96),Z1373,Z1373⟩,⟨(R Z2264 u43 43),(R Z6362 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3337,Z7490,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z641 93),Z4576,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1715,(R Z5399 u90 90),Z1715,Z1715⟩,⟨(R Z2501 u108 108),(R (R Z6783 u16 16) u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3568,(R Z7801 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R Z4830 u96 96),Z961,Z961⟩,⟨(R u102 Z1952 102),Z5688,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2744 u61 61),(R (R Z6936 u16 16) u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5131 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6046,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7303 u16 16) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z490 u90 90),Z4353,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5287,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2334,(R Z6534 u28 28),Z2334,Z2334⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4650,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,Z5446,Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R (R Z7851 u108 108) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z991 u28 28),Z4864,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1984 7),Z5770,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2836 63),(R Z7020 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4213,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5174 u84 84),Z1182,Z1182⟩,⟨Z2161,Z6114,Z2161,Z2161⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7413 u16 16) u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4455 u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5320 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6666 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z7641 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4680,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u107 Z1799 107),Z5486,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2596,(R (R Z6844 u28 28) u108 108),Z2596,Z2596⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,(R Z4766 u84 84),Z868,Z868⟩,⟨Z1834,(R Z5612 u96 96),Z1834,Z1834⟩,⟨Z2659,(R (R Z6879 u108 108) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R Z192 u84 84),(R Z3986 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨Z2030,Z5843,Z2030,Z2030⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7088,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4276 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5214,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6262,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7465 u16 16),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z586,Z4559,Z586,Z586⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2475 u64 64),(R Z6754 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3524,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R Z4794 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨Z2686,(R Z6897 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4127 u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1116,(R Z5097 u84 84),Z1116,Z1116⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5998,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u121 Z2962 121),(R Z7195 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4308 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1379,Z5252,Z1379,Z1379⟩,⟨Z2295,(R Z6386 u108 108),Z2295,Z2295⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4584,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1735 u38 38),(R Z5406 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2505 u108 108),(R Z6790 u16 16),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3575,(R Z7812 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R Z4836 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1959 102),Z5694,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2761,(R Z6943 u16 16),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5136 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6066,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7340,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z496,(R Z4422 u96 96),Z496,Z496⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5293,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2344 u125 125),(R (R Z6554 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4655,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1757 102),Z5450,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2556,Z6818,Z2556,Z2556⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1027,Z4881,Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z5777,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2852 120),(R Z7068 u16 16),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4223,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1199,(R Z5181 u84 84),Z1199,Z1199⟩,⟨(R Z2183 u108 108),(R Z6130 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7427 u16 16),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z546,Z4475,Z546,Z546⟩,⟨Z1553,(R (R Z5340 u90 90) u96 96),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6710 u116 116),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3456,(R (R Z7693 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),Z4695,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u118 118),Z6848,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z4774,Z878,Z878⟩,⟨Z1838,(R Z5626 u96 96),Z1838,Z1838⟩,⟨(R Z2663 u116 116),Z6885,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4003,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,(R (R Z5078 u84 84) u90 90),Z1092,Z1092⟩,⟨(R Z2052 u38 38),Z5858,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2945 57),(R Z7097 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4287 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨Z2255,(R (R Z6310 u16 16) u28 28),Z2255,Z2255⟩,⟨Z3318,(R Z7471 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R Z595 u108 108),Z4565,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6760 u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3534,Z7769,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4803,Z932,Z932⟩,⟨(R u102 Z1899 102),Z5668,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2719,Z6920,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R Z4141 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),(R (R Z5117 u84 84) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2074,Z6010,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u14 Z458 14),Z4323,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1388,Z5269,Z1388,Z1388⟩,⟨(R Z2316 u61 61),(R Z6410 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3372,(R Z7528 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4628,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1741,(R Z5431 u96 96),Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z6796 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7823 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,Z4843,Z974,Z974⟩,⟨(R u102 Z1968 102),Z5703,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6972 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5152 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z7402 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4439 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u93 Z1479 93),Z5299,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2348,Z6602,Z2348,Z2348⟩,⟨Z3430,(R (R Z7593 u28 28) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4660,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u43 43),Z5467,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2573,Z6826,Z2573,Z2573⟩,Z3651⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,⟨(R Z1049 u29 29),Z4889,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),Z5817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2858 120),(R (R Z7072 u16 16) u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R Z5193 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u108 108),Z6146,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3200 126),(R (R Z7445 u16 16) u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z561,Z4490,Z561,Z561⟩,⟨(R Z1574 u29 29),(R (R Z5346 u90 90) u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2411 63),Z6724,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z827 1),Z4704,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨Z2623,Z6858,Z2623,Z2623⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4756 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z5592 u96 96),Z1827,Z1827⟩,⟨Z2635,(R Z6865 u108 108),Z2635,Z2635⟩⟩,⟨⟨Z178,Z3947,Z178,Z178⟩,⟨(R u93 Z1058 93),(R (R Z5060 u84 84) u96 96),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2016 71),Z5824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2913 120),(R Z7077 u16 16),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4240,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z5201 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),Z6166,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3209 126),(R (R Z7452 u16 16) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z574,Z4496,Z574,Z574⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6743,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,(R (R Z7752 u28 28) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z4784 u90 90),Z887,Z887⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5634 u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2670,Z6890,Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5084 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z5970 u16 16),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z2951 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5240 u96 96),Z1369,Z1369⟩,⟨Z2260,(R (R Z6342 u16 16) u116 116),Z2260,Z2260⟩,⟨Z3326,(R (R Z7486 u16 16) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z625 u29 29),Z4572,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1704 65),(R Z5395 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z6772,Z2490,Z2490⟩,⟨Z3563,Z7798,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z4811,Z943,Z943⟩,⟨Z1914,Z5683,Z1914,Z1914⟩,⟨(R Z2740 u61 61),Z6927,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4151 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5123 u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6030,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7297 u16 16) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4347,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨Z2325,(R Z6478 u108 108),Z2325,Z2325⟩,⟨Z3384,(R Z7563 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4641,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1750 102),(R Z5439 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2541 121),Z6807,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R (R Z7838 u108 108) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z4861,Z983,Z983⟩,⟨(R (R u102 Z1976 102) u118 118),Z5766,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u62 Z2790 62),(R Z6996 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4203 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5170 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨(R Z3092 u64 64),(R (R Z7409 u16 16) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4448 u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1490 93),(R Z5315 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6638 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3443,(R Z7616 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4676,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u107 Z1793 107),Z5482,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2584,(R Z6841 u28 28),Z2584,Z2584⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4762 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5609 u96 96),Z1831,Z1831⟩,⟨Z2656,(R Z6874 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z189,(R Z3978 u84 84),Z189,Z189⟩,⟨Z1072,(R Z5067 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z5838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7081 u16 16),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4266 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5206 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6218 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7461 u16 16),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,Z4506,Z580,Z580⟩,⟨(R u1 Z1663 1),(R Z5359 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6748,Z2454,Z2454⟩,⟨Z3517,(R (R Z7759 u28 28) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4791 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5641 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2680,Z6894,Z2680,Z2680⟩⟩,⟨⟨(R u102 Z286 102),Z4044,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1110,(R Z5094 u84 84),Z1110,Z1110⟩,⟨(R u102 Z2067 102),Z5986,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2956 121),Z7160,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4299 u90 90),Z440,Z440⟩,⟨Z1375,Z5248,Z1375,Z1375⟩,⟨(R Z2266 u43 43),Z6370,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z644 93),Z4581,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1726,(R Z5401 u90 90),Z1726,Z1726⟩,⟨(R Z2502 u108 108),(R Z6785 u16 16),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3569,(R Z7806 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z4831 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1954 102),Z5689,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2745 u61 61),(R Z6939 u16 16),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5132 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6050,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7304 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4355,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5288,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2336,(R Z6538 u28 28),Z2336,Z2336⟩,⟨Z3390,Z7581,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4651,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,Z5447,Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z995 u28 28),Z4866,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1986 7),Z5772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2839 63),(R Z7038 u16 16),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4215,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,(R Z5176 u84 84),Z1187,Z1187⟩,⟨Z2162,Z6118,Z2162,Z2162⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7416 u16 16),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4462 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5321 u90 90),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6674 u108 108),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3451,(R (R Z7648 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z809 u96 96),Z4686,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u107 Z1805 107),Z5488,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6845 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R Z4768 u90 90),Z873,Z873⟩,⟨Z1835,(R Z5613 u96 96),Z1835,Z1835⟩,⟨(R Z2660 u116 116),(R Z6880 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z194,(R Z3988 u90 90),Z194,Z194⟩,⟨Z1082,(R (R Z5073 u84 84) u90 90),Z1082,Z1082⟩,⟨Z2035,Z5845,Z2035,Z2035⟩,⟨(R u57 Z2939 57),Z7090,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4283 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5215,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2241 107),Z6274,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3302 126),(R (R Z7466 u16 16) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z589,Z4560,Z589,Z589⟩,⟨(R u65 Z1689 65),(R Z5376 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6757,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3527,(R (R Z7765 u28 28) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4795 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),Z5665,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2689 u56 56),Z6898,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4128 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),(R Z5098 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z2071 102),Z6001,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2963 121),(R (R Z7198 u16 16) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4319 u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨Z2296,Z6390,Z2296,Z2296⟩,⟨Z3355,(R Z7510 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4623,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1736,(R Z5408 u90 90),Z1736,Z1736⟩,⟨(R Z2506 u108 108),(R (R Z6791 u16 16) u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3609,(R (R Z7813 u108 108) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z4839,Z969,Z969⟩,⟨(R u102 Z1961 102),Z5696,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2764,Z6947,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5149 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6070,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R Z4423 u96 96),Z499,Z499⟩,⟨(R u93 Z1475 93),Z5294,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2345 u125 125),(R (R Z6562 u28 28) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4656,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨Z2560,(R Z6819 u28 28),Z2560,Z2560⟩,Z3645⟩⟩,⟨⟨⟨Z156,Z3880,Z156,Z156⟩,⟨(R Z1044 u29 29),Z4883,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z5779,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2854 120),(R Z7069 u16 16),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4227,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R Z5183 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2185 u108 108),Z6134,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z3189 62),(R Z7437 u16 16),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z548,Z4484,Z548,Z548⟩,⟨(R u63 Z1560 63),(R (R Z5342 u90 90) u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3458,(R (R Z7695 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),Z4696,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨Z2613,Z6849,Z2613,Z2613⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,Z4776,Z879,Z879⟩,⟨Z1845,(R Z5628 u96 96),Z1845,Z1845⟩,⟨(R Z2664 u116 116),(R Z6886 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R (R Z5080 u84 84) u90 90),Z1095,Z1095⟩,⟨(R (R Z2053 u38 38) u56 56),Z5864,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2946 57),Z7112,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4288 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2256,(R Z6318 u16 16),Z2256,Z2256⟩,⟨Z3319,(R (R Z7472 u16 16) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z596 u108 108),Z4566,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1698 65),(R Z5390 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6761,Z2482,Z2482⟩,⟨Z3545,(R Z7772 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,Z4805,Z938,Z938⟩,⟨(R u102 Z1900 102),Z5670,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2722,(R Z6922 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R (R Z5119 u84 84) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2075 120),(R Z6014 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z459 14),Z4329,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1389,Z5270,Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z6422,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3373,(R (R Z7529 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨(R u102 Z1743 102),(R Z5433 u96 96),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2515 57),Z6799,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7824,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z4844,Z976,Z976⟩,⟨(R (R u102 Z1971 102) u118 118),Z5761,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6979,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4189 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5153 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z6086 u108 108),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7403 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4442 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1481 93),Z5301,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 Z2351 62),Z6610,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3433,(R Z7594 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5468,Z1788,Z1788⟩,⟨Z2576,(R Z6829 u28 28),Z2576,Z2576⟩,Z3661⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,⟨(R u93 Z1051 93),Z4892,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),Z5818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,(R Z7073 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),Z4235,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5195 u90 90) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2226 107),Z6150,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3202 126),(R (R Z7446 u16 16) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4491,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u93 Z1590 93),(R (R Z5347 u90 90) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2423 u43 43),(R Z6733 u16 16),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R (R Z7739 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z4715,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z5504,Z1823,Z1823⟩,⟨Z2629,(R Z6859 u108 108),Z2629,Z2629⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4758 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R Z5593 u96 96),Z1828,Z1828⟩,⟨Z2651,Z6866,Z2651,Z2651⟩⟩,⟨⟨Z182,Z3951,Z182,Z182⟩,⟨(R u93 Z1060 93),(R Z5061 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2914 120),(R (R Z7078 u16 16) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5202 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2234 107),(R Z6174 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7454 u16 16),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z575,Z4498,Z575,Z575⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6744 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3509,(R Z7753 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R Z4786 u90 90) u96 96),Z897,Z897⟩,⟨(R Z1866 u108 108),(R Z5636 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2674,(R Z6891 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z247,Z4031,Z247,Z247⟩,⟨Z1103,(R (R Z5086 u84 84) u90 90),Z1103,Z1103⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,⟨(R u121 Z2952 121),Z7149,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4295 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5241 u96 96),Z1370,Z1370⟩,⟨Z2261,Z6350,Z2261,Z2261⟩,⟨Z3327,(R Z7487 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z637 93),Z4574,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1706,(R Z5397 u90 90),Z1706,Z1706⟩,⟨Z2495,(R Z6779 u16 16),Z2495,Z2495⟩,⟨Z3564,(R Z7799 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,(R Z4826 u96 96),Z954,Z954⟩,⟨Z1923,Z5685,Z1923,Z1923⟩,⟨(R Z2741 u61 61),(R Z6932 u16 16),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4152 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5125 u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z6034,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7300 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4348,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1430,Z5285,Z1430,Z1430⟩,⟨Z2330,(R Z6518 u108 108),Z2330,Z2330⟩,⟨Z3385,(R Z7566 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4643,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1751 102),(R Z5441 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R (R Z7844 u108 108) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z4862,Z986,Z986⟩,⟨Z1977,Z5768,Z1977,Z1977⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R Z6997 u28 28) u108 108),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨Z334,Z4205,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5172 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z6106,Z2157,Z2157⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7410 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z525,(R Z4450 u96 96),Z525,Z525⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5317 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6646 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3445,(R (R Z7628 u108 108) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z806 u78 78),Z4678,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u107 Z1796 107),Z5483,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2585,(R Z6842 u28 28),Z2585,Z2585⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z4763 u84 84),Z859,Z859⟩,⟨Z1832,(R Z5610 u96 96),Z1832,Z1832⟩,⟨Z2657,(R Z6876 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z190 u84 84),(R Z3980 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R Z5068 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5839,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7085 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5210,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6226 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7463 u16 16),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z583,Z4508,Z583,Z583⟩,⟨(R u1 Z1666 1),(R Z5361 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,(R Z6749 u16 16),Z2455,Z2455⟩,⟨Z3519,(R (R Z7761 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z4792 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5645 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2681,Z6895,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z289 102),(R Z4124 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1113,(R Z5095 u84 84),Z1113,Z1113⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z5990 u28 28),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u121 Z2957 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4300 u90 90),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1376,Z5250,Z1376,Z1376⟩,⟨(R Z2267 u43 43),Z6374,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3351,(R Z7499 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z647 u78 78),Z4582,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1732,(R Z5403 u90 90),Z1732,Z1732⟩,⟨(R Z2503 u108 108),(R Z6786 u16 16),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3570,(R Z7808 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4832 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1955 102),Z5691,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2757,(R Z6940 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),(R Z4167 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5133 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4362,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5290,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2339,(R Z6542 u28 28),Z2339,Z2339⟩,⟨Z3413,(R Z7586 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),Z4652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1755 102),Z5448,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2550 121),(R Z6816 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z996 u28 28),Z4876,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1987 7),Z5774,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2840 63),(R Z7043 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z5178 u84 84),Z1193,Z1193⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,⟨(R Z3120 u108 108),(R (R Z7419 u16 16) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4464 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5323 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6682 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R (R Z7650 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4688,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u107 Z1808 107),Z5489,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,(R Z4771 u96 96),Z875,Z875⟩,⟨Z1836,(R Z5615 u96 96),Z1836,Z1836⟩,⟨(R Z2661 u116 116),(R Z6883 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4001,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1088,Z1088⟩,⟨Z2048,Z5848,Z2048,Z2048⟩,⟨(R u57 Z2940 57),(R Z7091 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4284 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1312 u28 28),Z5216,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,(R Z6278 u108 108),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7469 u16 16),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z593,Z4562,Z593,Z593⟩,⟨(R u65 Z1692 65),(R Z5377 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6758,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3528,(R (R Z7766 u28 28) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z917,(R Z4797 u90 90),Z917,Z917⟩,⟨(R Z1894 u38 38),Z5666,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2691 u56 56),(R Z6899 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4131 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1125 u118 118),(R Z5100 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6002,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7213 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z456,Z4321,Z456,Z456⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨Z2297,(R Z6394 u116 116),Z2297,Z2297⟩,⟨Z3357,(R Z7512 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4624,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1738 u38 38),(R Z5410 u90 90),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,⟨Z3611,(R Z7814 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z4841,Z971,Z971⟩,⟨(R u102 Z1963 102),Z5698,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6957 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6074,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),(R Z7400 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,(R Z4431 u96 96),Z514,Z514⟩,⟨(R u93 Z1476 93),Z5296,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2346 u125 125),(R Z6586 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,Z5465,Z1762,Z1762⟩,⟨Z2567,Z6822,Z2567,Z2567⟩,Z3647⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z1046,Z4884,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5781,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2855 120),(R Z7070 u16 16),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4229,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z5185 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2186 u108 108),Z6138,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z3191 62),(R (R Z7440 u16 16) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z550,Z4486,Z550,Z550⟩,⟨(R u63 Z1562 63),(R (R Z5344 u90 90) u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2404 63),(R Z6716 u16 16),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,(R Z7716 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z823 1),Z4701,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z5495,Z1820,Z1820⟩,⟨Z2619,(R Z6852 u108 108),Z2619,Z2619⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z4777,Z881,Z881⟩,⟨Z1848,(R Z5630 u96 96),Z1848,Z1848⟩,⟨Z2665,Z6887,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5954,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z7115,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4290 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5235 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2257,(R Z6330 u16 16),Z2257,Z2257⟩,⟨Z3321,(R Z7480 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z597 u108 108),Z4567,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5391 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6764 u16 16),Z2484,Z2484⟩,⟨Z3546,(R Z7778 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z4806,Z940,Z940⟩,⟨(R u102 Z1902 102),Z5680,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2729,Z6924,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z310 7),(R Z4143 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,(R (R Z5120 u84 84) u96 96),Z1129,Z1129⟩,⟨(R u120 Z2076 120),Z6018,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7288 u108 108) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z464,Z4332,Z464,Z464⟩,⟨Z1390,Z5271,Z1390,Z1390⟩,⟨(R Z2319 u61 61),(R Z6434 u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3375,(R Z7535 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4632,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1744 102),(R Z5435 u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2518 57),(R Z6804 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7825 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z4845,Z977,Z977⟩,⟨(R (R u102 Z1973 102) u118 118),Z5762,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R Z2771 u125 125),(R Z6980 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4190 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5155 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6090,Z2140,Z2140⟩,⟨(R u121 Z3059 121),(R Z7404 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4443 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1484 93),Z5305,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 Z2354 62),(R Z6614 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3434,(R (R Z7595 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z754,Z4667,Z754,Z754⟩,⟨(R Z1789 u43 43),Z5469,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2579,Z6832,Z2579,Z2579⟩,Z3663⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,⟨Z1053,Z4896,Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z5819,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2864,(R Z7074 u16 16),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4236,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5196 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2228 107),(R Z6154 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3203 126),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4492,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u93 Z1591 93),(R (R Z5348 u90 90) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2428 107),Z6735,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R (R Z7746 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z4716,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5588 u96 96),Z1824,Z1824⟩,⟨Z2632,(R Z6861 u116 116),Z2632,Z2632⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43032 ok43032)
